import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28465 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 9371927857734559154200) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 9371927886321861476428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 7748326143371455447054) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 134153975529546) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1243039680132513813) (lf 9372080982320913285148) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292335) (lf 10805690382) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1107966880112623636) (lf 8389369941) (lf 8389369941)) (lf 3457297)) (node (node (lf 846764701413228684) (lf 7600842279266732589100) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14027399367) (lf 1157562553523453978) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899561) (lf 15570108438) (lf 136904835899561) (lf 136904835899561)) (lf 3162451)) (node (node (lf 15637749925) (lf 7822347327737772490804) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 1157562556476244038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731607728) (lf 9224263834251578359834) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3473789))) (node (node (node (lf 42333143965709) (lf 8043492070646436053020) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 9371927890719907987540) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 107761669537806) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084797) (lf 137455463252086) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 2080579607) (lf 7379535385880762466334) (lf 2080579607) (lf 2080579607)) (node (lf 1548449) (lf 1157515274120101908) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 9932521492) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 122606218076303) (lf 7527172396562072010796) (lf 122606218076303) (lf 122606218076303)) (node (lf 1486246157188972619) (lf 2105394) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7449960523) (lf 1126008766681628694) (lf 7449960523) (lf 7449960523)) (lf 3440993)) (node (node (lf 16040468655) (lf 9371900852629469298742) (lf 16040468655) (lf 16040468655)) (node (lf 16174948557) (lf 1157559260223012968) (lf 16174948557) (lf 16174948557)) (node (lf 139104664461525) (lf 891802890870865956) (lf 139104664461525) (lf 139104664461525)) (lf 1144021519950659638))) (node (node (node (lf 43433863553039) (lf 6862999529118679597084) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451571470490) (lf 9372081016405773746266) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564270233) (lf 1107963581577969678) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 7748542346939895201862) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 8043735266125826129950) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 141298250317846) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 9224263830953043476500) (lf 1827025) (lf 1827025)) (lf 3162419)) (node (node (lf 29140078370853) (lf 9298140892434703007788) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436448837) (lf 15973228654) (lf 5436448837) (lf 5436448837)) (node (lf 1639371844128178220) (lf 7305649328194964455450) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3211631)) (node (node (lf 11879686313) (lf 9371873833230728282170) (lf 11879686313) (lf 11879686313)) (node (lf 963886882651390098) (lf 9395650572) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1684415537923153974) (lf 9002956954059747770404) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7526983229984559317008))) (node (node (node (lf 14026940559) (lf 9371846795140289593372) (lf 14026940559) (lf 14026940559)) (node (lf 16980091061) (lf 17248124940) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 9002956941965119864846) (lf 138003676356819) (lf 138003676356819)) (lf 2105593)) (node (node (lf 981886983818403986) (lf 7527172394363048755240) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1468220762757857351) (lf 137449758998550) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 1107970178647539734) (lf 15638241445) (lf 15638241445)) (lf 3178821)) (node (node (lf 1491112) (lf 9150512897748741242926) (lf 1491112) (lf 1491112)) (node (lf 114912858300615) (lf 891820489163980868) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735727) (lf 882790193923768346) (lf 140203907735727) (lf 140203907735727)) (lf 3408249)) (node (node (lf 93091568025198314593337380) (lf 8855365006862502707272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 9002677718788222386190) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 111063828348996) (lf 66528306077785) (lf 66528306077785)) (lf 7526974227183351070744)))) (node (node (node (node (lf 581655) (lf 9372080980121890029592) (lf 581655) (lf 581655)) (node (lf 3825655833) (lf 9298276018015710412876) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 90169483231246) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 130855977467986) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 117108257235091) (lf 7527046288075924013086) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325167) (lf 1157532865903755278) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 7231817312605183361044) (lf 6376087639) (lf 6376087639)) (lf 3277077)) (node (node (lf 34636696870935) (lf 6862999537914772619308) (lf 34636696870935) (lf 34636696870935)) (node (lf 128107132035269) (lf 1157536165915082788) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 16778215446) (lf 132506789159081) (lf 132506789159081)) (lf 3293523)) (node (node (lf 97318390243469) (lf 9150539922645040398388) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965263) (lf 1157552661139882058) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 9002920919765170602010) (lf 68727597867093) (lf 68727597867093)) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 9371657643955939688476) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624059232283) (lf 9372081013107238862932) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 127552879132686) (lf 5973385241) (lf 5973385241)) (node (lf 8389566525) (lf 1098987168514752562) (lf 8389566525) (lf 8389566525))) (node (node (lf 47832447000599) (lf 7896044219945569435678) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105529) (lf 141297176690708) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 115458653700116) (lf 17114587343) (lf 17114587343)) (lf 3359007)) (node (node (lf 8191210140627843104910) (lf 8043699245025388494892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 129207314800843) (lf 13288874054) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1107996566926999574) (lf 16846250187) (lf 16846250187)) (lf 3539297)) (node (node (lf 1071961176731410574) (lf 9298276005921082507318) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 1157559260625666158) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982748884) (lf 7748515306650433257508) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1144046259834699888))) (node (node (node (lf 95668115996815) (lf 8043600157037493141532) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124061) (lf 9372081032898448162936) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 8560172033800502018062) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889919) (lf 9224471024023693590598) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1270064576834289691) (lf 9298140884738121613342) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 125907840344261) (lf 17247387670) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 8560235087493820203028) (lf 2105561) (lf 2105561)) (lf 3326259)) (node (node (lf 160532187676709) (lf 9372026947921477763116) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912724082885) (lf 17248977012) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 9002749782979330211866) (lf 69826572574799) (lf 69826572574799)) (lf 3457393)) (node (node (lf 16174686377) (lf 9150566947541339553850) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610195) (lf 135249326424076) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672183) (lf 9076897052742051069988) (lf 140204444672183) (lf 140204444672183)) (lf 9371720687753653223440))) (node (node (node (lf 10403094675) (lf 9371864809538799108124) (lf 10403094675) (lf 10403094675)) (node (lf 4228341815) (lf 1157533965281181708) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 9076842997451894620174) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 33537051025429) (lf 8855355982071061905448) (lf 33537051025429) (lf 33537051025429)) (node (lf 117661570228418) (lf 10805788698) (lf 117661570228418) (lf 117661570228418)) (node (lf 1099005867796758692) (lf 882795691481792534) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3293509)) (node (node (lf 57728185999397) (lf 9298276001523035996206) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 1157552660737228868) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407411798191) (lf 1098962979258777626) (lf 131407411798191) (lf 131407411798191)) (lf 3506553)) (node (node (lf 134702591025301) (lf 9150666034429723279432) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 9529638926) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950812216) (lf 134153572876356) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043492068447412797464)))) (node (node (node (node (lf 13490266265) (lf 6641539521041959993372) (lf 13490266265) (lf 13490266265)) (node (lf 8120639529) (lf 8855401038958056620110) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 7453223274187839537166) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067163835) (lf 130857453863016) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 99516339658901) (lf 8043564129339985739806) (lf 99516339658901) (lf 99516339658901)) (node (lf 466993) (lf 1071945231530573838) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 90169885884436) (lf 8523604055) (lf 8523604055)) (lf 3375385)) (node (node (lf 52231030431771) (lf 9371765739143089799212) (lf 52231030431771) (lf 52231030431771)) (node (lf 15638077641) (lf 1157559255659610148) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 127550328553494) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424599)) (node (node (lf 96768634421388) (lf 8855419039062914973748) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965257) (lf 1157562556744679498) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 108862657576996) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506559))) (node (node (node (lf 94568470151309) (lf 7527046286976412385308) (lf 94568470151309) (lf 94568470151309)) (node (lf 67623924949019) (lf 9372026971011221946454) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 137448483930126) (lf 14564384981) (lf 14564384981)) (node (lf 140754468896956) (lf 1071967769371164722) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 48929945346069) (lf 9297996769550045495326) (lf 48929945346069) (lf 48929945346069)) (node (lf 9445588753034933305504) (lf 1157540562887917588) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 135249863294996) (lf 778321) (lf 778321)) (lf 3260709)) (node (node (lf 270365) (lf 9371864818334892130348) (lf 270365) (lf 270365)) (node (lf 1053962173263995074) (lf 17248632906) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8389484589) (lf 1099005860212703254) (lf 8389484589) (lf 8389484589)) (lf 3260771)) (node (node (lf 3288702993) (lf 8855337977568157040698) (lf 3288702993) (lf 3288702993)) (node (lf 185823237144659) (lf 1157560360539963508) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135041811574325428) (lf 8781541981979301953572) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 7526956208386795044880))) (node (node (node (lf 113261375897743) (lf 7822257242551085383708) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009373) (lf 141300398063649) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 7453376396575170412558) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881518900173848766) (lf 9003083092232709718120) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102814874558611) (lf 9372026940224896368670) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284611965122) (lf 141301337702422) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1153043564894748832) (lf 738675003700232214) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3350935)) (node (node (lf 125906229502117) (lf 7822230230848925761582) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362968260748) (lf 17249026170) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503584177088541573198) (lf 108861986488346) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3178869)) (node (node (lf 168229171806259) (lf 9298239979323086733370) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158293) (lf 81373390077966) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654621749430) (lf 13556596786) (lf 139654621749430) (lf 139654621749430)) (lf 9371900831738748370960))) (node (node (node (lf 1220629) (lf 8043744272225569259548) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 1157555955514064908) (lf 4228309023) (lf 4228309023)) (node (lf 999919527894007962) (lf 738671705165316116) (lf 999919527894007962) (lf 999919527894007962)) (lf 3482023)) (node (node (lf 51131384569877) (lf 9150512894450206359592) (lf 51131384569877) (lf 51131384569877)) (node (lf 99135754527527676485877828) (lf 1157536165243994138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 1044925280483049494) (lf 62129453998121) (lf 62129453998121)) (lf 3424585)) (node (node (lf 12416524453) (lf 9371765743541136310324) (lf 12416524453) (lf 12416524453)) (node (lf 122609439694991) (lf 1157562556342026308) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080995317913600174) (lf 8781532969282489057306) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3244411)) (node (node (lf 846777897163456660) (lf 9372081006510169096264) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1098997070630109332) (lf 945833992576483342) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775554777) (lf 127556637229126) (lf 136905775554777) (lf 136905775554777)) (lf 9371720692151699734552)))) (node (node (node (node (lf 13423149208) (lf 7526983236581629083676) (lf 13423149208) (lf 13423149208)) (node (lf 12416639129) (lf 9372026966613175435342) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 9002749776382260445198) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135045110511911098) (lf 135255903092846) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 954848893111279762) (lf 9297969747952281223198) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564833) (lf 1107974028549603342) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 8560027921910960783380) (lf 8523603999) (lf 8523603999)) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 8855274919476792344620) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 50033081294923) (lf 1125990077601628196) (lf 50033081294923) (lf 50033081294923)) (node (lf 909419) (lf 891820483057057814) (lf 909419) (lf 909419)) (lf 3490139)) (node (node (lf 1433647) (lf 9372080995515052818484) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1157559258746617938) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028069) (lf 130852890460196) (lf 139104933028069) (lf 139104933028069)) (lf 981891931620196380))) (node (node (node (lf 918828892453732493) (lf 9371720694350722990108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104466222637210) (lf 9298239996915272777818) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 945833992576712718) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227999) (lf 1126015363751493682) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416393365) (lf 8855355976573503766558) (lf 12416393365) (lf 12416393365)) (node (lf 1728707) (lf 1098966829697499156) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 1071938082557018132) (lf 1056857) (lf 1056857)) (lf 3457321)) (node (node (lf 1319069) (lf 9298113870836938735660) (lf 1319069) (lf 1319069)) (node (lf 5167996997) (lf 15570108449) (lf 5167996997) (lf 5167996997)) (node (lf 7583932461) (lf 1126034055449444374) (lf 7583932461) (lf 7583932461)) (lf 3211625)) (node (node (lf 11879702701) (lf 9298077849736501100602) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 78074720927756) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511223) (lf 8560199067492894195748) (lf 69827109511223) (lf 69827109511223)) (lf 8043483056850111528976))) (node (node (node (lf 10035389090458612408334) (lf 9150422815860589019164) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685107357) (lf 141303753916449) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 9002920913168100835342) (lf 67626072629275) (lf 67626072629275)) (lf 1056889)) (node (node (lf 120409073868947) (lf 7379535391378320605224) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 141303216979990) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 909811792090447894) (lf 1925315) (lf 1925315)) (lf 3473729)) (node (node (lf 125356406571173) (lf 9297996778346138517550) (lf 125356406571173) (lf 125356406571173)) (node (lf 61028197556295) (lf 127554154201138) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735787) (lf 130852219371546) (lf 140203907735787) (lf 140203907735787)) (lf 3211639)) (node (node (lf 29140480991253) (lf 8855355999663247949896) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 7453151216593801478158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 16375513138) (lf 2039929) (lf 2039929)) (lf 9372080975723843518480))) (node (node (node (lf 46732801187861) (lf 9298140883638609985564) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 141296773808142) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 945837291111366676) (lf 6241869909) (lf 6241869909)) (lf 3293453)) (node (node (lf 86322065875085) (lf 9298239969427482083368) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 1157555956453589018) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 13153894422) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244363)) (node (node (lf 15637815465) (lf 7527172400960118521908) (lf 15637815465) (lf 15637815465)) (node (lf 131405532684431) (lf 1157552660871446598) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211049) (lf 7748524308352129875994) (lf 7584211049) (lf 7584211049)) (lf 3375485)) (node (node (lf 1098981675319459988) (lf 8855401037858544992332) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106587159) (lf 1125977980355657742) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302006923448) (lf 137452242026566) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 1589394) (lf 9150666008041444212760) (lf 1589394) (lf 1589394)) (node (lf 16577405111) (lf 9150666036628746534988) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907479) (lf 8559982882616152113166) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727731871803) (lf 135253487173706) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10182981059645553180693) (lf 6862945487022662680606) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12819292319) (lf 17248141326) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1125981278890541076) (lf 6241820701) (lf 6241820701)) (lf 3490065)) (node (node (lf 846764701413179532) (lf 8855220876281263800364) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 128107668906183) (lf 11006148641) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 15972810774) (lf 128108474212521) (lf 128108474212521)) (lf 3195219)) (node (node (lf 1417261) (lf 8855364995867386429492) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 945866983227408458) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 7748542322750639390746) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3506557))) (node (node (node (lf 42334217707533) (lf 8855148809891132719132) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 9298239993616737894484) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 108861181181966) (lf 8120901719) (lf 8120901719)) (node (lf 8389615709) (lf 909835981346619442) (lf 8389615709) (lf 8389615709))) (node (node (lf 30238650343447) (lf 7527109338470707314718) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105533) (lf 9932382228) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 107762072190996) (lf 14967038159) (lf 14967038159)) (lf 3440925)) (node (node (lf 855771900802187406) (lf 9371846803936382615596) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 120410416455883) (lf 13153894433) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 945866977925742614) (lf 8255266891) (lf 8255266891)) (lf 3473761)) (node (node (lf 12819226767) (lf 9371909859828724056118) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 1157560359734657128) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 909817289648783396) (lf 139104664461493) (lf 139104664461493)) (lf 981891933633462330))) (node (node (node (lf 96217938927759) (lf 8043591149838238384156) (lf 96217938927759) (lf 96217938927759)) (node (lf 137451705688218) (lf 9298276037806919712880) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711884953) (lf 1125977980355887118) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186097745982) (lf 9002920943954426413126) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859676187) (lf 8043744273325080887326) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 270358) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 7748542319452104507412) (lf 2105567) (lf 2105567)) (lf 3195187)) (node (node (lf 1315079681447624741) (lf 9371927868729675431980) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535388872717) (lf 17248927854) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441197944876) (lf 7453223280784909303834) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3244399)) (node (node (lf 11879686289) (lf 8043735281518988918842) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 108861046964236) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1684412239320891446) (lf 9076843009546522525732) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8043492064049366286352))) (node (node (node (lf 14026940557) (lf 8043699236229295472668) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 882794047046451212) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 9076743918260092289038) (lf 122610245066907) (lf 122610245066907)) (lf 2105585)) (node (node (lf 981886983952621714) (lf 7600959370658021179432) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 118211393167559) (lf 141304022384662) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 1125984577425457174) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 1491118) (lf 9298086850338686091310) (lf 1491118) (lf 1491118)) (node (lf 131405666967755) (lf 1157533969039278148) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507191861423) (lf 891797393312727066) (lf 132507191861423) (lf 132507191861423)) (lf 3424633)) (node (node (lf 93091568025198314593337364) (lf 9150512912042392404040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 9076464695083194810382) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 115461874925636) (lf 66528306077753) (lf 66528306077753)) (lf 8043483061248158040088)))) (node (node (node (node (lf 11342651537) (lf 6198817663272125448220) (lf 11342651537) (lf 11342651537)) (node (lf 3825639449) (lf 9372062994310682837068) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 738668407570071566) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946306040904549089338) (lf 134154512400466) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 99516339626131) (lf 8043555122140730982430) (lf 99516339626131) (lf 99516339626131)) (node (lf 516153) (lf 891801246435426318) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 7305604288900155785236) (lf 6376087631) (lf 6376087631)) (lf 3293461)) (node (node (lf 52228882915351) (lf 7527082324569524437036) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399365) (lf 1157540563961659428) (lf 14027399365) (lf 14027399365)) (node (lf 136904835670185) (lf 107756703334422) (lf 136904835670185) (lf 136904835670185)) (lf 3342675)) (node (node (lf 103915460010125) (lf 9298113875234985246772) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 1157555959674814538) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 8560235090792355086362) (lf 68727597867061) (lf 68727597867061)) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 6862945485923151052828) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576115739) (lf 8855419057754612645974) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901705) (lf 130851414065166) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 1126008766681628722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47832447049751) (lf 8043618172535514284062) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450145) (lf 1157532866306408468) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 127553281785876) (lf 14966972575) (lf 14966972575)) (lf 3490079)) (node (node (lf 999903581619609742) (lf 8855355984270085161004) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8634058124478226456770) (lf 17248600134) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 137454927306954) (lf 1126010965704917014) (lf 137454927306954) (lf 137454927306954)) (lf 3162467)) (node (node (lf 3288719401) (lf 9372062982216054931510) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1157560360137310318) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 8781532974780047196196) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1144052856904466556))) (node (node (node (lf 113260302041231) (lf 9371765730346996776988) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107771) (lf 88520216551438) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195859) (lf 9002893891570336563214) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578824383) (lf 8781596046065551425610) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 87421711769747) (lf 9371927861033094037534) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377215173) (lf 141300398063638) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777825) (lf 9003083046053221351444) (lf 1777825) (lf 1777825)) (lf 3391797)) (node (node (lf 99517413531813) (lf 9298276000423524368428) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 16510099574) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 9076536759274302636058) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)) (node (node (lf 32439284441139) (lf 9298140900131284402234) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 666610811652964366) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775308983) (lf 9224471005331995918372) (lf 136905775308983) (lf 136905775308983)) (lf 9371765723749927010320))) (node (node (node (lf 14161191059) (lf 8043708243428550230044) (lf 14161191059) (lf 14161191059)) (node (lf 4228341807) (lf 945844441829752844) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 9003083042754686468110) (lf 138003407855771) (lf 138003407855771)) (lf 3350935)) (node (node (lf 51129237069845) (lf 9298077839840896450600) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646665) (lf 17248239642) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 891802890870751254) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 1333122668064800809) (lf 9372062977818008420398) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 122609439695047) (lf 1157555959272161348) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 7305793443383040573466) (lf 140203773255855) (lf 140203773255855)) (lf 3539321)) (node (node (lf 134702859460773) (lf 9298239987019668127816) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 78068681195534) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445145505848) (lf 137452107808836) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371657641756916432920)))) (node (node (node (node (lf 11275534480) (lf 6715326497336932417564) (lf 11275534480) (lf 11275534480)) (node (lf 8120639513) (lf 8855419053356566134862) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 7748371179367729233934) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663447770) (lf 135255500439656) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 117108525703317) (lf 6862999530218191224862) (lf 117108525703317) (lf 117108525703317)) (node (lf 96718788214909369626001440) (lf 1157555955648282638) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 738671706104954900) (lf 6376054815) (lf 6376054815)) (lf 3408153)) (node (node (lf 34636696838159) (lf 7527109346167288709164) (lf 34636696838159) (lf 34636696838159)) (node (lf 15638143177) (lf 1107975676205760545) (lf 15638143177) (lf 15638143177)) (node (lf 1117020815994978472) (lf 134148203626518) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539287)) (node (node (lf 103365905588364) (lf 9150666023434607001652) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436416017) (lf 1044950573076250706) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768820) (lf 111061680865316) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539327))) (node (node (node (lf 112160656195725) (lf 8043555121041219354652) (lf 112160656195725) (lf 112160656195725)) (node (lf 11585104751533025091610) (lf 9298276023513268551766) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 882783596854001678) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 1098989367538040882) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107210772) (lf 9371783745845017919518) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 1044923634168954900) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 137448886583316) (lf 761945) (lf 761945)) (lf 3309861)) (node (node (lf 270361) (lf 8855364991469339918380) (lf 270361) (lf 270361)) (node (lf 1053962173398212802) (lf 14093533217) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181279277) (lf 1108013059601661974) (lf 7181279277) (lf 7181279277)) (lf 3309923)) (node (node (lf 3288670225) (lf 8043699252721969889338) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 1157562559563251828) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040562678857908) (lf 9002902910864219226148) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 9371630615761105649680))) (node (node (node (lf 1187857) (lf 7896044218846057807900) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 141300800765985) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 7748524301755060109326) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 120407060603027) (lf 9298275992726942973982) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878649893058) (lf 127554154201110) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2900074) (lf 10334978070) (lf 2900074) (lf 2900074)) (lf 3375425)) (node (node (lf 98967590600869) (lf 7600896323561772761134) (lf 98967590600869) (lf 98967590600869)) (node (lf 114362968211596) (lf 141300398063666) (lf 114362968211596) (lf 114362968211596)) (node (lf 13503584177088541573166) (lf 111061009776666) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3277173)) (node (node (lf 1482805) (lf 9372026955618059157562) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 666610813532012558) (lf 51132995510293) (lf 51132995510293)) (node (lf 136356019486902) (lf 14093533234) (lf 136356019486902) (lf 136356019486902)) (lf 9150666003643397701648))) (node (node (node (lf 29139004497941) (lf 8855401011470265925660) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341879) (lf 1157559254048997388) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967331868826) (lf 9932292116) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 9298086847040151207976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098593321030) (lf 1157540563290570778) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500509225) (lf 1071946878649925654) (lf 66527500509225) (lf 66527500509225)) (lf 3457353)) (node (node (lf 1384613) (lf 8043618184630142189620) (lf 1384613) (lf 1384613)) (node (lf 131405532717199) (lf 909835985037639750) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788145326) (lf 9002893898167406329882) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3277179)) (node (node (lf 1098981675520925860) (lf 8855365009061525962828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098997070629994644) (lf 1044913185855029262) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136905775456473) (lf 130855172161606) (lf 136905775456473) (lf 136905775456473)) (lf 7822230218754297856024)))) (node (node (node (node (lf 109962438312080) (lf 7600770212876601507868) (lf 109962438312080) (lf 109962438312080)) (node (lf 16711622839) (lf 9298276019115222040654) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 9076536752677232869390) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052309766652090) (lf 137454926381166) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 954862087250813074) (lf 6863008537417445982238) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2105535) (lf 1125988427059118094) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 8781388850795878055956) (lf 14967070935) (lf 14967070935)) (lf 3522841)) (node (node (lf 86441664369572614550798350) (lf 9150422824656682041388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12175328519692063703115) (lf 1157562554194542628) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1007723) (lf 945863679390810134) (lf 1007723) (lf 1007723)) (lf 3318163)) (node (node (lf 11142328850567662002190) (lf 8043618185729653817398) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948559) (lf 1157560358258262098) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 134151425392676) (lf 139104933028053) (lf 139104933028053)) (lf 878304192522305566))) (node (node (node (lf 1171471) (lf 6715398554930970476572) (lf 1171471) (lf 1171471)) (node (lf 137451705696443) (lf 9372026973210245202010) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 1044913185855258638) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 7748524331441874059332) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14563877013) (lf 9298077834343338311710) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1157559254585868308) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1098959680723894292) (lf 729121) (lf 729121)) (lf 3506473)) (node (node (lf 1319065) (lf 9371900847131911159852) (lf 1319065) (lf 1319065)) (node (lf 42336231399437) (lf 15570575464) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389238829) (lf 90170288537626) (lf 8389238829) (lf 8389238829)) (lf 3178861)) (node (node (lf 11879702697) (lf 9371864826031473524794) (lf 11879702697) (lf 11879702697)) (node (lf 120410819158163) (lf 9395421196) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440148023) (lf 8781559996377811468324) (lf 66528440148023) (lf 66528440148023)) (lf 9371648630159615164432))) (node (node (node (lf 10035389090458612408332) (lf 9297996768450533867548) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16980091067) (lf 137449759055994) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 9224281842053018107918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056881)) (node (node (lf 837756402579759250) (lf 8043618178033072422952) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 47834058006599) (lf 134151224066070) (lf 47834058006599) (lf 47834058006599)) (node (lf 15705342146) (lf 945840589646282774) (lf 15705342146) (lf 15705342146)) (lf 3506497)) (node (node (lf 12282355881) (lf 9371783754641110941742) (lf 12282355881) (lf 12282355881)) (node (lf 43435743043599) (lf 141302814277682) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090831) (lf 134150754304026) (lf 132507192090831) (lf 132507192090831)) (lf 3252619)) (node (node (lf 64324987412517) (lf 9150503904843137646664) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 7748299121773691174926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393833) (lf 16509747250) (lf 66528440393833) (lf 66528440393833)) (lf 5829873772398985314328))) (node (node (node (lf 1243022086335823893) (lf 9371927859933582409756) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325111) (lf 725164211931660302) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 1044916484389912596) (lf 6241869901) (lf 6241869901)) (lf 3375377)) (node (node (lf 103914386186389) (lf 9372026945722454507560) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595147973) (lf 1098966830100152346) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 13288128534) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260747)) (node (node (lf 1515689) (lf 7822338320538517733428) (lf 1515689) (lf 1515689)) (node (lf 131406606491791) (lf 1157555959406379078) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991730552880) (lf 8560181047596826542106) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391869)) (node (node (lf 9002857885867424645268) (lf 9298122895628379537484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 6051225688587089690638) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 115462277578826) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8043618169236979400728))))) (node (node (node (node (node (lf 188431) (lf 9372026936926361485336) (lf 188431) (lf 188431)) (node (lf 16577454263) (lf 9298239989218691383372) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 8781343811501069385742) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 137452510462026) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86321931657363) (lf 8043537107742221467678) (lf 86321931657363) (lf 86321931657363)) (node (lf 17114325175) (lf 88520215904270) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 6051225691885624573972) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 1302559) (lf 9297942734051098345516) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 11007172644) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803273) (lf 16375513110) (lf 136905372803273) (lf 136905372803273)) (lf 3227987)) (node (node (lf 4094009381) (lf 7896161325630509187124) (lf 4094009381) (lf 4094009381)) (node (lf 5436465229) (lf 1157540566511796298) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011328954544) (lf 8560199061995336056858) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3539325))) (node (node (node (lf 42334217805837) (lf 9150296715071022415900) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 9372026969911710318676) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 111060204470286) (lf 5973401625) (lf 5973401625)) (node (lf 8389615677) (lf 945864778902454322) (lf 8389615677) (lf 8389615677))) (node (node (lf 47830836387863) (lf 7600896314765679738910) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515697) (lf 17248190484) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 108861583835156) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 999887088878043278) (lf 7600977387255553949740) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 129206509478091) (lf 17248583748) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 1071967769371164694) (lf 16846282987) (lf 16846282987)) (lf 3490145)) (node (node (lf 16040583343) (lf 9150666024534118629430) (lf 16040583343) (lf 16040583343)) (node (lf 16174948553) (lf 1126027460996972648) (lf 16174948553) (lf 16174948553)) (node (lf 139104664330421) (lf 1044925280483164196) (lf 139104664330421) (lf 139104664330421)) (lf 1144026468625399884))) (node (node (node (lf 113810124972175) (lf 6863008536317934354460) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124085) (lf 9372063014101892137072) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 7305793436785970806798) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 9224281872839343685702) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738724379) (lf 8855419026968287068190) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521466949) (lf 1318934) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 8560199058696801173524) (lf 1826977) (lf 1826977)) (lf 3277107)) (node (node (lf 160531650773029) (lf 9150666019036560490540) (lf 160531650773029) (lf 160531650773029)) (node (lf 6241755205) (lf 16375513121) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 8560027925209495666714) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 16174686381) (lf 8043744288718243676218) (lf 16174686381) (lf 16174686381)) (node (lf 981902380672499858) (lf 115458116829196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1684415537855774774) (lf 9076870031144286797860) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371657637358869921808))) (node (node (node (lf 114910844559501) (lf 8855355975473992138780) (lf 114910844559501) (lf 114910844559501)) (node (lf 16980091053) (lf 1157532865769537548) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 9224317870850037137422) (lf 122610245001371) (lf 122610245001371)) (lf 3187075)) (node (node (lf 1286173) (lf 8043681228427855724584) (lf 1286173) (lf 1286173)) (node (lf 113263121064130) (lf 1157515274522755098) (lf 113263121064130) (lf 113263121064130)) (node (lf 16443547813) (lf 11006148630) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 1384489) (lf 9150666020136072118318) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 1157536168062566468) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 909811792090644506) (lf 140203773485263) (lf 140203773485263)) (lf 3449251)) (node (node (lf 93091568025198314593222676) (lf 9298122893429356281928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 693632409685639182) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305946681) (lf 127556503011396) (lf 66528305946681) (lf 66528305946681)) (lf 9371648634557661675544)))) (node (node (node (node (lf 13490135185) (lf 6346391615862070296604) (lf 13490135185) (lf 13490135185)) (node (lf 8120639541) (lf 9372081008709192351820) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 7231862345302922264590) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140459) (lf 135254024044626) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117108525670547) (lf 9371720695450234617886) (lf 117108525670547) (lf 117108525670547)) (node (lf 516145) (lf 945844441963970574) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 7453178241490100633620) (lf 8523604059) (lf 8523604059)) (lf 3326229)) (node (node (lf 34636696870927) (lf 7822230229749414133804) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564270277) (lf 1157552658589745188) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621449416) (lf 111055640870934) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391829)) (node (node (lf 846773498580074636) (lf 9371900851529957670964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 1157559258209747018) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 11006263332) (lf 66528305913909) (lf 66528305913909)) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 8043537106642709839900) (lf 112711552868493) (lf 112711552868493)) (node (lf 67624193450035) (lf 9150666042126304673878) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 134149948997646) (lf 5973286937) (lf 5973286937)) (node (lf 140754468946164) (lf 945866977925742642) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10256777044239291973655) (lf 8855274911780210950174) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 2105521) (lf 1157533965818052628) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 130851816718356) (lf 17114587295) (lf 17114587295)) (lf 3178789)) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 981897982156300482) (lf 13557309514) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8389533803) (lf 1108000964973576214) (lf 8389533803) (lf 8389533803)) (lf 3195235)) (node (node (lf 3288719377) (lf 9372080996614564446262) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 1126030759531855982) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 7453376408669798318116) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 5756068777307456864272))) (node (node (node (lf 113261375783055) (lf 7527109337371195686940) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074909) (lf 88520619204628) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 9076680867865308987406) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 8781695125257353756746) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008792731) (lf 9150666011339979096094) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 141300532297750) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105553) (lf 9076870022348193775636) (lf 2105553) (lf 2105553)) (lf 3359031)) (node (node (lf 125905692598437) (lf 9372062976718496792620) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713566560397) (lf 17248993398) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 10335174682) (lf 62129856700463) (lf 62129856700463)) (lf 3506545)) (node (node (lf 168228903354419) (lf 9371927876426256826426) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158341) (lf 5682263785514463297550) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310192311) (lf 13153894450) (lf 140204310192311) (lf 140204310192311)) (lf 8043618164838932889616))) (node (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 4228341791) (lf 1157540562351046668) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 9076897040647423164430) (lf 138003407790235) (lf 138003407790235)) (lf 3416479)) (node (node (lf 33537051025421) (lf 9371864816135868874792) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259987013) (lf 141297579343898) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 909817289648668694) (lf 66528037642313) (lf 66528037642313)) (lf 3211591)) (node (node (lf 10920940896786848227364) (lf 9372080992216517935150) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 131405532717255) (lf 1157559257807093828) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788374734) (lf 7748515301152875118618) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3187075)) (node (node (lf 134702859460757) (lf 9372026963314640552008) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098997070630109380) (lf 882783596853772302) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955257345633878072) (lf 111063962566726) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7527046284777389129752)))) (node (node (node (node (lf 13423018128) (lf 6862900449926877265948) (lf 13423018128) (lf 13423018128)) (node (lf 12416639157) (lf 9150666037728258162766) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 8560027918612425900046) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663447738) (lf 137454523727976) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 117110136316053) (lf 7822230222052832739358) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 1098966829294845966) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 7305649324896429572116) (lf 8523604047) (lf 8523604047)) (lf 3424537)) (node (node (lf 52228882882575) (lf 7600896322462261133356) (lf 52228882882575) (lf 52228882882575)) (node (lf 8560262142083443769540) (lf 1107975676944629796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 135247849472022) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359067)) (node (node (lf 103365704188044) (lf 9298239976024551850036) (lf 103365704188044) (lf 103365704188044)) (node (lf 7583965201) (lf 1157552661676752978) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 115459727441956) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 878288799225069596))) (node (node (node (lf 112161729937549) (lf 8855211860285916020764) (lf 112161729937549) (lf 112161729937549)) (node (lf 138001394393243) (lf 9372081014206750490710) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 891790796242960398) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 1126010965704917042) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10330573028833030774806) (lf 8043681222930297585694) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1630403) (lf 1157552657516003348) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 891794094777843732) (lf 761937) (lf 761937)) (lf 3326245)) (node (node (lf 270353) (lf 9298086849239174463532) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 14094180434) (lf 1679437) (lf 1679437)) (node (lf 8389533773) (lf 1126027458379579414) (lf 8389533773) (lf 8389533773)) (lf 3342691)) (node (node (lf 7583703081) (lf 8855355991966666555450) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 1126035157578367094) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023543) (lf 9224263839749136498724) (lf 2023543) (lf 2023543)) (lf 5829873768000938803216))) (node (node (node (lf 10035389081661512728588) (lf 8043618171436002656284) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8389107741) (lf 141302814277665) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 9002902898769591320590) (lf 50033349713947) (lf 50033349713947)) (lf 1056895)) (node (node (lf 102815008776339) (lf 9372080983420424912926) (lf 102815008776339) (lf 102815008776339)) (node (lf 1026937276696404162) (lf 141302814277654) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925349) (lf 84665750994966) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 125355869667493) (lf 8043618181331607306286) (lf 125355869667493) (lf 125355869667493)) (node (lf 1695823) (lf 141300800766002) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 115459056353306) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3309941)) (node (node (lf 64325255864371) (lf 9372062984415078187066) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 7231790287708884205582) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050661371592886) (lf 15570108466) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9372026932528314974224))) (node (node (node (lf 46731190542357) (lf 8855419025868775440412) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243487) (lf 1157562552583929868) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967331803290) (lf 81367216078868) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 8855419032465845207080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12101532535098593321028) (lf 1044923634571608090) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098120) (lf 1125990074983677974) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539273)) (node (node (lf 15637749925) (lf 8855274923874838855732) (lf 15637749925) (lf 15637749925)) (node (lf 131406606491847) (lf 1157536168196784198) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144045712696787118) (lf 9224254827052323602458) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3309947)) (node (node (lf 1098981675520925844) (lf 9298086866831360507980) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 1098956382188781582) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 134153707094086) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9297969744653746339864)))) (node (node (node (node (lf 1155085) (lf 7822131141761518780444) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 9372062995410194464846) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 9224110705267177717774) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2072701) (lf 135256305746036) (lf 2072701) (lf 2072701))) (node (node (lf 954862087519248530) (lf 8043600158137004769310) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548473) (lf 1157509776561881108) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 9076536755975767752724) (lf 14967070927) (lf 14967070927)) (lf 3293467)) (node (node (lf 86441664369572614550765582) (lf 9297996777246626889772) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486246156383649867) (lf 409633) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 876619) (lf 1071964470836232214) (lf 876619) (lf 876619)) (lf 3375457)) (node (node (lf 11142328850567662002190) (lf 9371846809433940754486) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027448465) (lf 1157562557281550418) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 135250937036836) (lf 139104933028021) (lf 139104933028021)) (lf 981891931754414110))) (node (node (node (lf 25840603766799) (lf 6862972507520915324956) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261210) (lf 9298276025712291807322) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 1071934784022134798) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747998) (lf 9002956971651933814852) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 972878685320454292) (lf 9371864810638310735902) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 46734412161093) (lf 1157560354097512468) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 8560181044298291658772) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)) (node (node (lf 1319057) (lf 9371909854331165917228) (lf 1319057) (lf 1319057)) (node (lf 6241755211) (lf 17248878696) (lf 6241755211) (lf 6241755211)) (node (lf 1639378441600843852) (lf 738675004639838234) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3244397)) (node (node (lf 11879702673) (lf 8043708259921224646714) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 84671790792716) (lf 120410953375891) (lf 120410953375891)) (node (lf 69826975031351) (lf 9224281854147646013476) (lf 69826975031351) (lf 69826975031351)) (lf 6346391609265000529936))) (node (node (node (lf 9731956877) (lf 9371783744745506291740) (lf 9731956877) (lf 9731956877)) (node (lf 12685058221) (lf 1157503178955145228) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 8560235084195285319694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105599)) (node (node (lf 981871590655615122) (lf 8855274917277769089064) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5839069255) (lf 141303619682326) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 1044919782924828694) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 12215238824) (lf 8855355985369596788782) (lf 12215238824) (lf 12215238824)) (node (lf 61028197556239) (lf 141303619682354) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 135250265948186) (lf 132507192090799) (lf 132507192090799)) (lf 3277175)) (node (node (lf 64324987412501) (lf 9298077857433082495048) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 8559955861018387841038) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393817) (lf 16778215474) (lf 66528440393817) (lf 66528440393817)) (lf 6346382606463792283672))) (node (node (node (lf 1243039678521868309) (lf 9298239962830412316700) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325103) (lf 738678859104550926) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 1071938082556788756) (lf 8389369947) (lf 8389369947)) (lf 3408145)) (node (node (lf 103914386137229) (lf 9372062974519473537064) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490512069) (lf 1157559254988521498) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 13556596758) (lf 132506789388457) (lf 132506789388457)) (lf 3293515)) (node (node (lf 15637881001) (lf 8855355988668131672116) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125297862) (lf 1157559257941311558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 9002902905366661087258) (lf 132507192074449) (lf 132507192074449)) (lf 3416479)) (node (node (lf 1499191) (lf 8855419052257054507084) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 84671925010446) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315)) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 581647) (lf 9298275989428408090648) (lf 581647) (lf 581647)) (node (lf 135252682408119) (lf 9372026965513663807564) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215151126) (lf 9002704740385986658318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946306041455445885018) (lf 127557442535506) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 99516071190675) (lf 6862963501421172195358) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226783) (lf 882794047180668942) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 84672327663636) (lf 8389369885) (lf 8389369885)) (lf 3178773)) (node (node (lf 17044242358287) (lf 9371729710346070769708) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638012103) (lf 17248321572) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 16509747222) (lf 136905372803241) (lf 136905372803241)) (lf 3277139)) (node (node (lf 3020201997) (lf 8855392017465150701620) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 1044946175029739594) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 8781559990880253329434) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 1207006484530167821) (lf 9297870667660967264284) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1531963) (lf 9298276022413756923988) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 115458251046926) (lf 8120901717) (lf 8120901717)) (node (lf 8389566557) (lf 1044943972181000242) (lf 8389566557) (lf 8389566557))) (node (node (lf 3691192343) (lf 7822257243650597011486) (lf 3691192343) (lf 3691192343)) (node (lf 1515681) (lf 88520618557460) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 111060607123476) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 999903581619609754) (lf 7896125292435443646508) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 129207314784459) (lf 13288128545) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 1098989367538040854) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 16040452239) (lf 9372026953419035902006) (lf 16040452239) (lf 16040452239)) (node (lf 14027399313) (lf 1157562558757945448) (lf 14027399313) (lf 14027399313)) (node (lf 134705544077493) (lf 7453367401470543560740) (lf 134705544077493) (lf 134705544077493)) (lf 1135039060579942512))) (node (node (node (lf 113811198713999) (lf 7896026204447548293148) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124077) (lf 9372081028500401651824) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 7748515294555805351950) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889967) (lf 9224317901636362715206) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50031738740763) (lf 9150566932148176764958) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 2105366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 9002920916466635718676) (lf 1777873) (lf 1777873)) (lf 3309875)) (node (node (lf 160532187643941) (lf 9298239971626505338924) (lf 160532187643941) (lf 160532187643941)) (node (lf 5167947789) (lf 16375881844) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574827) (lf 8781388854094412939290) (lf 69826572574827) (lf 69826572574827)) (lf 3309935)) (node (node (lf 11879653521) (lf 8855419042361449857082) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 9224443983734231646244) (lf 140204444672215) (lf 140204444672215)) (lf 8855211853688846254096))) (node (node (node (lf 7674638256168252850316) (lf 9298077833243826683932) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 891789700690919436) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 9003056021156922195982) (lf 138003407855819) (lf 138003407855819)) (lf 3252619)) (node (node (lf 15944730714125) (lf 9371846801737359360040) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661167575234) (lf 10335035418) (lf 117661167575234) (lf 117661167575234)) (node (lf 15369543845) (lf 90163309215766) (lf 15369543845) (lf 15369543845)) (lf 3260741)) (node (node (lf 57727649128485) (lf 9298239972726016966702) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967751) (lf 1157540566109143108) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485231) (lf 1044919782925025306) (lf 140203773485231) (lf 140203773485231)) (lf 3473785)) (node (node (lf 134702591025317) (lf 8855419050058031251528) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 738668406630432782) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950943288) (lf 130855037943876) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 6862900447727854010392)))) (node (node (node (node (lf 13490266257) (lf 6420178592157042720796) (lf 13490266257) (lf 13490266257)) (node (lf 3825541145) (lf 8855392031758801862734) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 7305649321597894688782) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067163867) (lf 137453047332946) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 117110136283283) (lf 6862972508620426952734) (lf 117110136283283) (lf 117110136283283)) (node (lf 1056831) (lf 1157552657113350158) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 8559982885914686996500) (lf 6376087583) (lf 6376087583)) (lf 3211543)) (node (node (lf 52228882915343) (lf 9371756731943835041836) (lf 52228882915343) (lf 52228882915343)) (node (lf 15638012101) (lf 1157555957124677668) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449384) (lf 115454224252950) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424597)) (node (node (lf 103365905588388) (lf 9298122882434240004148) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965261) (lf 1157560357721391178) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 107763145932836) (lf 68727329169461) (lf 68727329169461)) (lf 3473791))) (node (node (node (lf 112711552966797) (lf 6862963500321660567580) (lf 112711552966797) (lf 112711552966797)) (node (lf 67624193450011) (lf 9298239994716249522262) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 135249460641806) (lf 8120901657) (lf 8120901657)) (node (lf 140754468946108) (lf 1044946171204288562) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1253401) (lf 9150422816960100646942) (lf 1253401) (lf 1253401)) (node (lf 2105505) (lf 909815645347594260) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 134150351650836) (lf 778329) (lf 778329)) (lf 3227941)) (node (node (lf 270367) (lf 9298077842039919706156) (lf 270367) (lf 270367)) (node (lf 1053955576194228418) (lf 13557047370) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8389484621) (lf 1071984262045827094) (lf 8389484621) (lf 8389484621)) (lf 3228003)) (node (node (lf 3288703017) (lf 8043681238323460374586) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846528083) (lf 1157562559160598638) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1117027413064843444) (lf 7748524313849688014884) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 6346364587667236257808))) (node (node (node (lf 927837191354318991) (lf 7600896313666168111132) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107765) (lf 2105377) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 9224254820455253835790) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 9003083075740035301450) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120407194837147) (lf 9298239963929923944478) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670172896167502018) (lf 141300800765974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1712289) (lf 9224443974938138624020) (lf 1712289) (lf 1712289)) (lf 3359035)) (node (node (lf 125906229469349) (lf 9372080991117006307372) (lf 125906229469349) (lf 125906229469349)) (node (lf 114362968260804) (lf 16778272890) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438094895) (lf 107762474844186) (lf 69826438094895) (lf 69826438094895)) (lf 3539313)) (node (node (lf 168229171789875) (lf 9150666026733141884986) (lf 168229171789875) (lf 168229171789875)) (node (lf 46734814781461) (lf 6051198666989325418510) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654621749462) (lf 13288128562) (lf 139654621749462) (lf 139654621749462)) (lf 9371864802941729341456))) (node (node (node (lf 115459056894099) (lf 9371900838335818137628) (lf 115459056894099) (lf 115459056894099)) (node (lf 8523341883) (lf 1157552656979132428) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868874) (lf 693635708220522516) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3449251)) (node (node (lf 51129237069837) (lf 8855364989270316662824) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729796874311) (lf 1157532866709061658) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 945846087204503574) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)) (node (node (lf 11879653541) (lf 7822239241346715402292) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 1157560357318737988) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788374702) (lf 8560172040397571784730) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3219847)) (node (node (lf 134702322458773) (lf 9372062992111659581512) (lf 134702322458773) (lf 134702322458773)) (node (lf 972894631594852500) (lf 909805195020648462) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775554793) (lf 115462009143366) (lf 136905775554793) (lf 136905775554793)) (lf 8855211858086892765208)))) (node (node (node (node (lf 13423149200) (lf 7379409283991684235292) (lf 13423149200) (lf 13423149200)) (node (lf 12416639145) (lf 9298239990318203011150) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 8781388847497343172622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 134156391448686) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 810733705035423890) (lf 8043591150937750011934) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564849) (lf 1157559254183215118) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 7453223277486374420500) (lf 6375989279) (lf 6375989279)) (lf 3473689)) (node (node (lf 52231030431767) (lf 8043618180232095678508) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663051) (lf 1157560355171254308) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 137447141163030) (lf 1925227) (lf 1925227)) (lf 3391835)) (node (node (lf 846773498580074636) (lf 9372026952319524274228) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 1157555960211685458) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 127554355527716) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 878304192388087836))) (node (node (node (lf 112161730035853) (lf 9297933718055750565916) (lf 112161730035853) (lf 112161730035853)) (node (lf 138001528610971) (lf 9150666044325327929434) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 909805195020877838) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728991) (lf 1044950569250865202) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10330573028833030774804) (lf 8043699237328807100446) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1663171) (lf 1071945231933227028) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 1044916484390141972) (lf 729169) (lf 729169)) (lf 3424553)) (node (node (lf 1319071) (lf 9371873825534146887724) (lf 1319071) (lf 1319071)) (node (lf 5436448843) (lf 17248698450) (lf 5436448843) (lf 5436448843)) (node (lf 8389533741) (lf 1099009158747635734) (lf 8389533741) (lf 8389533741)) (lf 3178857)) (node (node (lf 7583703057) (lf 9150503897146556252218) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1157562559697469558) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 7748542328248197529636) (lf 69827109511255) (lf 69827109511255)) (lf 6862891436130552741904))) (node (node (node (lf 82209907429036952849072140) (lf 8855274910680699322396) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107381) (lf 141303619682337) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 7748542316153569624078) (lf 67626072694811) (lf 67626072694811)) (lf 1056893)) (node (node (lf 120407194820755) (lf 9371765736944066543656) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276964839618) (lf 130852689133590) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876163) (lf 882790193923571734) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 125356406538405) (lf 8855274920576303972398) (lf 125356406538405) (lf 125356406538405)) (node (lf 61028331806795) (lf 115459526115378) (lf 61028331806795) (lf 61028331806795)) (node (lf 13503584176538449985582) (lf 127553684439066) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342709)) (node (node (lf 64325524299827) (lf 9372080998813587701818) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 7305577264003856629774) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654554370230) (lf 15972810802) (lf 139654554370230) (lf 139654554370230)) (lf 9298275985030361579536))) (node (node (node (lf 46732801155093) (lf 9150566931048665137180) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 725160913396727822) (lf 8523341871) (lf 8523341871)) (node (lf 1126020317460381850) (lf 909808493555531796) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 9150566937645734903848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912455614661) (lf 1157552657918656538) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 409622) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162443)) (node (node (lf 1450153) (lf 9297996781644673400884) (lf 1450153) (lf 1450153)) (node (lf 122609439662223) (lf 1157540566243360838) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 7453376403172240179226) (lf 1974385) (lf 1974385)) (lf 3342715)) (node (node (lf 1098979476296204436) (lf 8855392030659290234956) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106587207) (lf 1107963581577740302) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 135253218738246) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7896026202248525037592)))) (node (node (node (node (lf 24740957921293) (lf 7895918118056491204636) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 9529868302) (lf 5973401685) (lf 5973401685)) (node (lf 8389615733) (lf 137455329034356) (lf 8389615733) (lf 8389615733))) (node (node (lf 954862087519273109) (lf 9371765731446508404766) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548465) (lf 738678859507204116) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 9224110708565712601108) (lf 17114587355) (lf 17114587355)) (lf 3375389)) (node (node (lf 105014032031887) (lf 9371783753541599313964) (lf 105014032031887) (lf 105014032031887)) (node (lf 1486246157188956235) (lf 1318962) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255299691) (lf 1126007667169984534) (lf 8255299691) (lf 8255299691)) (lf 3408225)) (node (node (lf 11879702671) (lf 9371864823832450269238) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 1157555961688080488) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 137449960325156) (lf 136905641074869) (lf 136905641074869)) (lf 878300894926897196))) (node (node (node (lf 43432789811215) (lf 8043564128240474112028) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004373065261210) (lf 9372063002007264231514) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 1098956382189010958) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634747966) (lf 9224480030123436720196) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1269787) (lf 8043708244528061857822) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 1125988427461771284) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 9002902902068126203924) (lf 1827033) (lf 1827033)) (lf 3359023)) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 5167996941) (lf 15972810785) (lf 5167996941) (lf 5167996941)) (node (lf 1639378441600843820) (lf 7231862351899992031258) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3309933)) (node (node (lf 16174686383) (lf 8855364999165921312826) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 90169349013516) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1684415537923154006) (lf 8560235096289913225252) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6862900443329807499280))) (node (node (node (lf 114908697059469) (lf 8043681221830785957916) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685058205) (lf 10805673996) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 8781596013080202592270) (lf 122610245066955) (lf 122610245066955)) (lf 2105597)) (node (node (lf 981886983952629915) (lf 9150422822457658785832) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5839118407) (lf 141303753916438) (lf 5839118407) (lf 5839118407)) (node (lf 15638241477) (lf 1071941381091704854) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 1425576) (lf 9298077843139431333934) (lf 1425576) (lf 1425576)) (node (lf 61028197523471) (lf 141304022384690) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 137449289236506) (lf 140203907735759) (lf 140203907735759)) (lf 3375481)) (node (node (lf 64324987297813) (lf 9371864833728054919240) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 8781316789903305113614) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440393785) (lf 108864805060676) (lf 66528440393785) (lf 66528440393785)) (lf 6862891440528599253016))) (node (node (node (lf 1243039680132481045) (lf 9372026939125384740892) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325179) (lf 9529729038) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 1098959680723664916) (lf 6241869853) (lf 6241869853)) (lf 3440913)) (node (node (lf 846764701413228692) (lf 9372080988917983051816) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 128107132035271) (lf 1107974029354909722) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 14093533206) (lf 136904835899593) (lf 136904835899593)) (lf 3342667)) (node (node (lf 1908905) (lf 9371864822732938641460) (lf 1908905) (lf 1908905)) (node (lf 8191291231262545068174) (lf 1157560357452955718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731804368) (lf 9076689881661633511450) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3441021)) (node (node (lf 65424633258007) (lf 9298140910026889052236) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 693632411296284686) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 130855440597066) (lf 69827377979483) (lf 69827377979483)) (lf 8855419023669752184856))))))
set_option maxRecDepth 524288 in
private def p28465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x267c33886f305ea244415d835281271e8432e8663134e19844d58423133a13b4215865f135a194c15682a31342268c44f8071012a024c4b8884b049e08342f681290ec2065c336813f1e29268e3d0865d0cc226ac32f89ad0b1625c404a889e9343197433189a70cbe3b144d64911803a197433189a70cc226ac211899d09da10ac1c88653042617b43b1866f025204cc33f884b00521f2c0db805a8253007432e8663134e19844d58423133a13b4215865f135a04a429a87cb005a267a44fc4c9055e0aa405e47a18cba198c4d386611356108c4ce84ed0cbe26b43d089a10b12227c16a8eeb09c62e8244fc65d1342133432e865f135a198c4d38423133a14d44cf8353003a19844d584ed0f42132415782a90a6e2444016802f0f96212c44f8213041a1fe44b88003010e02f2094c65f0cba26b412a84870cc6269c1ca81b7026a19844d58653055e04a244fc65f0cba26b412a84870cc6269c1ca81b7026a19844d58653055e162421381298bda1d843b1866d0cde1a8433f872101ea015c25e80bf021e00ec094889e8847197433189a70cbe26b47a2865d0cc6269c33089ab084613bc46b800f0f9600443fc8f4b1e923c9c32e8663134e0e5433089ab085e04cc32f89ad003a016c33e867f0d0219b433786710d421a5436c8723016a16cc425802f1d8916ce32f865d135a194c26182af0536121c12a84bd01ea0a4c08b80bf1d8d108e32e86611356198c4d3865f135a1e8426684c90a6e14d4488899f1e9a16cc7a38353003a00b401787cb109604d40db848704aa3cfc33e866d0d4203d407b80711e860fbc21189a30772000a7a6c65d0cc23d2c4d545b38cba19844d589a1084e197c4d685890ca617b43b386710d721d8c337867f0cc6269c29a899f0a6e244426682ad05463d2479f8353032e0b24187813f174205b42d9814b11ad3cfe00e802d0f9604d479f4f4b8422084c46b80110ff13d260da81b711ae003c3e54f478cba198c4d3865f135a0b1c7a2c535133d3d0e05f865d0cc226ac33189a70cbe26b432984cd09920abc151807107e603fc2c3884b0bda039c3b185370a6a19bc488899f0cfe0d4c01687cb1e8306dc79fc39500b53cf622c8b849e771d8479cc77d0ef53cde1ec8ef30ec13afe2698ebf0e553cd615f86eb0cd60522799c6b30dd31c6c3744f318a1a2e8234dc6750d352af655e85db15693cbe3018b009e5b3b5c3b04f2b85821b8626986e11e531db43954101855e0a8c081806902013c9e32e8663134e197c4d682ad054614dc0c989109e4b08ec0714f2380da000a790c1df029120de32e84a909a120be417824b048e20da417c82f04a6216a78fc6590846122425e4f1d856a0ba2094c29b098604a2068c0d100053c6e32a84790c0a3c6625e86410f0e1c7278bc25f0272022c06980fe9e1f04e47874f158d960792789c13904b209ec1584f118372064a787c49d09a13c3621c83f09e030acc1cc849d1e021344191843905ad161633183a50b0929965318a6505613c2e33185849e130c8c1bf4f078daa0a4a782c5790aa93c061cc8f0109a13c0e15982d49de33bc41494f0185f20dfa77fc2b500053bf629584da9df719d43944ef98cde1d8a77bc4bd0d421df438f4ef5827200bc0804ef38efa1c32392c6730e4a12f2778c6d30f0f1e243c34eef864611c2347c76f0d1d3bb621f85f89dd7137c16a4ee987d607ca58dc50b0bf52c6658c8b1b05613b9e0a5825d03e53b96273834e824704dc0914b1f96422c7c1584ee38512191c0d44ee184f608e276fc6f90e090fee1fd83f909793b7632385d68d9f1e243674edb8a4a136a322c6550c893b6632b8487052603dc36a8ed78efa1a8276ac65b0af60a4c3a4874b0db13b4e3828ed18eb61dc2334c7090b2e19a43aa473b8eda1cea4afc6650e7614f2396c72d09a5241632f890512bd237e26182af0536035c09348dd899a0abc156802d00cd2366331866111be236427688dc8ddf1c6c3774ecf85d60bb41698b6e9d9b1494765c6630cba15b237cc75b0df13b26370876d0d813b1e093889e9d8b14dc48846b5879a3aba335c66b0d693b0e19a82c49d830adc1a682d69d7f199435681489d7b0ecc75dc2c51d7339ac3804eb7811e000a343c76d0d0d3ad61fa83b49d67073c75383b29d631c6c38447318e62134a757c4d307661cc639887078e8a1c1a756c2390c293aae3988e769d530ed40e88ea78e121c6c3634ea597560d645bf4e8389a63a0c0e84ea386b215e44f94ea180ee2aea74fc0e701013a7603580029d371cc42694e9982923a5e3608e958eda1ab2747ce8f1d273a0c2694e918cc2197c15482a30b563a240f84e8f83b6073a746c51d1ce53a2e72c86f89d13198432f83e50b513a1e0ee8e8589a6073c741c7310d8b1d143624e81866a39ca73fce710641398e26983590e661bf419049058cc6197c73189049cfb39b416046fd8e361bf273dc72f1ced39e619c831e9cef14642694e75964a0ce4739c31f1ce3199c37c4e6f863e0b14736c6f71cd71db43704e698cc2197420985ce9ccf01740264e65858e0d3a731c6630cbe14e429d8966920b241429a8902804f061c19f80e7004d398626c80028ddb1dbc37646678cce397e39784d29cbb10642e74e5b8a7214ec51c4e598eb61cba72bc3b5166d39561ac83209ca7133426482e30629) (q (ReplayFast.packedGroup 6 0x2014217801d0f52194c26182ad0536057c26d81a90a4e14942b4846f070a3d1c51d470d8cca2b0432e86630cc229147a58805042610bc00e865f148e1ea426684c9055a0aa4151829b062a004c02e816102be07942c3870d03e213940aa80290352000c43f848704aa24c403a8a2507de136c1dc85691e3924c60998ea68e1b19743308663148a3d2c402842f0266194c154829b00e21c320f2c65d0cc63cb44688661148a3d2c40282a9054607d40f2893095833d2c00c41e58cc619742da80710cc229147a58805085e04cc32f8a470ca6079451285891e890796331865d0f520792332c2a90cca0a8c0b981f292630aa414d82070126028c56e8ad50bb62b7a332cf6300e205940e9865d0cc63cb44688661148a3d2c402842f0266194c154829b0b0e07bc4dd83351eca199405180930e1b081c2da8f448ccb19743308663148a084c21781330cbe291c32980b315922b0456586930d3219f43368673028e120438687690d5a0f642f48665075616d4360893103993d96330865f09c61b542d44f6385520a8c0b981f0926319743308663148a13242618adf083624c27acc6610cbe0f842d446958eca1a52796c2a905363d64103865d0cc61ea479680029ec3198432f84c90f9e0fbc2d64f2d8cba198c3d4829b09860abc0938f31017e16d43308a451e962014109842f0266007432f8a470ca63d74036887f0f9e121c12a858701ea3cb42f44f598cba19842e88f588f9f197c32e8663148e198452284c905520a8c0fa83f10f9d3d66049865d0cc61ea47ac800292e321fc24380731e2a25c40594f5f8dae0a4a7acc65d0cc2198c52284c909860abc14d8f590b7628c420d806d024d3d6632e86631e96201426484c31ebe01b456f841b1eb13d7e26182af0536049a7aec2af0546032c07f4f5b847a274a7acc0a914613d5e15482a303e51f3e51287cf132d3d5626f850c9ea704cc05b805b1ea31a543b2867e9e9f04cc3b187690cde19cc33f86d70d32015c149811301653d3632f865d0cc6291c3308a450b12162c5128095132d1b363c486cc9e970074331865d0f52000c15782a9099202f4038865f0cba198c5238661148a194c261829b00d201ac0448087010a049c51289970b5a21fc46884810b12093c52b8f1515fa1a9c061867314761e0c7a4c4730bfa18aa7a3c1310186123c77bcef701e93d1610985e9016e1da47a1c7270d313cfe331865d034e15ba799cb7917120d645cf4f3180d2000a78ac25501ed0e16331865d071e0e1450c499f80d60f02473c6630cba239c276899e91cf198c32e88e713d93ba6763871c8ce319c43404ec78f121aa2762c4c9098601ac20c4ea7816e25c407b4ea18b8a282e36187598ede1d624ddc0cf10d226ec46b4a0782e625fa500c6610cbe19742e785d10b560fd40fe81d313bf0ec475381cc9377198432f81ef09ca16aa45ec2dd058521a6331865f0cba21a445e8a46933f13cc47d497f89ca055a4a4cb6f06722e3a473c4ef11cd24c62dd8a3091db198432f865d149216ec51a48bd8a72253a434c6630cba14d429d89488ffb198432f808d011616b23e7c58b1d411e9626e850e8dab0aa41518ee903e119f616286759e66051a116c6630cc205fc28741e18cea1a12067c0cf11ae3c52067c65d0cbe28343318a071d8a198432e8a0b0cc6281c06788ed09de078459e41e585520a8c001808f03e9078633081e102a2198c067850e83c3198432e8a0b0cc6281c06788ed09de197c506897f02ae162c27284e11741033e32e86611416197c5068663140e033c4ef84ed0a6e24c40a5814d12fe162c79886610cbe16aa067c65d0cbe28343318a071d8e197400887fd001e1f3c3308a0b0cbe28342c586610cba282c106865f141a093c3318a07036e04d409f87a50ca60abc15482a3053610bc0f2807100e621a407f867d0cda1b2c3bd81e1019e0a4c36b866f0ec617a42da80d11376072c1038092819f197432f8a0d0ca61b5445e80cd019e26ec500822d08fa18aa36ac65d0f4a09b44cf467d8cc21974505820d0cbe28341278663140e06dc09a87a50ca61b5414980d1000626ec065826d11790796330865d141610bc106865f141a093c3318a07072a06dc09a89ab003a04fc32984c3055e0a6c0f286cb0cda19f434986d500ae02cc149803b022604ac45e4f27885e02da78ac65d0cc6281c32f8ec514193b1e4bf814b1d8b14dc4984e8b89c2198c33081750a1d26ae15182ad0cba198c503865f141a14dc0c98930934f1b84162472b8e56134a4d1c4d31d160c724d0c2c11e6605124cfc0d11375267605b89718d421df434949118ce21d2246bc2ad0546063a425c6630cc2143c008850c8ff3198c3308ba116221f2e0c085148f43198432e85d08b6717b417a876708471d2c37940938cc6197c32e89ad134e3b1432e8663134e197c4d680931e8904a603883f28127197433089ab01261fe41098133084626742158663134e0e44094801d005e00b442587cb036e3cfc33e867f0d0219b433786710d421a5436c87230b6602d2094c65d0cc226ac32f89ad0252162c4b880930ff2084c33189a708462674276842b0722133415682a306a6065c15d813f02960bd446b86f5036a05b433a86bc8253197433089ab01261fe41098663134e108c4ce84ed08560e4432f89ad0ca613342f685350ece) (ReplayFast.packedGroup 6 0x3dc2ea84e309ba0c544f8800309da01ac7628b790d432e5456a83ff1469175632f865d0f561984350423d93e213b459e41ef935a17543ea418d847a26ec266818d07d60d4a0c6c23d0cc2197c15682a30b5a07bc0c6423d937601c42c3865f0cba198452487ab01e60abc261829b003a00b401787d9110206dc1ca823d0006049c46a86a7145216b421380871012084c7a946a780d616ec2da80f3072a06dc038865f0cba19845248653011e02244cc8809041a09342178f4f0bd11a862d58eb70b5119ce26e84da847b197432f87ab1e6103de15a858706863cc4038801d0cbe197432984c3055e0a8c14d80030ffa01ac093877b129e20e412a8131090e03dc35386730f0618ac2fe823d08e61a823bdc29b09860abc09380f30cbe197429b888111aa1dec2ddc65f0cba198452484c909860aa414d841b040e28d404985bb01562b7a3bdc65f0cba0a6c26182af024e03cc29b88d50cc217442e781fd07ea2c8459b8aeb0186030475443438cc2197c1a189bb0f9e138c1f585a88e1f07c42d64343899a0d0c42e87a5056a1dec04982a905361f3c103870f0cc219742e784e30cbe16a41638387064a0d4243fc0f30cbe197429b801f110121a615a82fd05a521761a1885c8ef70d0c3bd885d8f4220163d287cf899a0d4a3d0c4e31eb11dee0fe87a1055e0aa426480bd068603cc261841b0f9e1f5429b86610cba253449e85bb0ef51f5632f865d11da1dec51a47cf81e6197c32e87f10a6e20223d4c7270d4d1dfe17e80188ef702a456f470f899a1c3c26d477989c6136a349c69310f6217406388288d271a4c45980c313991c5615682a309ca065a387c4e306a51c3616383528dab2bac5a8823116411a8632f865d129e22344a1870d123d1a7e15480bd00291a4e06280c1119519b62bc80f286870ab4151819283c70bf400a40f383c6197433180f310fe040434940f381e6078c26687cf06a226aa079c65f0cba198c5238255090e198452284c9055e0aa41a180bf01e628943368805017a01a436a466d884e04c410980750cd903ce1a186630cba03cc51d8ac70daa11a4331865d0f52132426182af055201a446f80bd07de0fc4468880509c60294518841909b60bf419382d28cef064c3d243878992130c172841881e70d0c32e86630f52132426182af053603cc245848f091228644688a3102560dbc791841881e7197c32e8663148e0e1c4e9860301e50e1e1c3866f85460a6c11d40f3868602fc18b865f0cba198c5238255090e04c43308a450ca60aa4151845d0e2a19dc34f877901e618ac03885870b1607d44cb4387888a197c32e866e8687198c32f865d09860abc14d812711a20d0c51d80c3070e2c04337c5290c250e1e32f865d0cc6291c151829b070d19b64ce80f2870f17f43018f5a8687197c32e8663148e0954243813103c6133426482af05520d0c1c38805017a01c47a680f315fa1a9c4dd86730f0621a41a9438786861974331829b09862b1c157812711a2197c5238661148a02940518a31012619b41c38a25076e11cc2948614870f084c2178255090e04c432982a90536162403a80f30d420e1c103466d958e1974331829b09860abc09388d1014602943308a45085e0d0c222865f148e09542438131044e23743368a250b1201d407986a315da19bc754870f07b10d0e1a186d58cba198c349c7a9000519b632e86630536130c56382af024e234432f8a470f5219845228653099210bc10980a514620edc20d84730b6a17f426d83db0b0e162c1f6899709ce1b521edc255090e18ac79d85e886871974331829b09862b1c157812711a203044e9810b0cbe291c12a84870cc2291432984c9054608f42fe846700de01c41a18a25011e02244cb88050b16083421780a50c5628c43bd841b070f19b42da87610bd10d0e32f865d0cc6291c12a84870262078c3308a450ca61624213862b0ef61dfc3c1866d0cde19cc349871f0e1e1a9c25e83db1e2a0d0c4d5832314320e2c1c387d513da003c00688fb100a084405b48dd85460a6c294823e90d3095424386530986161c2718f591e911f3e0f182ad0546064c43442d589ce0b523d2c869019d079626482af0552022405e41e38cbe19743318a470cc2291400e8f4b100a04cc217821303ca265c0f1897103c619743318f2d11a23d2c40281330f520abc15187cf01fe02fc06887a50006274c3bc80d304da19dc51d86a9091e04623e7c1e30cbe19743318a470cc229140f289970b161ea400187fd15b91e9632f865d0cc6291c3308a4503ca265c2c5824f0f52194c068800313a6034c51d847d0c0618aa0f1c65f0cba198c5238661148a07944cb858b1e5a23447a58805042610bc00e87a90ca60aa414d80a30126081c2da85e90ec219b435086cb10fe078c07c800300da1f3c7b084e30b551b2e099848700e63c520f1c65d0cc2198c5228f4b100a084c21786530cbe291c0f289970b163cb446880a301260aa414d82070b6a17a43b0866d0ef61b2c12787a9055e0a8c07f807103c6000c3fe808d15fa2894240862b0bfa08c47ad470d81863cba332cabd15750796331866105520a8c33281e51d161e940f946b98d2e0e163a586b883cb1c343328f4b0026079402e8f6509c63d64332865d0cc6055401488dd10fe033c32f865d0cc6291c12a84871e5a23443308a451e96))) (q (q (ReplayFast.packedGroup 6 0x292401484ed13e213bc47f800f0fb2004440484cd099213ac18a82af054600741af83d500e2040c440801f00e6253c0a5899887ab007432f865d0cc2292407b87ab0202220443f8021129e28340a582c71332100c514858d15750406080800286bf0074079865d0cbe1984524802909da27c427788ff001e1f640088809099a1324275831501ee0d7c1c483d51eae100e04d8101013d0f5600e865f0cba0ab415182c70b750e2607b865f0cba0aa41518abb03f62a844cc81db15510d7e07b865f0cba0abc15482a300e2040c0fd888100e62662014c65f0cba198452483d508060f540da8389061e12d432e865f00521f6409a84b70e4e1a0c02c805b06be1d3c36f86bd0e921d2c3b386990cc22924329870f11fe00440c08809085e02dc2f6807110090d7e00e80f30cbe197432984cd0af60d7c3fe8b628e1f007432f865d099a0ab4151816d027e0d4c2ddc197141a008c4a744b78cba197c1ea8389036a198452486bb02fe23fc108816a80530f541c4830f036a03dc32f865d0cc2292415784cd055a019c007800d003a23fc4048211026610bc2dd870f14521dec4a78029110201d425b80b7049a1a644cc87271eae1aec09f816c8e1f197432f80f70f5613241f98e9d07d916ee32f865d0cc22924217801d01ee1eac264802d0056000c4a7888104a212dc51483f300d60fb225bc075090624c225ac0f70cbe19743308a4901e60abc26684c9055a12dc25a8395071e1f645068067001e0034016802b003a23fc404894f11020844128893100ea1c3a1c4c3d5036a03cc32f865d0ca60abc26684c909860ab4547831516f20d7c2dd857b072a0e241c787d9143e2834033834d06fd16ee32f865d0e921d2c2dd87631011212e55a81fb03be26623b1c2af09920aa43b180bc8b771a5c3b38a5516f2197c32e86611492194c26484c3042610bc2f580b50b6a10142dd41b581e6197c32e81b5036e23fc00787d886bf197c32e84cd098615141af8383143d1a9e07b865f0cba132415d83d70d4d201607b865f0cba198452484c905520a8c0fd83f31332163451443d58cbe19744f880f7055e130c14d812b11aa201440487d517422a3c1ea8ad48fab198c33087d487ab04541ea4805855e198c33084c9055202f43b187d582fe14523b1c65f0cba130c14d82af025623543d58a8f15aa041c7988af687ab04bc32f865d0cc2292421580f309da0e4407b86530992130c10980a5146a10742da85eb0ec61d9c3b487650e961c9c39086f30d3212f417a80b707aa0aec387c0710d4f0fcc51445b38e4e1a0a1fdc1b7072a015a08cc12b022a235207bc11909d61a9c07b85870cbe19743308a490cc6194c15782a307f61f540818881100a2024109842f0bda1d8c3b2867f0e1e04c4079865f0cba0ab415187d9002606dc1ca81810b65201608c86a710951f5608c86a70cbe19743ea884b10111f5600e811909d6161c32f865d0cc2292407986530266084c21785ed0ec61d9433f87d51e821f623eac66102320fec35386630e1f003c28745bb883a28d20c6c661031916ce02d801f032e253a1fdc66102321a9c0c6c6630a19046615180f7055e063407f80bf0d4e161c32f865d0cc229243d580f30ca6132426182a9000603440368f5d01a6275c46a8a41017a16ec136812f091e20242da8213085e17a42d4875f07de1e2415d86a90b6604644f880a505fa1f520c6c3fb0cba197c387899901ee198452480f3099a13240c684ed09de27c447f8315001e0d0c15482a300621f3e0a581f0831b197c32e87cf07f6220407b87ab055e130c14d8ab5031a01d4514800300da0eec0938af71482030c46a47fd868e0d4c50647cf8cbe197407b85e7855e132415485e6831b197c32e84c907de063451443fb8cba197c07b85870cc229240798653055e132415482bb07f627c42d982130bcf02f440443fb8cba197c440865f0cba198452483fb0807084410988ff002220221fdc2fd0f4203dc2c3865f0cba198452480f30ca6132426185e7101210bc1fd84ef11fe003c3ec81b7072a1ff42f485b5082e28d42018a0d058e28a403a8ab10f9e2ab2201c131090a008402d86850d021b7c3a587290d2e12f420180b48ffb03cc1ca81b70cbe19743308a49085e04c43b187690eca1c9c33f869900b602dc0108075141a0b1c51443fb8cbe19743308a490bce202421782fd0f4204c407b858701e6194c26484c3156a2e542f680750ec61da451487650e4e0b1c3908699141a02d41c7848507f61f5620c8a348bcf0bf43d081310d4e161c32f865d0cc229240798653001a00443ec88ff036e0e542778b9516f21f3c2f387630b521d94163867f141a008402d47cf8cbe197426484c30b6a0ff420b8a348b670e44276842b0b651c3e35386610cbe074c2d546a78cbe197427286a711ae253a353c65d0cbe1a9c07b87ab055e0a8c38787159e4603fa387c71509ca13740c180310cbe1974440870f0b4e266407b8661149203cc3e789f109da2c3455a814100e623fc00588088f9f139426e865f0cba198452480f3001e1c3c47f85a709de26640a08b0c8ef7197c32e80f30a72283238ac4e30e2a2012387c2a301ee0aa4272865f0cc21c3a353c4e509c603dc32f866109920aa415185d587de1c3a0c6cab516d20f3c5ca40f78cbe19743308a490f5603cc26684c9031a) (ReplayFast.packedGroup 6 0x1d1e3058ed307691d065c0800915c51cd62a686630cba26fc2a589c08e2b0ff4387c73107691c2638483b48deb23bc47884ed11c51bce330865d11ce23f235ec6350aad1ae63b787408d530d5419046a797622e6c3d08b6e8d431cd4269469f948623e427989ea8d33181430180108d0b0ce45774683920615244804681936a14dc4dc467b866a268a33bc2ed0581199619f8a708bcf244c30289288b83245c30089408b770cfc53a454d8a9e1534079457b95f211645d744b7807e010444844b58a4639ca201c9ff13fa14dc49443d5819e198c32f89f30a92249429b89f487a7176c5a44391826201d410780b68387168426d40678386019a1c7c5210aaa0c7437e87468713154c27785c085e702e404d42af872e3c2211ec39f09a107be32d857a836b197c10f859d0bed063610c8028820310cc251839909a103de25e8ee9023902560ed81df196901e615c806b07ca0f0a014c4370179004603c80110cbe19743d584c305460a6c798800300d608e44eb86d50c2a185c2948470802300a401d865f0cba1eac07982af0546017400187d9002204d40db839500b2220433d80ff01a23d740698789017e275c46a8a410d5209b4247811a8023004407b865f0cba13241f98a29012a01d42f340958cbe197407b84c900220fcc514866114920aa41518abb0b1a040203cc2ad054619dc266835300230044187801109be0632008c029007603dc32f865d0cc2292407982a9054601e45148427012a13b427789f111fe003c00881b50fb2202409a839500b2084c340874b0d2e02dc0388077020307d44cc40958202197c32e87ab16f2025455a823d0005025632e865f00f228a43308a4901ee2e842c6899905520a8c03881f480f304040f7807916f2197c32e8095156a08f60358ec50d41025607b8ba10cbe197415482a300e202520f7c029007603dc32f865d0cc229243d580f3099213b427789f111fe0b1c00781b50022283400187d910120e3c09a8213085e016434286810dbe1d2c3948697016e01c41f883b9077628d4520847b1e3d040617e80f30cbe1974330823d149102560fa8b5b03ba2662029c6630cc20bec7aa4029950600a404a8307012a014c01480f70cbe19743308a4901e6132415482a303de07ec080899909de23fc17e801107120fcc4048077145107be04a80290cbe19743308a4901e60abc261829b05e613bc47f800f00221f64404812b11aa00f401f896d143e056c17181ee85e700a432f865d055e130c14d812b15aa23540838af7020701a477f409580a600a416c865f0cba198452480f313e20e44276842b05e61bcc3a586970faa29540808071012a202410980b6812b197432f81031332014c0798661149227c427687d5020229541c8842b00520b6417986f10eca1c8432982af09860a6c04a809102562b54514888111aa045424184bc820703cc32f865d0cc229244f884ed0faa014c080807114aa03dc5d08391085600a416c82f30de61d2c34b87ab041a163405b8a2910120224001410181ee2e84586865f0cba0aa4151884a80f3197c32e87ab0005014e0298071027e197c32e8661149203cc03c81b50202003c00688ff101213bc1088119026610bc35c80b6820301e401482fd096a06d402980710cbe19743308a4901e61f6408184ef11fe00444048213085e3d4c00e865f0cba1eac266810106a622040108a0c8207197432f87d9026a01e401482fd096a06d40298071027e198452480f30ca6040c2a2857b0e921d3c3a586df0d2e1af408c88ff002220241098f26823308440b64103855a0a6c0b981a902bd01e609f80f70cbe19743308a4901e627c427687f900f205cc00b407980f2197c32e89f100a61eac15784cd055a019c08c810309ce0b54169802d1d6e0562081c0f30cbe19743308a4909da03dc2648b6907da040c51441198cbe197402987ab1d39040e079865f0cba198452484ed0f560f3474e8b9480f3198c33087ca80a704fc01480f70cbe19743308a490f5603cc33182af099a0ab415482a300a61f64033807913e213b43fc81030f96100a081c4e705a600b40fa815880f303dc32f865d0cc2292407982fd060e003c20188ff09de2e82029c02901ee197c32e8661149203cc15784c905460464081888100a60bf418383f3080628a45d08abb14e601e4277801f133223fc0a5894e80a70abc02984c90d3d04660798395036e04d401482d90cbe19743308a49003a016c34286810dbe1d2c39486f50d2e04644f884ed08560bca08cc02901ee197c32e8661149203cc32982af0992130c14d82fd060e0fcc514842707aa100c54b8ba116da13bc1e988ff097a00444048213023202d2201c65f0cba198452480f709920fcc51483d507a21a9c5b38b690bb639a45b743d595762aac33283cd1cd22ac21afc34d006503c62178395036e04d4276805b05ea1a1436f86f48053197c32e866114921eac07982af099a132426182a3053600a427584ed09de27c447f81b5062a004400788090fb204cc109842f072a0d7c02d8f530d061a1434080710e4e1b7c3a586db0e521a5c05a812b11aa029451a841901e21c5403880f70cbe197415482a3110201d40398a2913320b1c0fd814b007103c632f865d09860a6c157812b11aa01c432982a314ba040c089811511020a4c07884bc86bf197432f80f30cc2)) (q (ReplayFast.packedGroup 6 0x36be6d7800919dd265e18789969e971ba41624ed986723b62764cec9039d3d261e183c108123c521b3c367175d3d1e30d861304b618c27a2c17f00313d060af85630a293cf610d85f6935b21a417e83351359346e0048d1a9e770bf41728355063a0cd41684f2f806606e4131818e9e5b0c7c22283c3078e0b12794c1ff1d053c9e1f08f029e3f0bfc1818f15078a103c2684ee786723b9a774c4e31dd13c6e03980b69e2b11842684f098c3218c414a86509df714fc77ac73b0e553bb62da841a9dd7138c1694ee987c20b5a773c4d31dbf1ba476ccaf9143f0d5450f4ed39cd60b02768c5250ce53b161ac89a29d770e6c2c04cf1801233c275bcedf07653a9e0d38e9782fe057a746c52513a539f630e853e9cef15e427c41a1834239b60bc815e9cc70f441d84a3588aa28d272ec1ff15dd396616b83c70765278e78e82e706aa0bac4f14baf85ee0b925bcc35905c12dde18382e48d571aac1494b63860e0b9a58dc3c715592bf619a83c705ad2be619c89a295ef0acc26f84da95e739b418e4aef83b6073256fc3f515a30bf41734acd8c3a14f2565c05d002d1d4e19c831d06aa0b94175875295930d54560c2fd05c92af60fe816502c12aee2ed8594955b1df426941eb940e05cc0f5815f02c20a041584aab82e6057a550c16302be047c547c217040d25fe0b98154846f0ce411ac4551ce5079e11a823682e3079c0b8897e94eb0d544d14a7183ba073211bc23705611d863b08f390c5505be0d0816f02bd29760e985ae94ab0e6c52a49ad935a0b9252ac1c91e15292619c83cf0589291e0fe8162948b05940a24a418ea20c844dcc3f5137128ee22a82e505ce0d541fa8a3586423b7c3a84a3185fa0b42514ceb10d6528960d3815e943f0b9450ec2eb058128661bc82e4941b07644f349df87a207744ef49ff8332058a4f8c2eb13df0d541724765879e1d924f6c1db13cf3a640e649e39cfa0c724ebc1650332057a4e9c2b30ef1273639687590b8527063928790937f0bac17249bb8c3a15dc29e49b986aa3c724d8c339058926b61aa831c8efb3ac41d8476f85c20c74175833505a51db676f831e8ecb3aec1d8475b83a21b2437f475386720b023a8c45507691d162e283b50c66111430d473d84de3c6a1edc65707b51c9e0988ed8872310a41c8471b82623c52368c661163517b632c85ec8bd719642f540f5826203d2320c6550c81190e32a86428c7b195431e463f8caa18fa02ac13500a917a632c85e880b704d402d4057826a015a05bc133016d02ce09980b2816b04cc05a462b8cae18aa355c7270d551b2636886c88d1b1b44346469d8e361a72345c71b0d1519e638d86788e231d9438846f18eca1bc238bc77d0e2d1ce63a287528d131d1434447378eb61cf2399c76f0e711ca63b687508e471db439b44d38e66134a25ec72909791c8639184bc8e3f1c8425e471d8e3e12f236dc71d09790a4e36d82928db31b64149445b8cae12342ff847d08b526ae1598002823704bc08d4059826a016208ec12f0239267e29488d4855f1274157499d8cc23bb2033c13d00cd00a609d802887f704d41fd49998572267a4cbc2b31dd525c610e8ee681ff04e407f42d385660b4a197c2b7065d04ae09b812a824f04dc09345838cc6160a2c0c6630b0115fe331857e85a30acc16842d785660b5a1e0c2b907810efe15c83be859f0acc16742e7856a0b9a172c2b505c90f0e15c83c2878b0ae41e2432b856e0caa199c2b7066502f609d80bc865b0adc1964331856e0cc2318c65f0c6117ee33085fa8ca3197432845f98cc217e22fbc6610bed17d633085f4824b04dc092464f8cba193a326c65d0c9918be32f862e8c5b197c316418d827606324b6c2631de91b5e0b582930dae1ade3b286b692c3187430c46dd852612f477d86dc8da71b4c14946df85261b7c36e494f80ba00d2174c2b506f20ba24a6c05d009524c602e8048924b0ff42298901864223fe76f83b48e87134c72c87428f130ce474646bd8a3e1af235fc7890d7d23f61fa870e91f700240038a7891ef08c428d8e828e13198432e85d103fa1c2247ac6610cba13242618e5c91e3148473f466d8c6a19b2384c4d30e663a0c38d86990e1123b632f865d0c29239e30f8ba091ab197c32e88d491cb3adc0fd48e3899a1324165831491bf2cac59e82ed16491bd633186f511be13cc27789e091bf198c3308a1509e2278a46ec4690665236632f865d08ce184a3aec7450eb91dce3a287728deb198c33086f491ab11b430948d18cc21d8c47b84ed11c9232e30f801091031484731487f9d2e073a356c4d31e521ab242ec85d1e7a2bca42ec45708a62bc2425c4c308ea01b423747198cc6197c0798a390c02271a22dc45b0c821c6439387908e5f147c30f8e770c123b4439748098eb61d0a402c51f0c6a1dc23d2c535019d19965c786350f4915ee26184750cc6197c5c5857b0cca100a3fec2eb02ca14523fcc4591cfd1f66291845906411dc630586678cce1dc23eac2271d051f2e22b870e8ef7146435047638cc619844f38a3709e623d23a5c74b0ef62dfa3a5c7630e951eae50e89610a9628523bdcb7708022b323b1c3fd080a2b42379c6f30cc6198434f860111b2273c27989b08d3f198c330865f0d3d1d2e5cd83ff15bd1d265bc800915a91bce330865d01e6239c37984f113dd) (ReplayFast.packedGroup 6 0x2e7474d89a30e0e0b6c1d842ef89da03cc04882eb09d60bbc4838bb7075e3c0c2ed85b7078e3a6c5d987070f420ec45ce42ef8cbe0334222865d0c262cac27680f309b2149417785b70bb61334261837d09d6198c26488df16622d0c5a483590f42105c50842ef899a130c1be84ed01e60334246842b0122198c32f865314b22e3c5bf8bab1d4a0bbc7678a17066a11f41c7872504ee1e4432046a782e6006231bc65f0cba130c15184711dc2185a066c4ed05d60ebc066872b0e7618dc29e40cd875e0bac0668637866a0b4c31b468586b22daa337cb9106722dc231bcb310b230ce459243af8a3a2cc2066ce7309da0bac26680cd069e3c0c1e383af171a1e8474d8fd517090ebe1e386610cba161c2ed858b171e173c1fa8591170a1cc41d745918cc60aa415183b707c607d44c840cd89da0bac27586630cc2197c4fe8e9b05a61c1c7d08b6505ce0fd40668b851cd20edc2d48fa5171d0336330865f075e3eec1e386a681230bac330865f0bfa1644079851b019a17fc30f80910c6e19bc3428e730d4f16a45c646858cc613341a7872b1cd627f407986610cba0f1c7e985cf13f216dc1628b6e8cdf3c0c342866f1d361c1c1e382bb0f421a9c1fa83af1ce62e12353c0f30cc6198432e8a2b0b6e173c1d986a68d0b17f4261846f0f4219be7398b8c8c6f198c33084cd146e280c425862593560d3a048c0cd0b2203cc30085fd0cc61984048866f139d0246066859101e617fc2fe84c305460a6c04880bf08ea08fc38c409185d6164419a80cd05a6146c0798091092a1894079896b16c9189627582eb0b220cd406682d301e6024431b89490c4a187c330865f09920ce47d08b8d056a39a42d4811b9e620fba048c2eb066a033416986250d0a10ac1c686230ca61c740488ed702351a16528833914a518963428af0823717f4175859101e603342ff86230c4a046c30f84eb0cc2197c3d383391f422e342d48fd305cd1e9e07986630cc2197c32e8b6516da0cfc2d480f51fa6173c43985b71291046e19a866310ea0b4c07a8347067e2d92048c0cd0c4610ac329838d0e4a13cc29d83350c3e164407985ff0bfa0bac33184c909860244791846f05a625242db841b145502463b4879101e617f426185b50bd20a2c109820d0c8a1514048846f05723bf2048c66305520a8c468893f0ffe264404887ce819b146c2c880f30bfa0bac33186610cbe197432984c314861e9c21589b708de28e434c848d10ba1cac4e880bf0e7614f429f8335071a11ec16989d50b6a0e1c43e80cd119e046c2e74387826209440128ef68237194c26684c3025e09e439286db0f223b1c322811b0a8a00ec1c0838693ab198c32f84c301e6198452184c9129216dc20d8a2e936f197c33185910bfa26dc33789d0936f197c33185910bfa130c34c8a391e4611d22c8c59109da187c29a89d50c0217fc5a485fd05460a6c11d85fd0cc2133426189b7147e0d3c3d0846e93ab17f426684c305460a6c067834f16921e8411d846f13a928f653a82e48b7f18d42df4591966213b42fe82eb0cc2197c26684c31fba14e4504834f1e0616442378a3d08a62cda2c8c3c7099a197c3308a09069e148c3d0872b0e5216445a44fdd8a463f7477acef50a853f7619a833905a62c927edc14b031d3f66154829b040d3f5e0ef81469fab1c1c1d94fd389860edc2374b218cc2197c2d483c7166e28045904fd18dc20afa7e7cf3f15063f360028ac69f4b176c5c64a3f8cc2197c51e860113912756330865d147e1a644ea499f9f4a2d0a476c2a3053623b44cf82389f97147c2694fc786de3f1a7e4c6630cba0db42b64fc79526001456c4fc5866a0b023bec77d0a8d3f0e1e68aac9f8313241db83ec9f733ac43748fb89f7f3d641614fbd8a3e1a827ddc3cd075d3ee61e682c31f6f3d641d74fb58676268a7d9cf390e393ec61e38faf8dc20b0a7d6cfa90b89259637e89ac8f57259433186610cba1eaa7d5c4530769259e2a489669f531d7474d4e939d2607324abcb95079a2e824a9c9530cc619744ab895a9f4f2e6c31a8b9c9f4b2d4431a8b4c92af15244ab4fa3974e18d45d145478a8e134a745ce8b16791a0e331865d0d0525ae2ff8e7e92cb153433186610cba25942a4896a9f432e245ba82ed16c9241e5c08b7105da2e9a341cfa10d06241a7d0c54d0cc61974499854b126d3e7e1768f2a9f3b162c5d44f9b8ad61942148c1350e421c7c338869500b20a4405b48bb837e1602433c8bb0182219a7ccc5791dea1502544ca87151213427cbc46b00da0f0a7cac5d90b853e4e0cc8a469f230d6418e4f8f8502081a7c6c6f906393e2e254837c95ab0bac1734ad395aa2b4c1584f89823e068c0284f878c563ce47834f858af213d42db85509e5b0ce47964f8383fa05820e2c4e103020c1c7b0815505ca071475d4f8188d601b41e24f7f83fe0742791c2b91e4529b612e81b9056129ae5368a6b05613df62ed84fa9ef70f342cb4f798bb6164a7bbc1c50b013dd6314847d0db93dce1ad831c9ee334441768d0a9cf3115473c4f6f87360b927b6c17502bd3bc677886429ed7115472f84d30df23ac452049b993721d427b4c3f51e393d9e37b8f659cd626c2033c3a300cd3d8e1bc82e50b0a15c27b0c4e103020c1c2884f5b87623d661758f5587ea0b9a7a7c33505ad3d3618e85390aa9)))) (q (q (q (ReplayFast.packedGroup 6 0x227c11f80f304f2198c32f883508b601ac36a80ff13a2271c42b85ff01862c0241ac4d511b220d4079445b878a135446c829b054608fc1d583170992130c20e85b50daa03cc331865f13a2116c4e3485d90ba2bac43e889f89aa2364151829b08d201b4792487d89860a6c791812690bb135446c865d09860a8c14d80bf024e08fc42e86d51165217626a88d905360a8c05f823f0986049c39a86630cbe217443e88cf115a18043a0487d853602fc26181270af21d0414d82a3047e197c36a8b3d11621374439c61f1691217626a88d9106b1cd42a28e69133d1cd67e687348fdf11a419847358bc620d43f787350bc60dcc541483595b20dcc53c47ff9152226c05487e68fdf178c26a8fc91f8d1d2e73582c48bc7135446c84d705460a6c46e823f09aa135c46e8ecb11b21d2c27384e309f21cc42f1474b89aa135c46e88d90daa1d2a3b7cb43133e1dbc07987cf89ba15e459e474b8e9619ec261829b09aa135c46e81271d96133415681a900960cbc02e83528edf2d444cf88cb16911d2e26a8ecb16851cd60048b7a8cf71cd44a945e385460ab40c7829b047e198c330865f0cba0aa436a81f3122a247c48c891b123a24242a48f9c89f30d3419744178026140c00a437f831e00c21adc7a70a8a0c5c1ad84cd09860df42bc84eb0a32161c33186610cbe0ab41518a17142a16242c58a0f1cbe260c47188090dea3c140a78199031e13a434182cd0a7627ca16dcbab1cd22e5a048c6290db902361ad8b2b011a23ec32e8663034e15ca046c4f905b6024428e8417099a130c1aa837f0cf60acc15182d705a601740198003011a3c3479180fe89f30d6c27c8091099a0d442f183550a3a1d2c4d145e38cc619742b685250bc61d2e19f8a608bc7178c30f8b508bc70ab415181930cbe24bc4bf873086b713e40488087099a130c1be835b06a2178659582ad0546064c5a1835903560f521adc4cd09860df427c82db0122021c3a58b2b066a0ab415181ab0bc20d6c549805d009600cc01a818f02e626ac0ab808b1eb91786330865f055a0a8c2f085390a6a24d450d818f09de05cc47945e18a3a198c330865d142a176c5d58e5f0e5a1be437685cf07ea1dba0d5c33d066e147433186610cbe194c15682a30af20d640798a15142e178c2f0853b0b1618a449989831cbe1cb40c7814b10121bb44778f0516f206ac13b8491149e1b723a5c6630e962cac7518b428e972cac33186610cbe2d0c2bc8359142a285c4f08589058e283a27cc41716910b6e04384cd069e13242758315082e02445a485910cc6198432f82ad054627644ee89db0f8e162c277892105b625e220bc091010e13ac33186610cbe133426482ad0546147420b84f9069e2c9418a833913b2276c49084ef031e23840a585aa89f3198432f87a1166e23d42d4874b1635105e27586610cbe133426484c309f20c543d085a9058e23d420b874b0f9e14dc29c89fa8f9f198c330865f0cba173c3a58a2f0a7627e227cc0910a3a021c3e78f030f420fac3f781650ffe13e4399872c8fff14dc59b8b2b0cbe13242618ac708320ffc4f247ef913e00623e7c4cd069e2c9419c87c78cc6197c4ec853713b91a161fe8aac85b73f6c470409196ea002456740878cc6197426684c30632024404385250ada3cfc1bf40878632021c26684c306fa2d0c28c82eb09d6198c33086851f422dd42bc8f03142a0f1c74d82db0e0e0ec451689ab07722e12342c6850f4f0d6459546858cc619842bc8a14812302445a845698a3a397a18cc2eb01220c642b446378a3a0c722b4c5691722147451e4569866a0b4c33743198632149476583551662147472f8af90df226b4592431986322cc42b482eb05ca0d542698af912ca2daa18cc08705d615e44f783190ad3147428c8b8a871f15e44f783199cbe1cb440487331e0a275c27b42ef856a3b6a09ac1ff1399033619a88690cdd021e04382eb09da0bbc15a82e706320b94066842b0122198c32e84cd098604d40b180150ad201741c0838f0add15a615182ad031e03cc24686630cbe194c26683510e62251c48187ef125611f413b8133071a1c947ec87910b6a190209ac08705d60bbc15a82e5099a130c00a8047070215a426d408785d60bbc15a82e70632021c0b0800b05460ab40c782ef056a033422284ed085602442668685017e18dc068803106a204d4398cb07030e298209ac0f3091a198c32f8653128e1f1c41a892b08fa04d41c9825500423bda31bc65f0cba18da342c2a30cbe197414d82390c6f185c5a8408785d60bbc15a82e706320244330865f055a0aa4151829b03fa063426d8517010e16ac77f806b00d218dc58c8bb316be18960ed8e9289b308e430b43d387a62d321c7c52516a10c66353817302ae0584043c003010e0632177c2eb0cc2197426484c305de17442e7831908323a24748818d0d4d0c6632e82ef0cc2173c26484c30832198432e82ef071e174432f80cd088a185c15183af06323e5c77043af96fa002456e431985de197433085cf07722cac26684c3071e197432f80cd088a184c292837d09e613b417582ed1662198c32f82ad05460ebc26c8319142e23bc2c5853b13063f6c49944d98cc627cc1698684875f1334312438f85de13ac04882eb0cc219745c88907075e0acc78183c705a60cd41c784db0b9e0ee4730438f9702) (ReplayFast.packedGroup 6 0x11bc2d38b69174e0ce42ff89fc8b4f046c2618e6908de197433085cf01e613341a785190cc6169c2ff84f396e219bc27945a78cc6284c1718762871f14e408d8b430a32137c27185a717122e3430f8b910f4a2e3c2ed82fd071d1e9632e865f09aa18541138613088a046c33085cf0ba239a41fa81fd170a3aa45aa45a78b4e03cc27181670a722d0c3d287470f4f18ec5d947478a3218d42ff8bb11cd21d1c5cc47a59686059c30f8b510c77197432f84d50c26111447845a789c6137c0b3811b1686146426a865f0cba15e429a8b891742187c5d38613088a1d2a0b3c16706aa2b0429c40d98236135432f865d09860ef4425847101b21852213c65f0cc2198c5218ba10b1a3d5c4ca4167884e133408d834f1686059c1ae82530992130c15682a905460a6c19c833f1512299402e88d70069109e5a183550a72146417282eb0dc20b045924345860e14520c2cef90e3d059e5a183550a72094c08d86630cbe294c58487a50022152424a88f905ca0bac17e8b6502ce0c1c5c441678cc6197c266811b069e28141a083450cc2290c108851909d6059c2748185078e169c16189950dca050439b853e830b161c32f86610cc6290c0088653144616b421381d30e4a12f43b485e90c763afc0c286de8f4b0d5429c8ac11686046c266834f0f4e15243d247a78236094c5848b651686146433186610f4e2e34274851505d63cac29d86a10e5619ac73581490b1e0b0a3d3cb4302362d94266834f06aa1464331866109ba2e243d3853b09e723a450184f31e551e9e08d8b6504a62c2429c8b430a32198432f872b1d7e39ac0e985ad078e26fc161453982362d0c29c86f58f4e2cc229cc25305460ab40c7811b099a130c1be8b430cc6197c37a8935142e15e429c887313e91bd612982a3055a063c08d84cd09860df45a1887d0a760f541a782c909be1bd459e487d84a60a8c156818f02361334261837d1686198c49985790a6a0f54439c34f09be2cf22dfcfa90b7d1ff636281cc84a7094c3bec11b1661094e266811b1dca138427284e71686135433186610cbe19741298ba116d20ce406787350e122e8c31a8ba70c261dbc5028a030de616dc7e089f88edf197432f84d50c26111428c85490e9739c418d4735899a046c77280cf09c2146433184c306fa3ccc18e89f30dfa151a384c65d0cc2173c1fa84cd02363b9406784e709c22da42728663099239a41f68b9512ae1df44fb425384a6178e19c84e71649094e2bc80f3099a046c77284e109ca139c28c86630cc2197432984c90bc6280c474821109e6276418a870914ae1cd44fb84270902094c5d885e90b9e1da472989f3092a0d5c3924253842218d431d8f9904a606bc7c3473596da0f1c7e847098cc6198450184c90bb61bcc2c483ed0e5639a473582bf16dd1bce3318661140616244fb45e38cc6198432f8a0511d613bc50444f18f8e248208dc4d50cc6197408d8fc90ada0dcc47d8b2a8237046c5a1415189e2051208dc151166e135428c86f3023615e472f87370a7a0cd42f18331088a1d1a2f1c5e30bfa15143b746f38bc6046c2fe85450ede15e407985ff0a321d1a08dc5e3167a137443985e3002218d459e84dd0992054426f83ed02361464331865f0de62ec45b783cd14461cac29c874a8de714642f1865d0cc2173c1fa8709167a13745ae85190bc6197433085cf07ea1c2426f8fc316a5155600886630cbe259c4b1411b8bc615543a087350bc605442aa80f30af2004430f86f30cba198408d85cf07ea146426e870916b91bce5ca84dd173115560a885e30de61ff428c84d510fa2e542bc85410a7e0cd430f8b9909ca2c2c19783551cbe1cac4048e950aaa275c0a2487d82a2178c37987fd0bfa146426a84c909860ab415482a30536137c26e84e107da2d9c5cc8b0b0c3e150c3958335068e3a541988a6b1e4205242398ab110bb074c41ac0f900d202723fec7371cf51bce08d86f30bc614643a385ff1de91d1e32e866111fa173a379c65d0cc2046c2e783f50a32135419a8331088a1c3a08dc5e302a213543798335066217f437987411f4e18d428c865f0992130c15682a308e6046c5d8861f0e8e137c2708b6f07da0f340c789388e8f14645d185791df5046e26b86610cbe132427184e5162e3afc0e9811b0b591d06079853500211bce28c86630cc21bcc31a80110c3e1cd426f84dd09c22db4588872b1d2a39ac0a287fd05811cd607985790a32198432f873509c613945b48b0d0e563a547358149058a074c1e385ac8e6b03cc008857911cd1bce28c872b1f321cec5d1854309ba187c5d845e38cba197c26a85e30c262d422f1c15109aa197c32e84c305460a6c2f18ead08e5178e37984450a3205442f18b9d176e3a6c38383b508022b8a379c4450a320544330865d0b9e0fd4379870f17391bce26a88ec8bc7135446a445b8c6a1d1a1d7c4010e1d0546791873502a2217426a88d905460a6c11f845b0bc61d0457585790de60ebc26e87488de70a8c26b865f0c3e1cbc061885b1d3a03fa2f1c4d511b21cd42a28e690edd116e26a88d90da9054642e81050e6a178c26a88d905460a6c44f823f08b60c8c36a80f30cc6198432f84cd09920ab415189d1139e26d429d8919031e053427384e509c205444ba858b17662e8431a86f3176239a418a445b89aa236414d82a3020a)) (q (ReplayFast.packedGroup 6 0x10bc10984cd019e0d4400e801116621474046865d0f76095424380f51fb21a8c2da8e691df217a41a285891559023e26680cf06a2007407980110a6e0bc404682b50cba132441c893d04aa121c07a87a90f0618ac2c385890b1624ec48780030772023c1f8402b899a033c1a782bb06a2007407980110a6e023403c86610cbe1974017802b111a1fc43e480a501e224f449182e3058e16a449b804b127600fc2c48a96811713340678351003a03cc0088537011a0ad432e8653054602fc16d80ff12da00ac44687f10f92000c09781070212084c0db83fb011616cc487824f05250b6e26680cf069e03cc178808d00f20d6c3d082db071e176c2bc8bb305de2ea21c7c08d099a033c1a7805316790b6e0468e6907561334067834f00a603cc1788079176e2e8c2bc82ef05b50d6e05f8011098611c41c7835b0b120d1459884cd019e0d3c28e808d0cba28ec22a82c714410e3e598851d011a132426185b508363c741aa8345080228d21adc0bf098611c400882f1166219741ad845506890d6e43d8801042610bc1ed4345811a1334067834f00a603cc1788079173a2e541778579172d033e3a080ce8237198c32f811b1252250429a893e8237060c331865f1cb6046a178c6610cc601e4178850d060e02321a1c6e506aa3e32178c34305e22cf403c80871662148c330865f16921e842d48b25078e0ce47e84343811a0bc47348b3d00f2021c59885230c3e2d342ed872d1d361ccc39c84fb1ef205940e981570cc2197c15682a3031e2c1c0a0894a864321a44a442f19662148c59b8453011a2cc403c8eaf078e08fc19a833905ae2c9211fce5f0df23a6c383823f06350b367588321047f0d5475a8f1c811b01e4046874900f208b2108c07905dd06ae3a18f04829f272c060887880f313547e780788237198c32f840281b30ab415482a305360cfc19c8a6480f301e40b980d880f3053c06c8211055a0a8c007818f00f200d43984079829e046c15182ad031e084403c894f059a2d0a03cc4c9099a053c06c850300f20c54271811b09860df415182ad031e084417586610cba08fc341815b0ba208fc26684c306fa0a8c156818f0cc619841ad81ab17122e345c785790bb625120d5c33f14de29cc0d58a68847f1334261837d17162e7c2f08ba880f30a8c0a780d90552140c26b86610cbe132417e84e900f23c8c00180690ba901e608d8b31029e197432f84d500f2184c22282fd1686146473a40798546053c06c86610cba0a6c11f80790b9e1744171815b0daa19ec5a140798986046c23a82a301b2053c28182ad05fa13a40c7800f04220bac0b284cd09920bc44a78039070203fc78e807908350bc6261847505360a8c11f82ad031e0aa439883430af60bc41a28b710b76268458c43458c6a25242f342f18cca2e420a7c11b029e2cc2166c4cd09860ab414d838103521a0a0a7cb43029e138415182ad031e133408d84df069e13741a2833906b60b945a4833909c20a8c156818f099a046c26f834f0a3a0b34266811b09860e0426f834f019e138415182ad031e1cc4178854b0a6e2414023803486b71334261837d0dea0f521a2c14f09be2c92178c4cd0236137c1a784e109ba135c331865f05520a8c1a28a0511ca1bca166c0cf0cc624ac2a489a2829f053c27284e305e22c3c1668b6a85e30d6c2bc82f086b7053c27284e3161a0b345b442f1829e1394266811b09c60d3c46b859105e10b360a786610cbe0b342d681d30a3a03640b286ad028d0b365a1814f09c6139446b83c70672133408d834f059a0bc6156811b0cc61334261829b12561cc44a7838103520f542a6895c859b133408d814f09c60d3c19c80cf0a3a152457989b0829f036408d84cd059a139c772814f05e22e7c5d08b6906721cd406783450e12169a178c0d9059a053c266811b1dca053427382f106b62dac19c8345071e13b4278438f8cc2197c504853712590d6e17880d9059a053c266811b1dca15e42f183458cc6198432f8a051406162c4be42f1899a046c1668ee509ce1474331865f17522db42bc833901e63e6450287c711be0b943a383550f4d0b365838b4301b2059428e872b1d2a0b345a48fd70e620bc41a2835b15690d1608d84cd0992130c15482e50702017405e801485e3147426986fd09d2135c7988b49167a2bac1ad8f3b14760f8c59b42cd8a3a1cac74a8a4501b1094e22a83b281b3198c3308b4301b215e412985151679094e06c8b430af214e41838b3c8423046c266816785920d3a06cc34502ce14e416c82530236198c330865f0cba13345218a1711f2084406c85b50b9e0b8c28a89eb0d3e10ac5c485eb0ece108c1788a05069e138c16642f1871a0ce417840d9899a046c32f8663068a059c50b86611486004429c82531686036427184dd069e28144a485b7145e1df472983390d3e2da206cc6630cbe0b3450280d90cbe19843318a430022046c27489490a2a16dc1718a2e81b30bf426f801109aa197c32e869f05ce3e8c4d580d90c250b3608d86630cbe13341a782c9059a137c34f842714450d1629c82530cc619841c784f3068a13a22d3c76f1f4513ce5a187cf09e61df40b3863b168513ce07984dd0efa133408d838f069e059c29c8b430a32198c33085a71f4613cc08d85190c6a17fc4a4874a8b4f03cc26e84cd02360d3c33184c31cd2) (ReplayFast.packedGroup 6 0x40208bc0111e01044e0088f0e81e7004478940f18022134206cc0110561034612082950485033e0fc829d03ed00ae1fe82e0802300ac008852911d903360a788c88197030c42d407992b2256c2ff89548023004403c408d8a363a12045c6670c1101e6045802b056e01e426d401196a20234008861f0bfe03cc3a080cf0af214dc03c86630cc2197c5a48b3d0b5216ac28683c703a60bac1638b251e6a3a2c583401196a2023434c86630cbe0a8c14d80110196152c11d89d081971514008899f16a2023434c851b00f2198c330865f0cba0a8c14d85d103fa08ec4ac89d102b615e42878e8316b502362a28b510cc21974151829b0476023430f8011133e173c2e8872f0daa0fd45a8851b0056134c3778eb101961c642348e5681970fd400880790cc619842bc854b0a922cf4287850d05d60b84595815b05c61552046c6610cba02342e7854516a200ac15b80790cba0ab4151899f169a03cc00880cf0cda14dc74584db031e0c9c4a1408d96a201e40468b4d0cda08b459e40938d92073a046cb490cc201e432e85d1011a39a4590408d80f2133426484c308323a243d08e91031a08b418a86a6811700ac2938b42810f19d4161404587a23aba015cac705e2023415a8b3100f2198432f86530992130c154802b01a21d0419b833d008a03340438a330126234c097808b02263c8c798841b017a16d406c8115085202c45138aa9156228041f84093819a130c14d81270126022a043c0cd008a2cc40688339066a00ac04682b500f2198c33082ad054614d429d8a2d128a064c0c782ef09b63d844348b6916d6021c07889e900ba398417180330226032c0254115893209e478c40cd819a034206cc6630cc2197c4018535100d01160688741008a16f42da802b0cc2197c154829b01b214d410389a881b303443a080450b7a16d401586630cc20aa414d8207134901161fa80d1066a023403c804507f20364734832081b303645cd404585e20fd408a808d1e3a03443a0849116620cf419f83370056198432f8653099a130c39287210f2219c431e86410a8a0a3413c8277070200ec02b80450a6a25a402387d6808b198c33088cd008a1f4a08aca5901b3198432e85ce81a30344598851d01b20c7437c85691661044e32f865d09860a8c14d8115077a0e3a078c5450056133426182ad05360e040d487aa81b313341a78ac901190346046807910d22c9401586630cc2280c07880cf011a2cc403c80d901a214344ed8319022e2e7a06cc51d0a922be2068c0cf0cc6198450182eb1662147416086e50dd21be42a3831d06aa3b345a1405383ba3a4a015c113011a01e4330865f099a130c154829b01a20364078808b005639a41ad8207022e0e3c1dd83bd0b523c740298380805700ac068808d056a084479882da87a71cb43998e76868b066449842db89920aa405e8b310a3a130c14d8b37154a0b6c20d8207169a16dc2dc88470fee01d455642db85360a8c15482ad163e2cdc03c86610cba2c842e885cf169207f41fa89de842303c432f865d09860a8c14d811480a7058c0238033069e014c1e98b3c8237218c45b80c11365036607882db00f2023406884cd06a2022c08980d9023601a415682a303260bc4330865f09920aa4108873102b207d42d4886907dd084626482a9017a197c26182a3106224bc44487ed042610bc0528927083616d41ed85870b12162c1f881f51219046e15682a3032613341a88b31098611c4108811a81b30d6c1c782ad0546064c2668351166201e4330865f05520a6c03583bb047216a416b81f501b205641a28ae50e622a7457681d912150e3e32f865d05460a6c26c435b80da11ac06e43458cc6197c1a286810cc6197c4338537117203044324345922620c4060888885b713341a8808d166201e443480d884232cdc22a8aea83cb203444580c5110d045e108808c81a303c404682b50cbe19740f2861701a2045a0f2c08d056a130c151800301a603fc0358470822f0a8c07f865f0cba130c14d808b00d6045623884d8819b0bc404680790199044e261829b024e023415a80f10126000a07ac05d002903c61788b5081ab100455640938cbe197406b80d50c2d023e4bd8535130d022e77f808c805f0174019402b89860a6c008808b005604ac093802f04aa023a017c4cd019e0d44049803b069e0aec00e80f3002214dc178808d056a2cc432f865d0ca603d401787e500060b6c099842f01ae0354036839501e20fec43d8617022e07845ce8449097903d632e88391eba26aa047c4cd019e0d4404980bf0076007400880f305e20234072848701ea1a943d486710f060fec31585870b12044c01680451ed2023a089c65d09921f4479183f08127040c046408b899a033c1a7808d056a01e417e8f0303ca000a015c4cd019e0d4400e80f3002214dc178865d0ca6022c01580930fd61f943f8812f04aa121c07a802d0d4a1ea476b87b30ce21e0c0db839507f618ac08981150526179438e4093800a024a16dc839005a1eea08bc48709022184163886e812700ac04584cd019e0d4400e80f3002214dc32e8093111a20a40168255090e1f1407a83fb0ce21a92049c42f042604cc26680cf06a2007407980111662147432980a3014a024c047802d05b606dc1ca83fb0cfe19c477c81171f5a17a208bc6290c4e1b6408b872085b7))) (q (q (ReplayFast.packedGroup 6 0x4e403c82010c07031c0628603104d08062fe84c5053219342da864f027a04e42ff82010c420a3c06187b7072a0e2c42b855f109d1886114842f04260a842fe862f0196195c2288447027a04b409c84cf0556033439284eb0ed23c2c2f486210dba107c06187b7036e215a20fc13d026e1efc0db88ac84030a842fe862f019608a426282990c9e19342da841f040117fe09b8139115e030c42c40cb826e04e4065441f827a04e414780c304ea1edc41e83950ac2215a147c13d026e1efc1ca838b115a157c4524229826e04e409d87df01861f9a100c28b051e1144223812d085e1c943b4820080f317f4262829900aa19342da82a10c5e04f409b812d099e0aac09d80791e16188c11488ab0f9a272c3fd89c9138e195c12a8213085e06dc20f81e10d361b7c0868109045f0fec07380b2845304f409b812d045208bc0c280c1118e23243e185ff1189188e09e812d027204ec42a887910ee1ee43f18875045208bc2ffc657042610bc0db86df083f1dac100c61f0bd101e62fe84c50532015432685b50c9e0a843178137027213ac03c8231045208bc20f820110ee03044634201830a16d409e812d02721964109842f0bd61d7c3b3876b0d9a244436f85ff019a188c06084970926042c3dc886b10e208040d6856b0b9a20ea311c545027a04dc3e185e3035a23142b088908bff151409e81370b8203043e185e3071623142af88be8b83151409e81390f72178c1c588750abe21aa20fc2a10bfa18bc09b81390522188c43c42918182121c4644185826e04e409d87e901821f8a066c659042610bc0c285ea80f3151409e8137025a04e409d88ab0f9a272c42a87fb1392195c2438213085e17ac3b387691222178c4e3855f137a125c1c5872480ab0a842fe862f027a04dc0968139099e0aac09d86930caa03342ff88ab0f9a272c42a87fb0932121c36c841f036206dc0d981ad0b82271c46d80791eee3c2c28385090ac627244d789bd085e0e4c01f8721052219c40738054883f04e442a82a10bfa18bc4e5848704aa04dc455849904f204ec3fd813d0f9a195409684cf0556107c36f87930ed619142da8749138e3c2c275874b139214144d78393085a1b723a5c2a10bfa18bc4e5813b0ff610bc30f85ec8e9304b436f874f02761fec09e87cd09960a9c1ca85e30dba13ac21785f91391107e09b88ab093209e409d87fb027a1f3432a84cb054e04b410782090426082c46d899b139225cc3a389c7072a1d242fc821f0b6a172c4e18645138a107c4e0474989d6142c0f789af0e9a10b43924747899e0aac2838f0a8db30a842fe862f026e04e434980cd0bfe21544e582551156126413c813d0f9a195426782ab0a8a16044e3854b036e0e5436c80788e871c8433880588db304ec3fd813d0f9a04dc455812d05560a640d4803b0c0a266c0ad88db041e1aae02c86710db1181605182090d560472066c1370272181430080cc8bff04dc09c85ff0197032c458474185420aac0c74735811202f2158c06b02fe058400c851304320ac2398c5b901e10dfe15582a1027204f41bf472f85ca3c7417583f50b6d020e09981310586164404147198c9a3b443284709894e049a10fc21f0b3e17ea37ac3e701e11bce17383991e391b9679081df09a614c629885968dab10dc21e83be8da30cc41cb83328d5b020406281ce8d4f074c1e3809c8d4b1b9c38386828d4701b423483c48d3f0d3419646998a523d1a1adc397078a0d6c1e14683879e0eca340c4131e3919ee28c872a8ceb149c19942d585660b52336c4cf069e19b2337c187028919b609e813900651996323856c8cc704f409d80148cc314647cc445b8a3e116a32fc13d026e19761b7804a8ca73a640e7463d8d2a3d7a31dc2550c55179e26e85ef0a2508760bd855d0035085610e821502c1065622b83b48323064414f81948bcb14847c845e3836e0e540f745e1842610bc05a8f5100b1175601e8275023916f615982b7069d16ee10985e88b7310e421882e68317103c78e41898312062c06c41bd837a00d22dbc3b11d720b0a2c2c1a300920a0c0b1457386de0cba2a6c2b50a9915c678e85710ae6149416d43db8b0a3dbc78543a5837e0f6c1d282e48b4f0ffc1d845918d1a1baa2bfc39b0afd160e0b984e11eda15ee0ab897f02c20a0410a80108ad3139c0ab455d843205822aac575037e3c2a2a6c10109460b542a3c43101e114e61728f1d03ef126c0fb44fb9f6618aa279c68d01010e961d2858289e305cc26844d9834e058a268c15504ba055a266c397070113262e885d7086a17ea261c4a90c9d12ee2548f9a8893119c1e2442b865e0b940fbc43303ed109e17c80f082570a0c253812a884712ac2568574883704f409d81730025100e75c83b287b70e6c2b181bf0b050f561d2857e871f129c092435b88620cfe25180f0867b191c2e743378ade15d452a815e8643119c198431d86720c7218cc05d129e00cc131c26301fd0bc62e58f3c85df12cc25c84bb0c0209bc7c342e184461b42106c20d0b1617a216dc4a5050a173432642b1888602f2156c55d0b010aa67858581054718bc292829b8ce618c2121c4430bf5090613084db0a4a18ba11ec0bb061a00520bec17d04060582008c01114d908b60088f1e83d700440f5421180223d220fcc0111e29079e00881e683ef004411e41018022) (ReplayFast.packedGroup 6 0x12bc25c84b308521094216842f1182230c45a88c7023606c434981b505161b7c0d981b7110a101c462428b899604dc107820b110a225c2cf82e0836b132c15381370f261e1432085b50bee161c2cd84928363132c26282a70532171c0cdc5f90e3217da08dc1370f3a04e4134826f113a120434940e7826e01e4060813d0f861e74124818500aa0a9c09681390542046c44281b3041e06d4349828b118a196c1ca819b04d2227424088c709de039c7a9805b00e201cc33f88971df21adc2f681190b0e04fc0fd40e7841e06cc09b813905420aac00e801f01ce079405b81970d2e04fc1c281188337083c0d98293036216cc0cd428b827a04dc3e1812d099e0aac2c0855f088e22fc0278891071612dc1358a4b0d5506d60c2820f027a04dc06087c30366092409684cf0556195413781b10dbe0a4c07387930b66016c25883950c8623142a28580823704dc03c80c1027a1f0c3ce818500aa04b409c82a102360ab414582090426082c44e88c7112e1d1c462839509021a4c0da85b50b96230c24886410f221c9414884958b3a18c20dac137027203043ce84810d2604f43e183950492132c153812d036a17e479e82911192185c2758587176a18ac3c0878312221c9431c85e28903132c26282a7053217242fc87191e790ab603c80c1026e0ab413582691122056c44e4447899e0aac2b08580855b01e4060811b027a04dc3e18055025a04e415084cf0556111c0d681b7112223141568581080e15142b18561116a22fc349861b07261254317864305222702223c0790182046c09e81370f8609240c28055099604b436f8f5f05261e1434a85b304da22d42408897088e231c17085870b3a0a44249c62b1191111e03c80c1026e120444b8185027a1f0c096811b04923d7c34a82930b6609b445a8407118a1b7c3c282a1088e18c42d284511181120609680790182046c1248f5f0d2a3c6c0c2445180ea02da223c0790492030402a813702720a841558291119218ac2c58537112e3f6c0f24407899e0aac2848f0a84db0e4c123c0b70337039c02d411b826e196c32c88c50e8e231a03cc185027a04dc0968139054204ec41087b904da01e443c8631023616742cd8843013e21b4122820b00ee10a452681b1105a1d1c43a81b7033506c60d9819b8c7a02da08dc2a1027201e443c862f0c6204dc410826d0f32061426782ab10ee084c217811b1e1621d40d8860d0336091442185a309b5066e09c813d0f720e540db842f042619642c381371042131409682990dbe1b4c149876b0d7e16cc2f685bb09de16d44168651048e066c01e803f107e12ec435419b8a8a04dc09c8821025a18140cd884902b620fa123c139027a1ee409b8821021e01620d8c1390556133c03c8879030a21dc109842f02363c2c43a82a10c5e186c292819d968215e459d411b827221dc32c82a10c5e18c42c38137104209b409e87b90f3204b426782ab09d63b4426e85ed0b021dac43a81b70dbe091c122883310863f6c2874079826e04e4410826d027a1ee40c284cf0c3a092c03c8877042610bc2038617023613ac0ce81b1035a06dc419883f10ea15847bb419d8c3a185c21782130cae04e409e87b9026e2084262812d05321b7c369876b0e9e1afc2f585b50ca215142e08ed510ea157c2b0886b107e00fc0ce411b8c3a084c21784070c2e195c09c813d0f72131409684cf05560a647858875036e0e5436f82930ed616cc7a1811b0bd63b542da85450ca1046e30e861702720aac2678f0b10ea13b442f87850ed604f43dc8395085e084c32b81371042015409685350a5a046c223862b097a16242c5810f02161a841fd80b30d1a3a7a223c42f0996131409c84cf0532189c24085bb10da16d41638651069e0c541b68674880f195c09c813d0f7204dc4108055098a04b426782ab0532101c32686930932111c2758f0b10ea06dc2bc8ef0888f04dc09c88210932195c09e87b9025a111c43a81b7072a1b7c36e876b0c4e17b2223c1370272208424c8657027a1ee409684cf055616042a286430f1a1e443c98ef90dbe17b40d68627107e1c942b1838b10d5101e32b8139027a1ee402a8137025a133c2da840709d617ac3af876b0f0e1b7c0d881ad036e20cc41f88751eee15842a2863f0d25101e2da80550cae04e409e87b9025a133c1558f0b174a21d40db84ef0a6e1b7c41688330ed617a4106858712e2210a03cc24b0cae187409b8139104209b409e87b9030a015426582a7025a133c15580790c2e1a4c1478f0b0bf217ec5d288750b6a161c2bc81b70c7e1e2c3c98f390dbe18ac10584811086167c436428f827a04ec331850b002508063a38505003501e630e84c5053201e4328864d0a4a186203cc137027220840c285c91092028c5624055898a04e414c85fd00aa193403c85c90b8e08041478185080e0304438884901562b12203c137113a230c0548ac4851f04dc09d82a10bfa18bc09e812d0272133c15588ab0f9a272c42a87fb138a266c32b848704aa02ac2128493041209c430f8adb0bde3c2c4e381b7072a1b72100c5fd098a0a6432685b50c9e0a843178137025a04ec223845708a2080411480cb0cae180c061828f0ffe22a4212871f0e22101a301c1370272205442288530146082421284070e261a6c05a4201826e04e4301407980aa0a842fe862f026e)) (q (ReplayFast.packedGroup 6 0x296c456869301ce22c2061c137007a04e440a879b00f208a426582a70852109421688a7115222840d88693009e107c06080c30bf217ec10f85cb0b36224c44d80cb049e01cc10582730e4d030e027841f026e02cc09e87bf09d6142c441820f00b619fc35b816a818304dc09e87bf02722054267801d00421c34451404f899e0aac02740b3826e04f43df84cf05560e541c988ad1142013e2828f0a807f01e409b8139007a205423f813d0f7e08a409684cf05561c9438e84bd0f061aec76b81e10d3600fc4568f0b0e8e141444188a10366083c136403f80f204dc09c803d102a11fc09e87bf0452015426582a70542133c2bb81b7007e161c31885fb019613ac29a85371146079402788a700ea224c10586cb04da007438688a080eb04dc09e87bf00ea028e00e805a80eb0a8426782ab032e0d4c270814b058e1442027c1370272205415082ab00ea163c38d8893003a065c09f814b1106083c0b6403f826e04e440a82a10c7622c4318859b0b3a229c449820b08a100f603c8229027a04dc0968139054204ec061848f0f6e00f43498655007e215c1ca80a30c5e18c430d85870a52013c2ff859b0b3a2144420809f08f210a403b871d155e3bcc22a83d8809f04e403c80c3007e215c2478137007a1a4c32a82a1014618c42c3862f0c3614a41148213085e1354059804f033902ce2ec813d02721edc42b8395025a133c275850d0bda1da4392847b08f2213473288508147013c09e813900f2030c3db803f10ae0e540db8137007a1a4c32a80b3091e08a402a812d0196185c23e8bad0af22e9414785ff042610bc36e87250c521da42f6404f827a04e403c80c30f6e00fc42b8395036e04dc01e86930caa02cc247822900aa132c153812d05421514321878f0f2224440f784eb012218bc065847d0e4a10bc2ff804f0bf50246292861a809f161c3c58f390f2204b409c847d0c561c9412784291082167c428403f826e04e401e86930caa02cc09e807901861e5c247822900aa133c155813b0b023c2c2a284eb01d2190c065878d0f221e4c23e8ef9007e08042ff403f827a04e43db812d042610bc2f687250c520e2c36f884f035a158c41e403d816604f409c807901861edc3cb848f00aa132c1538137025a133c155803f10ae160478584470abe1564074883d109e013c07780cb035a00f41c58a9b0cae191c7688a990bee2a542ff85dd0bbe024201fc13900f2030c3cb822900aa132c26282a7053200fc06080f70bfe120442280a315c2191c0cd40f7827a04e406187b7107a0e5432d848f045204b421780f70db63b1c05085d481ef04e4150847d10b6042431740c180f2030c09c80b3098a0a64060403f816601e406184c502720a6401f80c18ca2193c2da80c10bfe03dc23e885b0213183407740f780f208a42178213027a04e406187b7072a06dc32d80b3091e04b415082ab019a1b7439284ef0ed220ac2f485870c62032c417824f1fb62102060c4c50532194409e813901861edc1ca81b70cb61e5c2478229054e04b415082ab090206c44228853014608242128ad70af22b4c2f7863115b63dd4065403f827a04e406187b7072a196c3cb848f045204b42b3856b109e00fc07780c10bfe12040d8884510a6028c21280f6818310bc06040ef82721e5c150847d08f2216c42880ed838618c2060c13d02721edc1ca81b70cb604b43a140b3827a04e403c80c30f6e1e5c1148137051a09e4086810904ea09c4349883d108a111c24088570bfe0e542f04079826e04e403c88ab0166271c060827904ea1a4c2238954818304e403c8855026e22ac3d184cf055602cc4e385811e1603a40a78255090e151409d87fb018227242178213030a04f43e68055025a03b434984990c861e443c987250dbe0e2c0d689bd0ac62552076c4cf0556160409e87cd026e22ac09684470abe25544de81ad092e0e2c36e40eb8ec217b2074c2a1054502ce09d80790ff603044e4842f0426061409c8855027a1f3409b88ab025a06dc1ca80eb016603a40768f5281d704ec3fd813d0f9a04dc455810d02121782059c10b072a06dc36e829301d603bc2d98f4307f6041c059410b836e0444087810b052616cc7a1822e8183061403c87a302761fec09c8855027a1f3409b88ab00aa132c153812d054206d4060820f0412082c46d899b12e61d1c24089c70d260e5424c82490c6217dc170814f0b6a26bc243842d0229092609d87fb0272215409b88ab025a161c2cf859d1386053c241842909f5061603c87a3026e22ac02a81390542133c155865b0caa195c52d89c70d26053c073c60d05363c2a060c079049206d4060813b0ff604e442a813d0f9a04dc455805509960a9c09682a105560a4c7838f5f0b663d0c08d8f390d6e26bc0c288db0722270c07386310bf6053c275850502da271c09f83950a6e016c48b801d032d061603c8249036a030409e87cd00aa1d1c0c28395138d09263d18137115604e413c82710d2612044cd41b5827201e442a813711560a84126825512e612540a7418582761fec09c8855027a1f3409b88ab099604b41498f071e863ce408d89af05c2039c4e18483085201d436e810b0165046e7a185b3085a09b2073c5870b36053c243862a818304f43e681b3036e236c3a389c680f3015409e8137025a04e40c28079018209243ce87c301ce) (ReplayFast.packedGroup 6 0x151401f813900f200f4063813d026e03143da801b10460e5432d8795025a0a84027801d0bc61d34392847d08f2209c40e862f0c6218340e1401d80f200f406380c5009e010401f8139027a04dc3da801b10460e5432d805509960a9c09682a109d600742da86470c5e209c23e824b0a6e1c7438f81e51e723be431585870bf62094277820d101625c4408401d89d6013c09c813d026e1ed41ca81b70cb61e5409d87db0996131415382a1053219342fc8525104a084c2768817003a015c23e8479104e03b440e4057809e04e409e81370f6a0e540db865b025a1c84338800500b1007609c813d026e1ed409d87db025a133c05a86970d2a19c438f805b08f611e400e88190e1a2072020c03f027201e401e80c7027a04dc06287b50036208c1ca81b70cb61e5409d87db00aa0a8426780410c62209c23e824b00ae1a4c30b826f175a14d42a485791032206c5d28073085210b4217881d102e209416384ff069e0c9426d4073826e04ec09c87db099604b436d86dd0f0e08241098641102620942da8f3c80af04e403c803d018e04dc06282a10c62209c23e803f027a1ed400d8823072a06dc32d84c5025a133c14c864f009e186439085290ce214d440c80a306a1013e09c81370f2a04ec3ed8425085e207c0d88824808300fc09c8079007a031c09e8137018a1ed400d8823072a06dc32d879502761f6c02a812d0b0e0104413847d049618ac3c1872508521094217881d103e20942cf81b110221a4c10582ee8083161c01f813900f200f4063813d026e03143da801b10460e5432d813b0fb604b4020859d0b4a209440e8213085e11e438f8ef90bda13ac0ce4041854218bc01f813900f200f4063813d026e03143da801b104606dc32d813b0fb6015409684cf05560a64408824504160104349861b04de14a414986df0b661e4c321854b101e06a401d83fb003a0d440c9881900460792020c139026e2044150862f027a1ed41ca879502761f6c262812d0532194430685b509b6070c2cc881d013e209423c8077019a15e455b403f80f200f40638139026e03143ca813b0fb61314150829909121234227844d0916207c349881b007e194432785cd0186204c29484db0c3218c42d085a3103a204404f807703962a9a01fc13900f200f406280c7026e1e54150803f0496091441388110c62168c120403f807a01e406380c5026e04e424686930916206c2b5880f04d6151409d87db0f2a122440f81b1104a084c09e87b50036208c1ca81b7025a3b54276881705c603ac16d8162803701e401e80c5018e04dc09c84cf0556160400d848d09161a4c2af881a803701e401e80c7018a010401f813702721e5426782ab0b023c2c0748827049611f432b84eb027a04ec02a812d0e4a12f438f87830d761a6c378862b009e205c17a82bb00ae20943a3801a80af161c09b813b02721f6c26582130b1202dc094881c809f161c020813702721e5426782ab0b023c2c074882709d604f43da813b0fb60a9c150804f080e209440582130b1606cc08c8811016e04fc03881fa808304dc09d81390fb610b42178817009e209201fc03d026e01e406380c502721e5426782ab0b023c2c07488270496195c2a2813d0f6a04ec3ed8055025a12c41c583931036205c0598563009e1a4c407882504de06b41098ef0807b01e402a813d026e04b409c82a1099e0aac114803d0f3620543df80e7007e17fc109804109620e541c588ad114a1604059856305521514349888f019609dc0d682551de1010603c8229007e17fc217821301ce04dc09c803d102a11fc09e87bf00aa04b426782ab00821a4c2468725097a1e4402b85810a8a190c146807480af01e4114803f0bfe10bc0968137027200f440a847f01ce0104349848d0211010603c8229007e17fc217821301ce04dc09c803d102a11fc09e87bf025a133c1558073097a01042c080ee8083039c03c8229007e17fc2178137027200f440a847f025a01cc25e869b03c21c943b48213027a1efc3cd84cf055603dc452810b1e16111c27580e9111e17b406581ad008216241368057114e0304450410b826e00f40738079045200fc2ff842f0272205423f812d00e6042625e8213027a03bc3df40f781ce01e4114803f0bfe10bc09b8139007a205423f812d00e612f4109813d0f7e02cc077c41f00eb1a6c0f0824680e701e401f85ff026e04e401e881508fe1e6c114805505420aac244844f089a122c45488a5016622b403a80730aca03bc075862f174a032c29b84ef03ca136c441814d031d03ae32380ea81df04dc171836d114213b45c340eb8996131420e4073885e04dc09c88150f36131415082990ca2193c2da80c30a52186426d86310b46161c2d088930b76229c0398f3681871314267837d08262e0a03ac03d026e01e424588a50166107c24488a9045200fc2ff842f042604f43df8139102a1e6c26282a1099e0a6427580750ca2193c2da85eb0ed2046c45082e31f1614a433986310c3101d6275803d083e04dc4568079045200fc2ff842f042604e440a847f027a1efc3cd80550a8a03a42f180cb0e9a09542d980eb0b12162c29a8537114e224c451807503c902ce26782ab0abe160201fc0e7026e00f43cd8079027202cc061803f0912123445481b10d25039e09b803d0f36015409c82a1099e0aac32d86550cae))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc25f816b078210f413b83c5089211a4316812503dd05ae2638403057605ac20184d5070e0eec21c843b06660cc419a867d02ca3d021c3c403077e119c3168387131509ce20182bb04e609da203c06d024602962018c2b023a0aec20383f30fe6029444a440788060aec1f9898483df101c20181ef070e3a4c44c87f50a3602945fc44078806263c1c3c403080e07be61f81ef04890bc61f983c084e70fcc26a83bf08be09ca03ac075086e10cc15d8f4509d101d615d807505e20e1c2018c2b083a130425284a307e626344c085490a9e261c45d8950870f30645e78c0b182e3aac28c81dd0e72134c2cb86e90c3e26c460e829918210bc603a82bb09d202dc178841d09aa1294251856d09fa0582178c1fd08060aec26a841d0982126c251833302d70e1c1a7816a816f0aec2748c19179e302c0ee80b7031b07f409540b789aa073474986c70a3614743748c1d1822119c05b4075857613a427582f100ea04ae0bf8160823b2fd428c824480eb100c2da812b031a032c2e682bb07e622543f98989131a01d424c811c84e7119c139862d01e2262c54a861f153509e60b081650a02051c2e88e950c8e06c4395411d84f21d7c76380a10239109e28c84d2837f0b8c0df84268853107c5b1842502c23cf40af8281040e0a942138b768807100c5f081d9187d109e17185150736158c2c04091828e02442018c3e884b102418182e6883f104c1738f1d0de613fc28183030ba6173c0af82050ad612a4261838108ce0fcc1df4407839a279c363853b1e950fb60a3822f8ffa1ac20b5c22f07da02040b589e6851305840b185010ba6174420882890c9d06fe0df851481e7135413380f30c290fee26a86311dc21852117c6890d161b9c36382c5039a08ba1f6cbd307162f6218ec39d07050b1e31985d0855b0f4c61382ad152a13541248c5903960b1c0d642ad863a0aec15683ed09d10d6e33586c906b50fb626b8f3107da107c20343ed87f61c040d6872f1cd60db41f681db0a3230f2156c31d057613a413784d5084a1bac37386e90cd61ce426986e514ee072c156442589aa0b141f6833503be0cbc1b682ad03590e2e4d883390dd60e2c33e441f8dd61b9c364870707660ec41fa82e70a0605840fe8aef186e11545ff4407858a0b0c11782eb05ce0fd4039440383b6077c5e943fb87620fd45b143ed89aa0b14161833505d60cc4197844506da0d847dc86b30eaa051c2ca81650bb2057c45d851487b300245f843d38726308a1cac40305850e4e0048be887230a6c62a438b8d920c9214dc00917e909de14d800904ed0e1e1248c36870b191c2e8437d88aa0c7a1b1c6b30d8e0d6e192814680e7076c1d880730e023a5473581490a760b12192c1651f06073218ec4d718260c7460883251e622fec22a83b31eca1c02192c31d1822304c5e783218a3a1b84524431d98260bc40d6828d89aa29f40e5828c85eb2d8c1838b7702fe0d840af81611176032c28a42ef89a61ba417742f18356303a177c4d504160112170c6470d310b6e60c83cd18250b1e28c8c6a855b14645ef42a989ae3a72151c39d00690a6e1248c50853313540d9846706661b44254838285271024173424f849e0b9a148c3ed087a025a147c28d0359082e222820a851b146460b428b86720c6a13bc24917dd09d61e38a9507ae084a139c36306960cba138c4d718da318c1eb8e9d17c509be1248c24849b134c374824f049909ae1358c0f14fa13540e5426d8a720cca135c2491821095623380e906b60cca127c3f5155908de28e8236849b2b54161424b9d6e0c7a124c51d0672269a120c2450482091e16286eb0dce19ac39c853102910906299852f029209042cb42459d361a844d387390cd6165c29d8148848714cc29781491ef6090639c86b0845f0ce461b42298a36147462d421f88a6148c7574213827604e404f8a76841f146c632420d879a30b2105cec3066108060e8860b03f707f431985d683df146c62141e58462115c75441e183b608c422b8eb283970db40e1c2e51e3a0cbc0fb8332836f2f6c1eb8c60836b135c00141b388ce1a620d8c51b186106b626a8196835700245f3419d865e0ccc19a84451d79066e1e683cf17c1065e75789a7030b111419a833082db0204790816b81ca060c01b414f88ae146c757414d8a3a3d320a5c519035504a62158f1c8237147c2df411984f6081a08ac51907a504462428386821f147457c410d891a1cf2085c2f7084d01e61cb80788213147418e4075885e01d207bc43d0e6903be27183eb1e0503b6292866481d7086405e40e98a520c82073c2830e11037e20d8582819b089412140cb886a0bc2063c4e705a5030e001801500d2030611080bc816f0b1419a833113623042059c2b509b5028e004800709ce2f9a048c14703b607645f04079898e0e6416982d109c60fc203bc34d06be034c1984075842617aa039c1db0cd20ec202dc413078901661b9867480af0dcc19940558c6a171200dc1370272037c00d8ae8809f133c2de404189ba17bc286403f89ba17bc287403d8d72154a00ec8ff063d006e26582a7027a04dc0968139054204ec02a8079007a031c06287db0f6a006c411865b036e0e5401f80410a8a0074349809104de18bc32188270f161e3c3c3847d04963ce448886db0c5607bc217858709d617ec412401d8082) (q (ReplayFast.packedGroup 6 0x375a069c05d06e20d3419a82eb05da03d433180170366059405d81bf01a6002463d41bf80123dc20dec3cd03b606f20c7c0fd07a600340c584dd066a063c00482c10dd2134c28c8cf2831f0bb4678418b80ba13541b9833301220fea0b6c3cd0339050e28c851b1b8d03f61e984d500ba253c0198063010a03f400981c1031d01ce1e680728227004c1758165134102360bd815e811307fc750407784620232031c0770069003626a8065001a0174031805d09ae3cc426a828907f6105c199813b01760e42031c331065e00cc1b280850226105c11e84e8801b019426a80891516062c62284f9069a05b4006833100c61274078408981120d340df408980ca06fc0a1800d810a02241af800d05a1050e03284d5065e06fc0b68063028505b61f483d880c7018c1cc8014828713541978331093a0dfc078406589aa098c032805d00ee0a2420b813b01220ccc1b881b3062605fc00b40d3879e076433e40a383b23a4a048c32301ae012a03bc33101a600ca032c26300da1354051806518aa2f5c629816d03160d34622406584c601b4051840309aa019427c8077069a01e409e8331088a127423680d301e200dc186818305a20f1c21e801902ca050c3598eb10766083c75f406580ca062c0518c3318962f545f683d10b4e3ac4048426389aa101c1dd8c0f18aa2a2c5eb818b188a0d34131816d18a5101e26a805d06320a24037841702760fec19983710daa06ca1fdc323055d0eee26a81bf06fe01bc131c4f9069a0cc424e826280cb019462341bf831606fa131c3bb04c603c41ecc30d05a10e461b881b2852f1474350428f866a0a3a0b3c279098212fc18c816704eb01741c840ff80ba09d402484ab024e0a5414b818f01fd09d613a834a872303d4060c0c1002d0d2e02e8f2f129d0cfe2c882c4864b02f400942ef801233fa16dc333055f017413c84a100950ab628c8df28553040407a415182a21502076c4d50c8e155407642a389aa0cc4309833515990a6e0048cf885331464681428f85d60b42144c34d09d105b61e88331088a0ecc38086871d2a077c0b6424183be090213dc519032d09e602e8e6700960a1c093426f879e0672135c51905dd067626a819c8497002467240a3831630340518c0e8453146c5fc41bf80122fb205ec0bd0882005a065cb7702fe057c0b080cb037d06de3748eb100eb3d6c16140658316019411481b704de09ac15d84e909ae2d8c00183f5036e074c03a87010762092a135c2d918260b6c135828e84eb0e5c1a7425f8666126c239425d84ba063a0c5c18b00c907ce0f9825f0131062e114818a84e304e409e80308357085406c418b831606aa125c24118c1091e22a824a83570e440e981ab181e06f462941ab8356074c12042458c3e1822121c7370d5d08a60da820d80d6033a0dec2450486091a03ac1d309aa3a547358149058a060c19a83311e2e00da032c06500e9024620186b30d8e0c94048406584ea0f1c03281b700d626641e1809b086e126c07882bb037a13a20c5c18b05360f341ec41b7841a309a0c5cc55079a314a0bccc39079a30fa032c2bb09d206dc0c58065083e09ec201817880cb062c13d82bb09d2100c0328179845205e20dec17f00c60c4400b417998da0f5c5f14065855a06dc2018065078e3e5c0de4065878e06dc03283c107860ab413a840b093603c423a840309aa05e40fe82050b9a032c1fd81cd053e1b0474a809102ca057c0d4857d0ada0e6428a417982c2058c0bc85011dc61742032c19b080601941388229855a0aa40d8c51d184901960db82ad08060f1c0d88064837b08a413c41b188220efc230849f0452175c079c1fd1d25019613a81b708060ab403683c7057606c403281bd077e03cc23a4065867e019435081610cd6059404841a189aa173430d861304b63b82032c40303fa08140e689e70d82060c74a809102ca057c0d4829f00ca03fe07f803081e705f40d0857d1dba191c07683fb055e0e740798032837b05f426380bd037a0e8c1cf8014837b15f41568403025613540fe85cd13ce15b40c182a283630d3c078840b0be60efc2e9817f08ea07f4102815f067a279c0d481830379062e0db82bb09d209d426a81b1084a062c0d9832f06c203c20d9c34b01e1062e1b5818a836309ec15d84e9036a0ab420181b7033609d41e384d5051209c415481b10532119c0d983330c9615ac1f9c163151e057a154ce9303fe2fa2131c34b065e0e7401ac03304c600d2144c4d505520efc23381b104f33a4c0fe827905110ab661f83d717a50aa61de840b04ed09ee60c83d7179d06de0cd81b680eb0ab4154807483df09ec0f743838bb604d203ac07504dd0a3620485b9078101d603a82ad05761354274841f084a0a341c181b108ce06cc19986d10a320db45488836851b30645e78c0b17ce0a3460d81dd070f07fc749438385761a84335809102ca10a203ac2ad055201d219fcc250a4230aa178c51906723b1213bc3330da20cfa03ac075055909ce770823903df09f40b1418d839a05ae054807e823b13540d28163050a15d205bc4bf07e502ae3238612814b05ec0b04075857613a403a80b702d6100c61582bb09aa04741378519134e0cd419787ef066212741c18125098e0fcc44a80a501562612052c2bb080602941f9896e814b0aec17880eb080e0a0c052416b831a) (ReplayFast.packedGroup 6 0xc14078412989aa072c2228ccf0a36134c75883b5080213540e58ccd02520d84078840d0be20aa424bc5d3050a130a24ac19b00d21354199849186de00145e8420f805632920cdc02b00d232920b3c02b09aa059c24884dd03362bec6be800504da301a0cdc4dd005613540348cbf1572072c10781ad000a09b40cd43038606124e20682e6892300ac26a849115ea35ec002826d1805124601584d500d232f4559800504da2f72247c5b907dd09b62b9836f04d90c66263834f0631123610d85fa8917359c0368e36805700240158cf6890f32dc26e8cba890b35a426e8d668903375426e8dd8848338b40368d64805700ac12084e704950916677806d19a100ae0048481048a0a1c0ed802b19fa10ae28e83bb8d423a4c335842a850f0eec67f4245850e12040ed8009005633f428e8455048a134c7498e7f1d6207f41ac875107ea0ff46848d031dba341a143c02b001212040ed848519fa14741e880d31d620ecc222845309aa34247438e9b044e1ce414344858012120e639806919a51206004824109c63412120c009048233e223fce4b00da361a23eccab00d2355a23cc5191bfd10a665380691aa5101e02e832488070f3c7d74229885201b40348cc882cf101c034822881ff03fc0b3407b826204cc03d4395880601ac1ca446198ee01ac691445188a201ac0348d8288a3330c0368c8c889f11542698e7f1d620b7e16f8750888f31dc0348cd8888331c40358cee887b32640358dbe884b32640348d44880731bc05f806d07290f66655806b1c0d09061ec84e1084a0ce428e8f9f04810f6621283390a3a100c7cf800907b233941eb81dd0715100e20184250672147400483bb1ce61154177425388aa1db41e68252885f0d1c19fc33f1d3d10b633c86b288572af41704429991e01ac6c544258056107e0048cfc882f147419c8f9e8807100c06444079b1213746c2440380d201b4015800905de33f41908c7287f737f426e8e0087b3002418ecd0509ba3402114ccc709ba331202bc4e509c634fa015c02b001208a418e402b855e0f64003800909ca13840158d0100ae34121ecc22904950f4e1e98dc109ce38f21e9c4e509c636a2114c009045233da1ddc06b18e50e5663c806919b500ae004802b19fd0e46255812686bf01ac1a2c0691aa90c7667c831389ce3392176c6470c35062e6a484e71ae500ae01582ae82db1a1c360402b8316137c26e84e1045200ac5df8d9b1b1e0d1c0b683cd058a001c3748c0909a60dcc28c8d98848b115c118851b0cce09120c5c2ed031608a412542ed84520c4c120800919ca139468283cd057600ac26a83470cee1b9c38382ed076501961e78064862700240158bba85db111419886d106a50b6e60a84e7189109ee6cb84e71bc909ae52389de845300ac135800700122fa45dd82291a0a076c0c389ed1d7e07f428c84d91a0508a65dd86e909ba138c120822919f109ae26986b3005600245dd81870a32001c0a28d0317d20594512424180123402114c3470ced07060ed81d9195d03f60038be4819300246694065879a32ba015c229005500ee064869d0d8d00ae14d8007005601ac07e803b00ca00245f5805d02e605840098219017906ce0048d0e80cb0b6403240fd81fa001c01581b30482015e176806b09aa09ac02b83d703ba0b0c3758e6b0d9200240e68be9029e070202bcbd10a3614646598057195909ae176872b1cd60b0c00483d718e50906035806d09c213546558c2907ae0c6416d833506e60b1413586e0836700ec0048d0480af119c02b414f83fa136207ec03b05b2001c006406387ae090201dc14f09ca00ac036803b06fe06cc13d403b80d60b6426a8331065e03f4031845f00760c72015c02b05dd0b860ec8146855317c42e741b389aa0fec199837103660f7c1df843705510abe0048cf6829f13940a7429980123422144c5d90c32174c71f428792c2165a13dc007072508a627382d9069a001c07e40d383b20d8a015c02b01a6062e273829a829f0b6400383d3031603f2069c00700560b6407e834d0535024602e80128057034c1e7809104de0d54004814f05da0b0c1ca86e30dd239ac003802a829f053c00480d304de02442708007045109ae28c8e1084530f3c5f9837304d634ba0a7c00901a609bc048822905da001c0a7422981a609bc1e7809109ca138426a800718ce0dcc13d8e5081a713540698333000e0024048822902da000479884e5055e2fd2114c4d501a60cbc19a8333000e002404884e509c208a40b682ed09ca2f8411e8ccb022a19840b2818302a63c5c02e8030847b05cc512422982da34c2069c355000e002404880d305da053c1e682c3072a1b8c3748e6b0057111437684d300560704272837317ee0b84114414f86aa13945fa837304c634da069c23d012200047988355000e002427284e101a634c45f983cd06e60dc46978519029e397c5568eaf1a6a20241fe84450d3234cc31986490aae049c1a2423d800e0024048823d05da0a1c1e682c31cd62f2c1b9867b19590a1e1aa84e517c20dcc66582638296275c08a423d801202442708c7a841f1464665409185b2001c04840d38002034a0c7c0af00fd034e63d8f3119b9024607e83d309aa063c00680d306660174733804b01220a1c250812681a713740c5833501a60b04735800903830a6439541bf8a32))) (q (q (ReplayFast.packedGroup 6 0x1ac0b384eb000a02fc015820f184637b408e82ad07750afe15f837506bd0da61bb836901e110ae20a83771e390dd628e8ee686bf0afc04280051bf602141748c26857f021415f419b83360dd41af806b190e0d2c6a6435f810a0d7c03743bb83b20eea1bac19b00da01a40428ca91ba60d2e0ec842a848302141a5419b8482066c002837488a30764242437586ea35941748bfe86eb02141ba8d5303b213541748a7b03961214602437588a20ba4600806b17990906036808509aa00141a5837509da2d5c120826d187113b626a81d909da12fc2828479077513b60ec84d518ae2a340e58c5f090b14641dd437580d201b466182e917b50d2e03682bf805637ba129cd4d00d23282032cd5b00d201920d6c4550a4206b201dc03b03a1030e0618016846b01741a5858500920e4473341ad82f23ac44dc8e7e833b10541ba8f1c82f31484269412988ae3aba053c1dd00fe029c0e64085810a0f3c0bc81290a3a121439784ed08f104a60428321025205e4042802b049e388a0bcc085079e05e428c819d000a06b41b68498835b00ac6118373055905e604283cf035902160948179010a14746e840858a1e021409484e502f20afc242806904a608d46e842bf810a04a427283cd1bb1084e17382131e39094e71982bf1ad105e62428085025205e426281be82f31214174808509ca04a41d584d5000a05e4129872a857f0ce422a837d0dee1bec73587071f6e0afa243c51d194d0ba626a84be84a72ab47578e6b07ea1114173833105d60cd415f4235879a054619c82e8810b04a40428487067214746498069046a34f2042c4870a3a0ce40948253000a143c034853106fa1bdc73581510582060c0c382eb1782307c07a805d010a00c2298c1291a99143e0948ca082a339ac160873b1d2a0542281c31904e913fe27f8d6289df00146054487890a121c0948dd0890f04a426a84bf0a591216094850c8687146465642538252143c28e8339090e01a4277834304a612021a1c343090913be01585031ac6094c71444878a1e0ce428e812909de0d0c24344ef805613fc27782531915143e094850d02520aec287852f89d2032e0658b628a5b001460f450f89aa13747178b59000a09b461d44918922329a286c02b1b9d140e01584dd1c4d13fe0348cb4825304a419081290672147428184ff0a0604a428680690a130ce40028bfd0a0a14246ac450d8252140c285c339000a2f442828cad0a1319ec0878e6b143d14161bc81a7144a013400782e48a0704a411b802b0a0332940348d5089ff115411f44ef997e137465e4343879a0ba64d883430e5d082e1be8a3b0dee0bac769418d8eca0b14375868d0d920632094c20b09de11e41058129079a13bc1748dff09f719ec5568e6b1f7d13be1058129079a0ba439784ed86f212ce0028c2485d300ac6f6420b85d212cc26284d504161464276420b8966135417484c502520f3410584ed800a1252262c4d5097112f62ed8401026912ce01584b3055a04a41e68df30417135410544b382520f34015819d06e60bd60028c2285d304a417482f51b2504a609484e51c0212cc27284d5097e12f2261c1fd03a63a4a25fc65f04d912f60028c2c897701a46ad44b98836072a259c4e504df00ac6fa4129805604a41e7826f096636b4201872f1b7612de1bc84ae80eb1c2c3758074896704a4137802b1bda12c606983cf036d10365068b73022109be137840d09620db41b78403000a305a258c40d091d082e33d8eaf1cd6082a201c519049f0f3c1278402881b0f3c26a82a98552034a17ac2bb0b0e13a426a848f05460bd2174c3cd0056135403983f505d21ba415482c305d60b9c6f642e983b60d8a154c6e91d6206161628185076504a609482a9081a0ba46c944af800a3042174c2bb09d613a405f802b09aa37b40028c2501ce37fc28c85790cf6397c39d880905d205940af8161033207f42a988f71d063a4c3198e05044e050473e861485d3146408a8147049f0bac12740e785d2069c26c837901ce0142206c129081a12bc24744ad89aa12b2257c4d5000a12b6582826d1811127e0b28114891f00ac6c8440d85760aa427584e909aa123c151840c8933135424a440d89aa001424a8519081912565a0826d1855123e27580bf005613540028c23023a37cc156840d835a051c0b2815f02c206640fe814b1d260d540a0832f066a19820a3c3c70cf61cec3918e950af2045427b8147057a17640e9840d0a79047626a81a706e60cdc08e8051095a049a236c2311bf1103630e85ac87f714641a381871f310aa615483fa86ff0bd427442a982ce135400282a709ba2d1c1368c2c854f2cec1368c2885470db40e5832f099e0dfc1a94167805637d426e8df08253059c09484288543350c0348c9684c700145ec41f183e234ea109c2eb06aa13d42a885d90c66173a0f8c069192104a6094819b03e23aac3838213088a0ed41fa82e71e3a0bac1aa826284bf275c0a542138a32397c404867b0e7615e426a833306620d5419a814b0aa214f40cc863302c60a8c0fe8d5f0c023a0a0f8c3ab09d6356426a836d039607c478e84c509963bb20f8c4d506da072c78e84cf15fe03b412f419b80563542094c2bb09d613a41d580690336123c24a846d08ca04a415082a70cbe07c40028212825311140948eab0e0e0ed41fa82e70de6) (ReplayFast.packedGroup 6 0xcfc65c427f9cbe20243958723001a15e4109817302ae05840af82151f1d056613f8650821f03140358c90818b031408781590859072e0e58e08885b03140068d95041f05cc0ab815502c2057c18e82150502083a1bfc62f0b510dde28e8dfa83270de40d3857109b106260b9815702aa13440b0815f042a06e40c982810cda0622107cb57002105660ac81cb966a03aa0acc5191c11043e0068001041e03143958e6b021e37ea08ec0bf00e201ba075c52703950316062811d01d60d7c2938dd681d70034000820f018a00343958e6b021e03ac0ac40c5823a03141bb8001001a01b426d85271ab10dde000800d018a0474107835f0a4e340c194835f0a4e0a9470c43298002003420984db05ce3c7417583291f620efa062c00d00020314107c51709b503160628ee700da354a062c11d001a000410780c509b6145c3958e6b021e33f21b1c1dd00ed03161af8517018a07fc39588f71cd6043c70285251bfd03160628dc50a0a001460d435f801a000426d43458a36147470242bf8672278a107c11d001a000420984db1e3a145c10782bf1a4a14942b28d2b0bae07f447b42bf801a000426d8517041e0afc006800109b6145c19fc173063b055c2618160857f36ec28284ae841f0ce410741eb8c3a0afa08ec11d03d60c6667b85190af219ec3918e5f1012084c000800d0482376c00285790a32377460f863506de154c172819905d6127c0af41eb823a19ec73581590cf639ac006810f01d734340028c3712fe13c40758f11155505660878da2823b14642bc867b0e46397c404821300da003400081eb04820c1418c831d19a615e433d800d0632146439d87230a8a07fc74981d302b2055c0c181650a7e045427b861d05d6176417285ab06de047218ec001001a090428c8e5f10120a9428c8d0911ee18d40fe89ff0aa50a96006800109b601b412080d10e5a1d6435086c91efe07fc1188a711d260a9470f81d307ea0ee47ca85ae863314642bc867b0e46397c404821300da357400082410a3215e433d87231cbe202410984eb1a0e3884002823100ee30bc74381d306de38741728f1d02e20ee44ce85ae860b1a84364806d1b3a34ec1828f7f19c90c161188d9e848314a426d41eb8cf639ac18281eb0a321a84364867b0e761c8c7358579001a043c67e81ff14e23a4c70081d302b2055c0c18165048107ae2bc867b0a32397c4048723042607aa087c339058227c408741eb80da3574062ce03018a07aa182c519054d0afe0e985b0855708c440242a79db2364a109c41304250a961738f1d0de60dac19483bf003610e4078426f868a32a2120c4f70a7e176430e85aa83d700345a58e1d02e207aa107c071017e083c4f141eb92fe2aac0dc81ea841f104c037408583ba36ca006c085001a082e0158cfa810b02140068cf683eb147419c8304838731c40348cd082a314740a8419b8a3a056e19c820a82a7104c17340c583ba0f5c28e833902a626c473786eb018a13ca042c37502b6066c0e184e5098a00346818d05079a02120e1c1f5037a003426a82bb0546340c0fa831d0a32135415d82a305d213ac04284e9028e05940af816103320a040a581a906aa0aac0e1419b83360034143419b82b6083c26284e109ca00346818d051a0214640cd81dd06aa3a4c7c9814a841f003426a82bb054607d42288d0283eb0034672415b801a33f2053c3b51d720b02042c51909f501d61e78074801b00ac042815b03ea13940068def1bea01ac65280a71b9d07d6120815b86ea0032075c06d00d605cc0758160814f0f5c4d886eb0d1a029a0a9c3d703ba3b244d8411d80d605cc5558161050206a414f82a5037207d40a9400d857e01ac08e800d000a0d7c107815b183e0ba46e8415b84de30940ad847901e509be27084d50972066c24a82a706aa14640a58f9300a5083e2728e0105d230b2006c11d001a00142568d92823b00ac6e782bf041e090408e84e504de0f5c13a85190cf61a8434380a78d92029a13ac02b1be50476270806d005637b408e82f4841f0afc035820e84830034247419b89aa106c0e1416f82f238220adc4e109aa05bc0d38f6281e707740b980f302c1009e4f88e76801b0014120815b00d6066c05f800d004e09d418c81df07ae0cfc2c3813f0576307c5e080eb02c205fc274433f86760cfa18cc15b00d6003465043059dbe05e213ac0050482003401385870576374409f84d505d22a140e5837e8483003428641099ece04220adc085001a00ac712815b004d08d629086a0801b009c006815b8b0e04fc15d852e801b00140ed8587027e0214015815b1bde01ac1b18ca50dd20f5c4d8842f1bda00345e1415b805609046a840eb80ba161411a815b002e004c18280ea846b0174733804906ee049a013c481090a10b40028027057e01ac0cd80bf057613b419c851d1dbe1cfc09f8c1f01ce375c2bc8541030e2f0411a831904ea0c041a744ed890a009c6e84481804e1202242c42d000a009c1748c1e885b009c286435f97a20ba4653402783360afc0138005017e0d7c216848501ce0eec24cc51d08f112161af842d06963092216c13f05761354151845109310d7e1af806b0a16329a1afc06b05d22f420b3c3391dbd03fe26e80ca804f0afc035819b02ce001418b80bf027e0aec015820f1846076407f8bc3030e009c216814882cf)) (q (ReplayFast.packedGroup 6 0x382200bc0a7002e003c153836d0281029e0848dd30212029c0b7847f0a32059a0cdc22f05c105be28e8167818a0eec00740a7821237ec08480a7000a0ce4062800f03b20d6c3758c2705820de44df4109814e003c1538355002e04241bc81670642003a0b3c4031c6105060df824e82130f3c0848005186d029e0538cfe821f0d6c35040a7801e0c8467e4017818a12c4007c00f002e01ac650406585d60ef41524017802e00340594017801e374c28b8017001e08dc6e885291bba115c67b83af1bb6115c05f852d06de10ac0538279068e2f0200bc253001f003400084db0a2e019400b800f03fe022c087806b1dce329c29488f71965043e032800f03fe005c0458517021e37ec29488f71c1d003e28b8065001e01ac65884131e3a0afc248400f802e022c05f851700ca38340878dfb0a52383c47b800503fa003c613410f802e022c05f806502ce001461380e702dd022e137806b00da321a039c36f1e39019600b8286803734b40358c80802f0d7c00d8017021e07fc20081e5018a01cc03285290116387a032c0c50036005c08781ff00ca1004039808b1c01043e006800109b6005c00d810f03e205042948d08828308fc00d410f8036066c006800109b6340c2938cfc81171004006851704263a4c09a83c70541006e006800109b6005c28b801b0a4e14a42418305021e05d200dc08b0851005e1af801b018a093417f85270a5238841518d0703b6387400b872f06de001461740179c3203140068141002e384a17fc01b049a0194701424d9aba01a465842138a2e09320a3cce300d2320a045c5171dcd006e00d808b00ca1cbc0a3831d1bfe084c68142a38462115c28b80c506b6073c38586eb0eee1b040ca86091d2a0fd40a482e70a762872045c3290a8a0f341e38065017e145c1d5800d054614ac037808b060634143508e1f046202fc364800505fe0742181c27f0bde07b41bf408b8652151403283cd054614ac05f808b1a0a387c47b800505ff07f40078c2c811701941e682a3078e145c062800d0282022c70a42a38a8a0f1c062800d0a522cb470081411bfa0c0c2f785a90c1a173c20a80f105fe0a8c172408b88ae08c403b81d30b6218740454329879a0f1c0328517001a0c746ff85291c36115c11883291c2e182430e85b103a601da194c5170ccd0c7605f85270637039c18cc4b319f9019622a83188037006c214852702ea01940a3c51709f5019629381750a52031400683c7079a01940a0847d04fe17bc2d482610c5d05061e38517001a15e433d81470d421cec1ad81d3028239f42d8401b84920ca41e6800d0632114c18e831b088a0314032832d08fa0c0c15185ef00360b8c25485ce865b0ce428b8f99046a051c0a0835a86530c64229831d06720b9417582c10dd205e200dc3cd078e0034032830508fa17bc17f85a90c22006c078431d863605d60ba8cac8637149418243198672145c053835506361bdc37d8e6b0e0e0b047ac83b4814f0b9478e82eb07ea029a182ccb300d2357a155c4970b9d0a8e2f780410a26072475d42a18bb229720f8c4570555043e20081ff00ab3a6c3ae8054801f058c0b0836f0856068c1728127001e1972062c10f0a32031412781f0821f043c15d815b03ea36620f8c15b03e209b6604800519c907c6062815b021e07c41b7865f04da145c2948f1d07ea1f2c6cf41f182b607c20fac527054507160068001048105d60348d58821f043c0adc00d02a3106c0d5410f818a043c0ba80c5079e0544676810f821e056c0fa81c50a0a001418241f5818a066c6c9415b821e03141e781511b7612dc153410f82b6043c0fa82a0860b2fec0348bce8563292422986a482b71464062815b1b250a9e1e7872e854b3f14196427f8bde16ba131cc7d00d2337a11fc19b19f905d6676851d02e9071664d80691a8d070e2f785ce82eb0ce411f84550385043e20180c5821e03141318175001a07120bac00d02e9098e08780c5001a36fc5bb830702fe005c0af85630a21005e183817f02be144400b83a91175072e22c831e82eb2e4c0d5410f821e05d20dcc03f040d043e006810e82eb05d4062843d00d6003455981ab89e22aac0b9897f02c2055c0dc8281035507160e28001039505d60ba81898a2e0d7a0bac00d031205d4122c00104c505d606281751c2207146cc421386de083e0028c2a8397136c5bb855b1ec1062600682bb0312072a0bac20f04fe151403680c50426151406282a502ea0714122417580020034120806d06520c1415381ff1d26074c0ba8156854f2bfc15342a580da355a13fc20f018a09fc2a282a5038a3752152cda5054a0dbc5bb42a589de339a13fc001001a083c12080c5065209fc182800d05490a9e7b681750af50a960ba831c84ff34041528e12842734f40e2848a841f03140e58ee7041d004610a8010841f15140e28dfc83971cac73582a6821f0c1c15840c5821e146406281cb018a0ddc08740c5821e146428d80c5001a0004035848704822afc0758cce821f043c109800d041d084e6ca810f818a00340878213067e09fc18c433f8a4e12e218cc06b195909fe18c800d067d098e29384da842701b403580010882324c6428a9f01d6326c2bc867b0482397c3918c9f101208c41098f291939043e062810f00da09fc21680e700d63b9c63b806b1dce098a216c06b001a) (ReplayFast.packedGroup 6 0x4dc53180a1003e008c01080250f5d008e09e81390276007c3ee80230f5904de128813d027200e409b8a6284a32b14002825104c6197c540425184a209c419d8b2c84e32b14123801f014204de09b8270803f04e409d87e1027a04ec3f6801f0f6104de09e8137027209dc40c801f0f8109de09e81370272009401187b484a304f409c825114bd098e1318ac484e304f409b81391112203401087bc84d32b141348ac50cbe00245b04269800a2a1a131c009165109560ed83ec809f0f3c2db4033827a04e4138804f006509461238038833707640cd424788361d020c0c4cf069d013e3a0804f0576132c09e84cf0276000c00a80130302003c18a41e1801e000a0ddc3e901e105560b081bb02c504ce0bb819f02bd04be1f78eeb07e104b60968d7705463902096c12d1c8e11646bc412d88aa114c6c040ad8e3a1c5c22e40a989ce055203dcac300f62ccc09981fd015a2a8c0548b4503c22c72054c009164e0ad40028a7f025a04bc0548b22825f0bf427182e51e060f9c1b440ad80f62ccc0fe8247002e2c745918009164e0bf40778b451eaa04cc09780ad0d1e1b0c38181cd0762076c1e382d51605091e77f816d80122c9a03dcb1d02da01ec1288247154509460ee81d9168a281c581407b83fa01ec58e416d963a07f40e9807b848e2a8c0b6807a848f01ac120c2b9000508ce0028a7e83c30f440ee81e114e108261cd8563117507161918474809b01241c8804c83570f841e04193886209da055c52501550616218818483130624781418d88a6148c303418b8da220dc199418985ae07dc1e14185893603c20b5c16507d905a62a38f0282bb0d34169415b856e090202bc0570315051e29482548263137418e40b58a3a3cb2040c009016a0202088c193144a07241ed40b5856a02a2040c0b501010426272815081cb0adc00140b5856e02a600b8002810f0ff4041c52106b2134c55686ef16f20af44d14017801a000400b8edb09b6020c05a8087015203941e785170599039622382f104c5034e0cc815c816b020c054801706be14a467e8517089d02be290844e8153003c67d80838012003c04180870152388c19084fe8153062405780870152003c190815b1b5902a605783cf03b202a2057c00f01061402043c1c5002d020e004801706be14a40078081846e37b203fca0b0b85005e00b80d3001a01fc67a8ae1035501fe084801701a6345c0a381d9001e34841e780af07ee0b7404182c3010e1bac0b4868d0cd61b2403f80810292073c0e680b504a209a434886cf0465020e0ec82dd0586020c04386eb0d1a19ac364807f010205240e781cd041209440d78269169e1b5a057c109002e034c0a38d17079e0ec438086871d2a39ac16182eb015d034e00b80d3001e002471540d38012005c00780d302b636d2069c00f002e04246c0806919820f3c0ec80a90a2e003c00b81091b0201a466083cf03b202a415482be81531cac5568e930d0e05aa03ec13100f9005e05480170a2e0bfc1e782cc80fb04cc03e40a9815202f60078cfa802f005c05482ff079e087c67e401785fe146c00b40a985fe0f3c05483ff017a0612054c247030a0bfc05483cf07fe02f628b8aac815302a419f40b1840a068c0b14091817a0242054c2ff02120f3c0ec818d066a003c1a0834701a61a2c758807f01021a0c1d880b1015203942258a0d0222060c01b8a66830b00240c28246815f0764170807f02ca02bc00c418580120bfc084833f079e003c0ec818d06b6034c38586eb030a1a2c34183b10586020403f845308960fe41c680a908190bfe08484830012003c28081098212342400482fe830b1bac385818485ff04240078df8821304241948cf68213146c084800d05fd0c6e1fe845a85ff08c422b831a8213115c35a82ff02110ca6004810885ff341422b83ff0e1d04260848247801e373a084c329001e0bfc0848457001e003400084db0a36149c1238dec8213042419fc00f001a0cb60a88d90848f39e419c86fb065a091a194c00f1b9e003c153800f05fe0ca422b800f001a37d418dc31b1d5d0cb61e381ea8653115c35a41098212003c6fa431d8bde16a218dc3c71d3607ae3628773039e07ac3044303981e001467542ff8462373a166c72b155a39ac45e42bf9bf2148c6f642a79bf2147c6f942a5801235fa151c4571c8909e622a870b0dfe2902137c5230d4109162908e08847f1484681422f800a302202ac51f00a9084e0028c28841f07641ad41f586b608d203ac68d00e905b60b681cc83c305b403f41bf9bf6148c70741979c0a147c6ff41678dfa0b3208ec1db021d04261e681e080cb340c2908cfc802f0f3c0cb400f801a042400b8245001e06fc26986e919ee001460f836f05ca019478e40a7841e340a00bc0a7002d042600783751ba1031660f8077800a33da007c001001a042412082bb018a04fc0fa8017001e07641ad80770d42146470d4109818a003c0ec835b0426031400b800f03b20d6c08480bf0635042628e86eb0dfe1d4a053c11d001d005e00b806d1a9a031400781d9014e0034000810906b601b412082451abe3ef46ac40a7814e01b46a6800f018a07641ad816704271264350416782ce029c03680e703e300145fe416f80023b6a0b3c0a7028301b46694017802e374c084c0c5001e07641ad82bb014e04fc0fa80170ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x24c097800519f904be0ed835b04f1024e6128c3104f208c404940cf8056033a088c2e30222128c266408f808a138c0e0808f01ce0d0c0874111808a0b4417385b9077204ba07fc3d50afe0b92047c451011d033e61180a7800a33ea047c1d901ce011427180a7011e03cc727408f808a139c27180cf03b20d6c385875701ce029c13a84df01fe0e9404786ff05fa2b44172811105a20ee4704411186aa0cd431b8dfe811f0f44731859707ea0b9c16482cb011d029e07380a700560ba46f940ff83b2058c0af81fd02d5039e07f80eb0a0a039c0ec835b02220a5c67e411183b20d6c00281b10d41043661680051a0903fe02284e709c6033c07381d900560d6c3ab80ff09be33ec0868165033607f40ff8df70c8e0e1411184c8821b00ac67d8a2505e903fe015804509c637d40ec8df90c3e165c1e88def00da354406882310c5a25da073c02b194a011428284e301ce2f840028c7e81cf076c07380f38a3a043a073c0eb194d01ee0028d1c80af076443f82e0808b0114201800d061d01160158415001a14146f3805707f201a41f6811100da0f340068521008a0f4c0798da8808b0444006804509ca363a022c05700d20fb400683e709aa0f341fc8de90a423a6c39c82350d92077402983d1008a073c55d81fd155a087c2cb8595088a089c1fa861d0511015e07f80e7001a379c1e1820f07da0fe403583cd0a3a039c088800d08322aac0b9819902c207f403d8429081a335c02b832f02f2097c01e8e83097a0d5c0b383c9021910a67b58de2883336a41ed8d3e841f0444006820f1b1e00342728de8841f0f3428e85870a5e05cc0b081fd00a60fe2088c3f9001a00ac6ef8419079a00341f384eb0222379c0d682351a9e01a410783ec8837136451281fd02ca066a20cc3cd001a00ac6f1806d00d60fb40ec8ddf01ce0d6c11a8de6879b00341e682e91bc110560068dde881b01a40358d6c88070034610425f8a3219ec556872307ea0b9c78e82eb06aa097c73b43f9801a37321fbc35b0ef50fbe0cc8e9687db003465143e9844e1d643a243e78786137406583cc87b714747b543cd801a00ac6ef43c5833a11c413143c3801a3792197c00d1ae2052c6b7418185ca135478e833303020cba020c33913620b041e382eb0081049e141812682d32b4417e807902d20b921e0c0f10bad07a60f482f284670bf4119428b8a3a0a2a1bbc52312490aa621d82a88477000411d419380da064a03ac075166509fe2f784dd0b52098413f418586ee06121dec5d70ba20ddc253843501b10c8e06b869e838b069c028409b893a0c8c237806d0389025606c8211086e026a042c0851c5202546d043af84ae025a152c2a519c10de61bc8c7487531c8c27b43a79aa20ff46aa4085810a07640ed8cbe810b021464a4159894a05621d0c49d1ddd04c624e836101b1010609889bb00810e6e1ae846301b10816102820301410cae2948467065509de209836b04ee0b9a1ccc3a11eed0e4628c867b0af2257a026c05d0099078615a81e086ff119434f403181f200c2116c4e304590de60ec81df1a25089622182250bf10dde26084c708310a8e30782a286db14a41954369869203621afc3e107850cfe1b08bae83df14647c2415584ae07bc0aa833e86bb0f141a3c40f01b10d061a4836b0216124c06c433f842a0282194c1d90d590bb61cc83a7009508661b2832e82db138c7934075958601d40b6407d8a46086203ac07516460bf403e423395a20bb4172407d80ea2c8c1288b3900f62b0c172816306aa06640a58b3f0a0a08ca03acac302da0ca45518075079e01f2194c08115ce3cc415a816c850b126c23a41a5834a0cdc142816286430ae476d431d86ba052a07ec00901f90c3e0028cf88613274c57b80cc85ff104c01c42fb893a0e5c06c4169894605a2128c4df16c6265c5bb84310946094406c415385f6054a159c4e702a101e603c8bae80670acc18789970066000a176c4a305a63c0c1cb81ba827b0b941738397027907ce00c8013074e0c5204dc1f30135064e234819307890b7630f8f7885ab0f8c7cb40b59cd61bf405a419389aa11a40c983c2807300e41e240f19e3a1bcc078429f88ce0f0a10bc1c9042e028214ac6470a4a15ba0d4c295053e06a215ec49d07010aee12d80a085230ae400082b305220272154c59b0bf50a8e26a85a8850336440c38bc2815337c42bc8df28023057c0b0856901520a04008408981123dfa13bc43f04e30e6406c42699a4e33b40ed8d0c803f01ac1f1801e847700ac26d40dd81ba096411d403d8af200f4396417782ee05ec05042638a4a0bb2128c39706120b4a123c4a305a60e5c0b4422d87c2007a10cc4531cfd062629484be803f0f0400f81888023007c0084169803e05a20ddc01f0375084600f85468327007c0c9418b803e062a0c2c01f030907e600f836883ef007c3984147803e051a075c01f01d5079e00f86f48303007c0fb413d803e1532085c01f021504ee00f822c8273007c1084137803e07e208bc01f03cd040600f810081ef007c08b40f1803e20da06cc01f01e1028600f80d88073007c78e849d0de60a34078403382563d1410c80f6804b104c7c0401f84c6007c09e813b03c5008e1ac87d88043104c568401f803e0084267803306a5008600f82690301007e1288ac5027a04e409d82470072) (ReplayFast.packedGroup 6 0x10606080411aa5018e27e829480831474395873b09a61ba402080b51ab6018c04540c1846a030209dcd4f1aa604ec09e81de845308a4120420b83b2082a114cd67077608a20ebccd31a9a39746ad413b83ae04ec0f8cd6b0012335a09dc1d702760a946a981f71abe354426983390e5a1bf435c8f7303e22ff47538d5883e30d641f786bc8277087c6aa8d4f19a6003c09d81b503e101f61ac807c805700ac2f882a2848f00246a840c18182350211cc0091ad508d6209800f007108ce74082d684273a6c38382fd042508be271822082cf0f8c0358ad102ce0a341a3422b86b20dda111c1ab050a0d7a110cad105fa091c172421f819235420acc1590381084e17383f51f55083e2918ee6841700241ca41f9801233520fbc5231abd06d60da82e683bf355c0eec4171aa102d605a872a83af353c09ec3751aa502d605a84d2818f04f406341d582ca057c0b0819903fa0e220e0c18f1dd2009c17d8f1c82b3103c20484e307c2056406c41b5836a0b9201fc15f117600fa060c00919a10056060801483170d4c1a883e107ba14a40c5869883770d647da40dd81ba038a0dac40903f106be18080d8835b173c24685d681ab035443441a98462073a01ec365007904de09b83be824b0f74092419d9b9e11b46a8418f87c20efa0c6c277055506061cf831482d705ac2048361068d05ae5d78409068d05a6080815c808f011c072415985ee0564167416785ee0b440acc397175d053e7a381591e11052e0068f0282630da4195827105a504be0028d1e824b117c06c41239772061c60441118672150a086c51d032d03fe00681b481e3003401c40d5801a0392067c0f10b9d033606685fb044607ca061c00d05fd02ae1fe87ca8127135c798407984fa06a411c406784fa0aea016c02d00cd01be0bb815e80ab08cc0b44047801a0d344344045801a3b040ae84f9087200f61b880d880570f7c20583be801b003401e831300890036006803d008a139c6c6402785f20a4a006c03d008a139c0158d91008a003401382fd1431009e01e804509ce08ba006c04509c6139c01e8d9b019e00340238045007a139c013805500d6365202ac03d008a139c648402783ba009a006c045007a137c006827a808f033c01e804509be139c1d5805501ce035407f806f084a01c403c804703020dac06c4047808a139c01e84df019e015406a80ff00de10940388d4501ce000417e8ad101860b941fa8111008e09aa037c0cf00aa035407f803d0756146402284df09ce02fc0378093015636e207fc045004e15e433d825f0b1a163c39183c709ea0a3c1c8404d82c2058c0b281990099035601e804509c6139c6cd4055807a033c28c804509c6139c26a8adf01aa372421381ff00aa1cb47418eb107d2372a06ac04515be035401e80cf008a137c27381fd03fe05846e18165004e15e433d825f0b1a0ea206ac03d019e146402284df09ce277c06a8dc316262c5464e80270af2109c33d825f00d2075c0ea858d0b1e3a0c75887230e760f2c1e48d4b0a7e0e4411583b509ee13d422681af071a1b7206ac0d5026a163474940cf808a139c6cc803d819e00f428640ed81da2b42014c08f0051033e067803d008a138c6ec82531a9a01b45688dd301db0fd407640cf821a00f402284e309be139c6ea8dd9183e0ba46e882fd15a2286407f8dd7035a15e46e9806b041a104c2048ca11bb617d40ef80ce821b00f403b40ed87a2077c73180ed0e020594343818f0efd03b67eb8a291cc5039e17c8492819f176c4c9409f871e04942558f1c811f08842ae407f80fe38e422c8e2c80ff115422b8e34809b052c4f88114807b0114271808f007a12ec01e804509c600ac6fa803d011e01ac02284e3009a01fc174810c812706041b58045067e06ec1a08a3080ff382c70081ad1c2d01360228505007a138c086403d808a137c015803d1be20134067809f00fe00f402284df01d614140498e131cba1b1c7588dfd08021d42026c0cf007a023c034804509be00ac0268d7a819f00f40478071008a137c23e807f007a011426f802b1be2384428c80cf05d23dac6fe40cf807a011426f8213013f00f4076407f807a023c038804509be0f6201ec07f011e01ac67f803d03b6009c70480eb0a0a024c6fd8e0d0a3a0e1a03fc09f007a011406780eb0a0a024c0738cfd00fe380a067c1db007a009c681807f1c32011426a811d09320cfc0c0836b068207dc19882d105f204c2013c5190cf63a4c39181fd02c605840cc8165004e052a04fc03d03b6023c038804d07ee05d203fc5db080207fc03f8e5c809b1414049809e807b082c0ed808f00d601a402284e309be00ac26a80cf1bde048c0268df3055a12f47498df703fa058c0528199099218cc01e404d834e0694512804d02ca19bc5e141238d623a54362867b15de053c6f940ed808a137c68040e78a3a02ae17e8a3a813f03ac073806900e2011426f8cd30116355c6a9824d0a3a12f2049c1db01d6023c0348071013e0d1404983050116354c30f845302ce1b1c3aa877515de164c0c681fd0bb20b1a049c08f0126027e0228367033a06ec075806b00d2137c26a83c501da09cc12b825904b6027c055830907420cf417182d08127023c034804509be13540d2812301d601ac03880d108ee024c1438c271bf6383c0838459046222aa049c34503b6)) (q (ReplayFast.packedGroup 6 0x2dc00a8027000a004400a807b0185001600a8005004f05ac1738f1d06d6042a010c0a308910016002818b00290016002802700420052013c027002237fa013c005002a00440138e050a3e00440ac86a10d9237447008e5d19f9009e00a8f81081211ac1ae82f705aa0b94014839d03c5001600a801d000a09442fe82230bfa03442da80111ba237f47008cfd0462176c0838027013e17d445740058022001470280150022094401c815902360fd424c8e4f1c6239341c18d24800b00542a2801102b212640028d0d04d2043a061c0051a510056008801501d630940028015002203ac67e40b7800a0044676405b83b206a200ac0c5002a016c05b800f19d102de07280b6802b016c681805b016e005407280c30a3e0eac1dd82868187003c68f405b816e001402d8c0d0183003c072405b800a30ac05b801500b6104c0c6868080b7005405b800501ca01ac02d851f00da03041dd8be28183147c0ff83bb1d0608c45e6405b801e313a00ac0b7019202dc233829f08921024207821106c20db402d839f002902de008831880f7104c15a815303820bfc00680e70de63c7426d8167035901e637e81ca80a703fc0a8403b8462116401d40258a42148c70d4021804e0d9c0ee4011816a03cc0088021004a08d46104025856a030c76d8025062e104c379868109b6059c15e8021016e00ac1e08203019e0efc154861700f2057c0b280c30826008417382eb056a3b6c11a8de5022a01ea008c0f3016a0304080805318760dd46198011018e046c0b282eb022a30f2029c1090202147418b805301e20dd408e8011018e059417581151855047605b83f5189a2fb41c18c4a81e30404029832101e20fd4617851d185a0e0c5f440538202147409f83ab18d22fcc63381ff1d26014c3958e6b023a312416d813a823b1474007803907ea04d42c689b08203040415981a1000a0dd468e8aab03320c72080c11b0201030607980b5023a03040ac81f8823b03040ac81008183030460f80770183030428e8c2d023a302208dc32106ce003407881f1027103060608005047e07da080c00506ea33e2060c32103be03c406084e8816f3c74379803907020af403580b7077d03ce05a8317056a03cc20982ff0d02030c17386f300da0d5426d8517020200740b385d70b9e080c21f85fb02b204bc0e6811b046a30ca0e6c41305ce0c5c34086f3056a030c26d81670b9e10fc2eb82030bf6056411a8c4e825f104c18b86810de60ad406184db02ce173c173843f0bae080c2fd8159025e001411a8d0a825f104c18b86810de60ad406184db02ce173c173843f0bae080c2fd815905fe01b4080801d0a2e0d5408d8235025d059e25485650701046e22c87d904621bec362877304010406061815081e703cc0e68167188604040ac820f186504060b38c411886148c61f872d0e661d6408d8375187a30cc1b3802705b2040456882fd001a0b940f8835d05f60b4208dce5f1012176c31a811b03aa0fd456a8f7c82cf059c15981f986ea30820b3cc31185e0c5c13786c917d23dfc1188f23003903ce00280f303f2059c15983751a1508262918ddc82cf001468a8d1719ce148c395872906ea342c0ac81671a260de416e41f9816a3442079c37501e600141598cf881e700140fc8d1f19ea05640798d3883f300140fc815919f107e629181f79a0a0474672405b81d6016a098c3dd02610636075818c819f104c067402b87be00aa0f8c3dd068d06161db81848397148c0e541df801a0a320eec06d0735075e118875b0fb1073605a8c2903430014680404d801a01320cfc455009b0134757416f801a05ba0c5c00d0441053e2718e008227003c6f1402f81f200ba07ac05d022603d209ec2371bbd02060408cfc8277317400f8bdc815b1ba475882c505860ec41d9848908f610841c680ac820330d41108c3281ef0cd472c40ef8a4a2bda051c4670a520034074833301460efc0808f02819300340ad40a581ee0572051c34908ce062a045c4a50d3101161a68219008900561f283a30029016e22484670a52016c207814e809b0f1c119404183fe028a00ecd530082007469d804d043e357c0fb8d4d0426355404582fe809b007402080c91aa6334c12380331aae147411082fd15a2138c17283f506aa240422281a1009a029426486471ab100766ae80ef1aa6010409d81f71a76357c6a68cd308a610040ff8fab0e161b240eb81cd09c6076464383eb05ae0cd400e413b81de354c0208d551a9a334c12381ff1a7607dc0ac86251ab503f61dd8c8681df01046a980c90276357469d8d4d01de0d2c64340ef8a3a34ec07e83ab1d1a03bc6ac82eb074e35445bc86ef084d04ee6a98d3b1a9a01041178d5b01e7076c07940c9819235446aa8d53008234ec0ac851d1a9a03f608e8d5a81830d9c1a340419a9e04ec0208d5301fa0304004841719b90306753851d0182356209dcd531aa2142466940cb833e39b2060c35901060b341d68e7e816b05fc74b80cb060e2ddc26e82090a2101066aa813b1aa6010405a8d750a46358406082ff03e1030669f840d0776322205ac13b0082354c060813d03ee02d40fc820b021d02d60fb80b4827b08d46a8408b8776022a020c13b1aa6010466b8d61057204f469f800d081a3b6c6448d7103b207d209ec2ff047101060208d53018208d428e81dd0451) (ReplayFast.packedGroup 6 0x11b401d81d1020a1b1c0e286fd0d5101be0cd8500809b00bc07f8045001601bc03c802900fe01346e84079801601bc26c81fd001a0a6422b81e504620ffc0e886c70dfa3ac41d983c705ae0cd40e58cfc80df00740048069144a059426c81fd025d00be07f804500160034086802500de37b46e78453011208c403e81d903b632946fa83eb05ae00bc19a80788113373c1dd850080fb00340e78eb30d8e0f1c37e80c680df0094022800b083e043400680ec808b002c00b80451bbe019e00b829a808b019c07f800b001a0114760806f0a2e0f1c012807d0252354203ec51700fa04a46a6407d8a2e002475783bb08ae120a037c00d02ba3b0421c806907e2033c006815d1d8210e40f3803d06460bb2033c04b0016014407f802500fa019c0378bbd178e2f0c0738089179101be0058051004a01f40c8806701a201bc6a882811be6067422b8917100a11cc6fb849b023501be07f800b00a2009403e806700de004c005805101fe009403e808980123aac1dd87070906065422b83f5023501f628f811080df01bc6ac80ab1c3101be0c380090d4219ac0a481d90906039c683406781fe002c0348051004a02fc025800b00ce329415383ba80cf019c08883bb02e9019e28f80598012043a028c1a709b201641b9852700a2035c211812680173bfc005806185de37ba005ceff0016039423b80d100ce03940058061003a13640fe8299001233dc11881d10d8e04d467e40618016039423b80d100c2019e096819d0f46000a030c0e50016034423b8061003a115c00187a30462375c004807d19f90186072800b015e007202ecf6b1bc100c60198df0805f05e46f94025853237e2005ceff004a000c09980e5001602cc030805d01f200bc0188335030636546f180f5017602e412e8835078e0b1414886eb0cd605140b28a2502be05845658399034606e40c04061837e01845e28dfb1bde0cec0dd8f9f023d018668d8e3a80173bfc005804b855e373a014c2091ba1002e0308445004a012c0588003056e002c0598029034e3a5c03780fb068a010a030c04b016203740908025000604cc15b800b00c2069c26c806f03fa03ec0708227068a3a0a030c64f077a07f410280fb01c2089c12b81d1013a1b1c1e38eb11be6169c681404b80060adc00580f11be6000c15b811c805337cc009c0091a05002e012800b026602c407280290166004c222804b0032028407d804389a63abc0218eb1078e07f41da8099013a0fd405d81ed019a174a025c013088a0094005813301620394014817d025602840fe80fb00873a4c3538eae80270094005813301620394014854501ba048432783bd03fa081407d87d501c1002e01280e5002603cc7c484450166010c00c800b024211ba005cf890266002c0254019811e08540bd801905e610e40f9400b840e02840b080fb00160ebc06d404380521514095820700c2085417582f3078e0ecc38287010df239ac1618de11caa377a009c0e5005203fc2a28025012604cc0098089034603740218103053a03ec10380e1044e05540338e8f013a025c1e382250b5604747578e4308a63922081c177020502260b1808d02320222009c12b02fe3a5c0d180dd040e010c04780128197032c0c281c2819702c4065817d04fe0282027c1b31c49009677f8024802b013c00a4025804a37bc01280e51bda32946fc82b1027326ac6ef41358dfa3ac416f87d8815f38140578e1a823f38247538e06804b092c01284d9144a07f40b28134804b0394125811f004a00240878cf6826b0024097ccf7033631ca08fc197194e0eec6e8411d801233f46838d090456340a085c0091a2d03c60d3808d09b2042c08c837b01e1046e74d86c5046207440fd877081fb03f46a6411599660eec6ee41118a36386a01fc17f0bce0c4401f410f877631ca085caa100a103162a280c4821303240a34107828e14a402280a2818b03fc06280270a5212fc13641038026023c05040c5818a040612580051b2103ce24e846e818b092c0628317004e3642078c46f0111031612580f101e6050c12580c51b2232446ca824f1b1d031615b824b018a0c0a078c0f1020636dc64b8da7079e092c6d681011b79040e07f836f1e3a0b941fa82eb192236540278d8e820306dc7e540ff84963642079c0271b5903c612589ab001a01546c8401184620042076c453096a2bf475740e788ae08c418d409180ba05fc0be80908023101400840618256086c74b817f043a145403088ba81c705fc565401f89c6007a067c37106fd031e7a7831e8187187408840b380d226aa013c027031626ac013c0c31dfe005c01340818166364c06780b3018e02040028ca700aa03b40a74081816602040818d52819f030c04080b31aa60ad46f08d9309623cc465340c38166031a05bc00d00a902ce03d8375004f02dc0408151003a009c28b80b2804f05440818026816f0ad4061408180f602dc06780811bc1033e05b80c7800a37ea05bc005016e0ad4062c0550187003400140b787b60dd40028de2813f07fc74982a102690226103811f01c50016002807b81fe088201cc3bb196100a62a28521032d00160028eff001f00340a84005800a3bfc00680b30a2e003c013cd8f194600561dd8dcc800b00140358039036a102420781ae802318d4044400580a60054013800500223092002c015004e))) (q (q (ReplayFast.packedGroup 6 0xb61598016804b04fc00f8021800a004c67d401f827e002a00bc01f0282005a00fc01f001a008468c8005006d008600f81e119f5007e67b801301be340467c8013001a00f401c83350d92005c07480330062342200ec00f0015006600381070a520064010400780a6001c00280131b9d001e77483350046007c27183e1000a08b40368053003a001c0098dec800f116400340239dd2008c0b6843306d2104402980108047138c1f0818f05ae008c01240078396001c37d4025803e06ac03683e109c60b5c012818f0bfa11d4250809b00a6071400d4025803e17f4017401f803e0014012401f89c6007c7748035003625fc0b98171005900d61f084e31e060c2c1868137000a010420e8035094e128c4a64023864e008a01ac22d09c60f840518034800f08c40034041845a052c186830b026e104406c4007800e07aa01ec0071f3d00ee00385408073001c350403782a2002a019c17302ad001e0038053003500b60168324800f001c01d8517097e0ab40298012800f009c01980130932009c019823d000e06c201acf0305ae0e7c1a840299d820f74014834d007a1a7c092805f0069005e00b8cf88043028c010829e802f005c67f40338a3a37b2018c1d30351004e009801a8023004400d400b8016006a011c2b90ef100862338021011604c200dc0230726006a011c0070037006c0118c22805311a40c986a302d21a7a00cc01901c9008e053801b8046006c60f402380ee006e00d8081018203ac61580b51842011c61481230cc20cd406a401b810201ec060830e8033003427c834d014a0cc2009c013055d005610184068027002c018823b0a2e01ac02c824a8023002c00280151b9e005400980310022002c0068321000a01ac01c851d004500561578011002600c4005800d0642092c00a800919f20bc468140158066002c0068321062e01b400e831709323a6c269872b0e5a002434486c50dde1bf439186b91a0601ac00683ab06b222042f2833505ae0b4c1e382eb06522de400d81ef18f5004e0058013000a373c0088317001600c4036801d002600a400a81a709b20fcc14181c506aa1fe408540158216116400c4013802a004418b800b000a0eac018806b00da007400982bf004737dc652804119f5004e00981a709b228941f981fd02ca0a0c0e2835503ae066c65940138532004c363803700b632c2009c6fd0046004a01cc0c51b61004600580050022010c018803900160044021816f00d6002c00280451c061264653804119f901161258dac808704240054011801600141d5801109b228940fe81650076010c6e8819b006211840048dec808700446c9803b80a2039201cce230012343201bc05b04623dfc1434011802a002c00280310096004428c811080630904005401180d600e4036806b000a0eac07e83bb022a0a1c6528011195900be15c84e31df90056080800b802a002c0c48026802b00bc0278015001605bc01780151b5e37bc0058e09006237ec1228dfb06b2109c33d8e5f0dfa3a544048009050e07641708e93029205940fe80d3029900c6294823a805f0054005816f0096005407f8037005e37cc6f68521002e377c006819f01fe005401b802f1be637b429080171bbe00740218030805f005c14d80090076019472f84d30df23ac4017403b80760024032402f805e33f201dc0090776120a01bc0150192002a017c00d06fa115407b4015802a374c017801501ca37bc6fd81a7006e378c20b8e971c0d00de6ca8a2502ca13640fe800b1d1a0954705402f802a03946f78499135638246fd8de30e560ce40dd8e6b082e0b045e28e0705d6038a00cc8811bad005600a8dcf055e005600c80e5002a00746f689ab0279005600c80e5001600bc0d384d9144a1494046803b01620a5432381c9042e0cdc2ba811701de00542be850706f6098c30a833d069e032c133826504c200dc04a808505021e7a01dca2502ca13640fe81a7011a149401d8049038e045c06d80451b22066c6524045944a069c01d8049038e023407d80a102fe0692017c019005e36446fa81bd027100be0728499003237b46c88df3005e37c4021c297077632940598ddf04920fec1ad83c710ba2f0a017c72b0e760a5c26e83bb194a02cc6ef824906b60f1c0e988350b620a040614019801600640d38525005e191c74b8336805f069c2928e97005d006612580e5001601d40218019003a107c22a88810f1226ac6f34019816212644d581330032004c26986fd00120d6467c828b01060eb41244019817e12642fe8dff165e378421381bd015a0eec70083c7194e00fc0f481170031010e07284990086007420f84550e2a220470c404381ca126412589ab0086004c004829b010e341a021c9ab1c0637841fe8685037a0f3c1e38e01194e024c04f8cfc8033006405080fb01c21114021403b834e2a82017c1a507e50056292806309b5002e00a800b0076044c017403b8016003402a802f80c200560058017005e141401d8015008a0074086805c808b002c00a802f00e60fd425f85170076005c02287cb1a9d011600b8dea802b00bc013800b00d200ec0178505002e12fc1b780730a2e0b941fa82eb008a00546514045818a36aa01dc02f016e002a017c00b002e00bc6ef8067001500be022800b01fe00bc26c8a2503fa059402682bf1bda373c6fc845300de) (ReplayFast.packedGroup 3 0x4400d80a90046060c00f828080470524121803a803f01ac03680050122140c0c0894e803300140ad8df8802b008400e813f002600140358ca5027e004c03680050bfa0674008801b00d6076402b865302ca0a0400a8160802f007c0108023000f005c09f801b083601c409f81d90036001c0ec80051be607d46f64007800e08340368005001a006401480d1033a0a040c889088047001409f80131bbd008600f80051b9e005e004800f801e008c0108017004a008c05e4025804e3462010c02f05660082011c0250495005e0168cf7002e01b4011800d00320eac6848d05050e0d8c669402d805a002a017c2b30015)) (q (ReplayFast.packedGroup 1 0x1ac002800d027e004c0108015003232946f68df9002e001c0ec80011bea0f5c1c54001801a0c8409f80010022136c015803f000a04fc0098ded0672) (ReplayFast.packedGroup 0 0x80530015000615c8003003a003c0008009000a00341964001803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28465 : (runProg 6 (evenMask 217) (s28465,get4 s28465 0) p28465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h69 h75 h83 h85 h89 h110 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28465 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),Z5050,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,Z5810,Z1383,Z1383⟩,⟨Z2205,Z7075,Z2205,Z2205⟩,⟨Z3109,(R (R Z7664 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5192,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R Z7186 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3395⟩,⟨⟨(R Z721 u110 110),Z5423,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u68 Z1851 68),Z6348,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,(R (R (R Z7337 u21 21) u75 75) u85 85),Z2669,Z2669⟩,Z3697⟩,⟨⟨(R u68 Z1031 68),Z5625,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2027,Z6600,Z2027,Z2027⟩,⟨(R Z2890 u118 118),Z7460,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3877⟩⟩,⟨⟨⟨Z262,Z5068,Z262,Z262⟩,⟨(R u96 Z1456 96),Z5846,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3165,(R (R Z7687 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u3 Z517 3),Z5258,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1650 96),Z6180,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨Z765,Z5464,Z765,Z765⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2693 49),(R Z7369 u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3760⟩,⟨⟨(R u83 Z1181 83),Z5692,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2070 112),Z6664,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2989,(R Z7513 u89 89),Z2989,Z2989⟩,Z4512⟩⟩,⟨⟨⟨Z310,Z5116,Z310,Z310⟩,⟨(R (R Z1517 u85 85) u89 89),Z5868,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7126 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,Z7769,Z3234,Z3234⟩⟩,⟨⟨Z621,Z5293,Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6240 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7264,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3553⟩,⟨⟨Z894,Z5501,Z894,Z894⟩,⟨(R u54 Z1936 54),(R (R Z6478 u21 21) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7402,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3820⟩,⟨⟨(R u96 Z1238 96),Z5731,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2133 u121 121),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7549,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4775⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5156,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1558 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z7155,Z2333,Z2333⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z669 u69 69),Z5373,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6290 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z7305 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5563,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z2004,Z6534,Z2004,Z2004⟩,⟨Z2822,(R Z7434 u89 89),Z2822,Z2822⟩,Z3859⟩,⟨⟨Z1329,Z5764,Z1329,Z1329⟩,⟨Z2170,Z7050,Z2170,Z2170⟩,⟨Z3066,(R (R Z7644 u21 21) u85 85),Z3066,Z3066⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5056,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1419 32),Z5814,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R (R Z7083 u21 21) u85 85),Z2217,Z2217⟩,⟨(R Z3130 u57 57),(R (R Z7669 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z489,Z5213,Z489,Z489⟩,⟨(R u96 Z1607 96),Z6132,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),Z7192,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3417⟩,⟨⟨Z736,Z5432,Z736,Z736⟩,⟨Z1856,Z6372,Z1856,Z1856⟩,⟨Z2673,(R (R (R Z7342 u21 21) u75 75) u85 85),Z2673,Z2673⟩,Z3704⟩,⟨⟨Z1133,Z5635,Z1133,Z1133⟩,⟨(R u48 Z2038 48),Z6608,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z7465,Z2958,Z2958⟩,Z3881⟩⟩,⟨⟨⟨Z287,Z5072,Z287,Z287⟩,⟨Z1476,Z5852,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u54 Z3176 54),(R Z7702 u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z522,Z5262,Z522,Z522⟩,⟨(R u96 Z1654 96),(R Z6192 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R (R Z7231 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3460⟩,⟨⟨Z774,Z5476,Z774,Z774⟩,⟨Z1911,(R (R Z6458 u21 21) u85 85),Z1911,Z1911⟩,⟨(R u113 Z2724 113),(R Z7375 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3764⟩,⟨⟨(R Z1198 u85 85),Z5705,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),Z6692,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u121 121),Z7524,(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z4720⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5133,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z5872,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,Z7131,Z2306,Z2306⟩,⟨Z3250,Z7795,Z3250,Z3250⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5305,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1750,(R (R Z6252 u75 75) u89 89),Z1750,Z1750⟩,⟨(R u112 Z2482 112),Z7272,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3561⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5505,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1951,(R (R Z6484 u21 21) u85 85),Z1951,Z1951⟩,⟨Z2795,Z7408,Z2795,Z2795⟩,Z3829⟩,⟨⟨(R u96 Z1245 96),Z5744,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2139,(R (R Z6980 u21 21) u85 85),Z2139,Z2139⟩,⟨Z3032,Z7564,Z3032,Z3032⟩,Z4812⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5164,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1573 32),Z6068,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,Z7161,Z2339,Z2339⟩,Z3326⟩,⟨⟨Z677,Z5386,Z677,Z677⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6302 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R Z2574 u118 118),(R Z7310 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3639⟩,⟨⟨Z1004,Z5584,Z1004,Z1004⟩,⟨Z2010,Z6548,Z2010,Z2010⟩,⟨Z2829,(R Z7441 u89 89),Z2829,Z2829⟩,Z3863⟩,⟨⟨Z1349,Z5783,Z1349,Z1349⟩,⟨Z2177,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2177,Z2177⟩,⟨Z3075,(R (R Z7649 u21 21) u85 85),Z3075,Z3075⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5060,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1431 32),Z5824,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z7087,Z2227,Z2227⟩,⟨Z3140,(R (R Z7674 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨Z497,Z5230,Z497,Z497⟩,⟨(R u32 Z1636 32),Z6154,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R (R Z7203 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3432⟩,⟨⟨Z740,Z5453,Z740,Z740⟩,⟨(R u68 Z1863 68),Z6392,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2677 u115 115),(R (R Z7347 u75 75) u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3719⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5643,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),Z6628,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7503 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5093,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1485,Z5859,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7708 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z569,Z5266,Z569,Z569⟩,⟨(R u96 Z1658 96),Z6208,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R (R Z7236 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3493⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5480,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u69 69),(R (R Z6464 u21 21) u85 85),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u54 Z2743 54),(R Z7385 u75 75),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3771⟩,⟨⟨(R u32 Z1215 32),Z5713,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6704,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u121 121),Z7535,(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z4742⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5141,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),Z5914,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,Z7137,Z2311,Z2311⟩,⟨Z3262,Z7837,Z3262,Z3262⟩⟩,⟨⟨Z650,Z5309,Z650,Z650⟩,⟨(R Z1760 u66 66),(R Z6268 u75 75),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7293 u75 75),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3613⟩,⟨⟨Z927,Z5514,Z927,Z927⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6492 u21 21) u85 85),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2808 u51 51),(R (R Z7425 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3842⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5748,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R (R Z7041 u21 21) u85 85),Z2146,Z2146⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4888⟩⟩,⟨⟨⟨Z459,Z5178,Z459,Z459⟩,⟨(R u32 Z1578 32),Z6088,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2343 u110 110),(R Z7174 u75 75),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3335⟩,⟨⟨Z690,Z5394,Z690,Z690⟩,⟨Z1839,Z6320,Z1839,Z1839⟩,⟨Z2647,(R Z7314 u75 75),Z2647,Z2647⟩,Z3654⟩,⟨⟨(R u83 Z1017 83),Z5597,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z2018,Z6568,Z2018,Z2018⟩,⟨(R Z2836 u115 115),Z7449,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3869⟩,⟨⟨(R Z1354 u89 89),Z5788,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2185 u110 110),(R Z7061 u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3081,(R (R Z7654 u21 21) u85 85),Z3081,Z3081⟩,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5064,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1445 96),Z5834,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),Z7092,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3156 u121 121),(R (R Z7683 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z507 u66 66),Z5245,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1646 96),Z6162,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z7209,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3437⟩,⟨⟨Z747,Z5460,Z747,Z747⟩,⟨Z1873,Z6398,Z1873,Z1873⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7353 u75 75),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3739⟩,⟨⟨Z1148,Z5652,Z1148,Z1148⟩,⟨(R u112 Z2061 112),Z6644,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2983,(R (R Z7508 u21 21) u85 85),Z2983,Z2983⟩,Z4172⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5101,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5864,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z7121 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3228,(R Z7717 u89 89),Z3228,Z3228⟩⟩,⟨⟨(R u68 Z605 68),Z5281,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6222,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R Z7244 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5492,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u54 Z1930 54),(R (R Z6469 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2750 54),(R Z7396 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3794⟩,⟨⟨(R u96 Z1229 96),Z5723,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,(R (R Z6889 u21 21) u85 85),Z2113,Z2113⟩,⟨Z3006,Z7540,Z3006,Z3006⟩,Z4763⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5145,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1548 96),Z5946,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,Z7149,Z2315,Z2315⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z663,Z5363,Z663,Z663⟩,⟨Z1765,(R Z6280 u75 75),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z7299 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3617⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5540,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1989,(R Z6510 u89 89),Z1989,Z1989⟩,⟨Z2815,(R (R Z7430 u21 21) u85 85),Z2815,Z2815⟩,Z3852⟩,⟨⟨Z1315,Z5757,Z1315,Z1315⟩,⟨Z2159,Z7045,Z2159,Z2159⟩,⟨Z3052,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3052,Z3052⟩,Z4903⟩⟩,⟨⟨⟨Z478,Z5185,Z478,Z478⟩,⟨(R u32 Z1582 32),(R Z6108 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R Z7181 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3378⟩,⟨⟨Z702,Z5413,Z702,Z702⟩,⟨Z1846,Z6336,Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7333 u21 21) u75 75) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3665⟩,⟨⟨(R u83 Z1022 83),Z5608,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2022,Z6580,Z2022,Z2022⟩,⟨(R u54 Z2841 54),Z7454,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3873⟩,⟨⟨(R Z1358 u89 89),Z5803,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2193,(R Z7067 u75 75),Z2193,Z2193⟩,⟨Z3103,(R (R Z7659 u21 21) u85 85),Z3103,Z3103⟩,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z5051,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨(R u83 Z1395 83),Z5811,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2208,Z7076,Z2208,Z2208⟩,⟨Z3115,(R (R Z7665 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z485 u2 2),Z5197,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u96 Z1604 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R Z7187 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3397⟩,⟨⟨(R Z723 u110 110),Z5427,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1852,(R (R Z6353 u21 21) u85 85),Z1852,Z1852⟩,⟨Z2670,(R (R (R Z7339 u21 21) u75 75) u85 85),Z2670,Z2670⟩,Z3699⟩,⟨⟨Z1095,Z5628,Z1095,Z1095⟩,⟨Z2028,Z6602,Z2028,Z2028⟩,⟨Z2891,Z7461,Z2891,Z2891⟩,Z3878⟩⟩,⟨⟨⟨Z263,Z5069,Z263,Z263⟩,⟨(R u96 Z1457 96),Z5848,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u54 Z3166 54),(R Z7697 u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z518,Z5259,Z518,Z518⟩,⟨(R u96 Z1651 96),(R (R Z6185 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R (R Z7228 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩,⟨⟨(R Z771 u75 75),Z5472,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1899,(R (R Z6453 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u49 Z2698 49),(R Z7370 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3761⟩,⟨⟨(R u83 Z1191 83),Z5697,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2071 112),Z6668,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2990,(R Z7514 u89 89),Z2990,Z2990⟩,Z4536⟩⟩,⟨⟨⟨Z334,Z5122,Z334,Z334⟩,⟨(R (R Z1518 u85 85) u89 89),Z5869,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7127 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3235,Z7773,Z3235,Z3235⟩⟩,⟨⟨Z622,Z5298,Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6245 u21 21) u75 75) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7265,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3555⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5502,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1937,(R (R Z6480 u21 21) u85 85),Z1937,Z1937⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7403,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3821⟩,⟨⟨(R u96 Z1241 96),Z5733,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2134 u121 121),(R (R Z6973 u21 21) u85 85),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7555,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4779⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5160,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1559 96),Z6062,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,Z7156,Z2334,Z2334⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z670 u69 69),Z5374,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1796,(R Z6292 u75 75),Z1796,Z1796⟩,⟨(R u113 Z2556 113),(R Z7306 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5564,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z2006,Z6536,Z2006,Z2006⟩,⟨Z2823,(R Z7435 u89 89),Z2823,Z2823⟩,Z3860⟩,⟨⟨Z1330,Z5765,Z1330,Z1330⟩,⟨Z2171,Z7051,Z2171,Z2171⟩,⟨Z3067,(R (R Z7645 u21 21) u85 85),Z3067,Z3067⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5057,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1425 32),Z5815,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R Z7084 u89 89),Z2218,Z2218⟩,⟨(R Z3131 u57 57),(R (R Z7670 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z491,Z5217,Z491,Z491⟩,⟨(R u32 Z1628 32),Z6134,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z7193,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3418⟩,⟨⟨Z737,Z5434,Z737,Z737⟩,⟨(R u68 Z1857 68),Z6376,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2674,(R (R Z7343 u75 75) u89 89),Z2674,Z2674⟩,Z3706⟩,⟨⟨Z1138,Z5636,Z1138,Z1138⟩,⟨(R u48 Z2039 48),Z6616,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7468,Z2959,Z2959⟩,Z3882⟩⟩,⟨⟨⟨Z288,Z5077,Z288,Z288⟩,⟨Z1478,Z5853,Z1478,Z1478⟩,⟨(R u48 Z2259 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,(R Z7704 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u96 Z1655 96),Z6196,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R (R Z7232 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩,⟨⟨(R Z775 u75 75),Z5477,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1918,(R (R Z6460 u21 21) u85 85),Z1918,Z1918⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7376 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3765⟩,⟨⟨(R u32 Z1206 32),Z5706,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z6696,Z2083,Z2083⟩,⟨(R Z2994 u121 121),Z7527,(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z4732⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5137,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z5883,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2307,Z7134,Z2307,Z2307⟩,⟨Z3252,Z7799,Z3252,Z3252⟩⟩,⟨⟨Z645,Z5306,Z645,Z645⟩,⟨Z1752,(R Z6256 u75 75),Z1752,Z1752⟩,⟨(R u112 Z2483 112),Z7287,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3564⟩,⟨⟨Z920,Z5506,Z920,Z920⟩,⟨Z1954,(R (R Z6486 u21 21) u85 85),Z1954,Z1954⟩,⟨Z2796,Z7409,Z2796,Z2796⟩,Z3830⟩,⟨⟨Z1255,Z5745,Z1255,Z1255⟩,⟨Z2142,(R Z7037 u75 75),Z2142,Z2142⟩,⟨Z3035,Z7565,Z3035,Z3035⟩,Z4848⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1574 32),Z6074,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,Z7167,Z2340,Z2340⟩,Z3328⟩,⟨⟨Z678,Z5388,Z678,Z678⟩,⟨Z1818,(R (R Z6304 u21 21) u85 85),Z1818,Z1818⟩,⟨Z2628,(R Z7311 u75 75),Z2628,Z2628⟩,Z3641⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5585,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z2014,Z6556,Z2014,Z2014⟩,⟨Z2833,Z7444,Z2833,Z2833⟩,Z3864⟩,⟨⟨Z1351,Z5784,Z1351,Z1351⟩,⟨Z2182,(R (R Z7057 u75 75) u89 89),Z2182,Z2182⟩,⟨Z3077,(R (R Z7651 u21 21) u85 85),Z3077,Z3077⟩,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5061,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1432 32),Z5828,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z7088,Z2229,Z2229⟩,⟨(R Z3152 u121 121),(R (R Z7676 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z498,Z5236,Z498,Z498⟩,⟨(R u32 Z1642 32),Z6156,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z7204 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3433⟩,⟨⟨Z741,Z5455,Z741,Z741⟩,⟨(R u68 Z1864 68),Z6393,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2678 u115 115),(R (R Z7350 u75 75) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3724⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5647,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),Z6630,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7504 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5097,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1490 u21 21),Z5860,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),(R Z7118 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R Z7709 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z588,Z5267,Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6210,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7237 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5484,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u69 69),(R (R Z6465 u21 21) u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u54 Z2744 54),(R Z7386 u75 75),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3773⟩,⟨⟨(R u32 Z1218 32),Z5720,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6708,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2998,Z7536,Z2998,Z2998⟩,Z4750⟩⟩,⟨⟨⟨Z353,Z5142,Z353,Z353⟩,⟨(R u32 Z1534 32),Z5922,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z7138,Z2312,Z2312⟩,Z3264⟩,⟨⟨Z651,Z5310,Z651,Z651⟩,⟨(R Z1761 u66 66),(R Z6270 u75 75),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z7295 u21 21) u75 75) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3614⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5534,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6496 u89 89),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2809 u51 51),(R (R Z7426 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3847⟩,⟨⟨Z1307,Z5749,Z1307,Z1307⟩,⟨Z2154,(R Z7042 u89 89),Z2154,Z2154⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4898⟩⟩,⟨⟨⟨Z471,Z5179,Z471,Z471⟩,⟨(R u32 Z1579 32),Z6092,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2344 u110 110),(R (R (R Z7176 u21 21) u75 75) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3337⟩,⟨⟨Z694,Z5395,Z694,Z694⟩,⟨(R Z1843 u4 4),Z6324,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2648,(R Z7316 u75 75),Z2648,Z2648⟩,Z3656⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),Z5603,(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z2019,Z6571,Z2019,Z2019⟩,⟨(R Z2838 u115 115),Z7450,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3870⟩,⟨⟨(R Z1355 u89 89),Z5792,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2188 u110 110),(R Z7062 u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3086,(R (R Z7656 u21 21) u85 85),Z3086,Z3086⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5065,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1446 96),Z5835,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),Z7093,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3157 u121 121),(R (R Z7684 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z509 u66 66),Z5247,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1647 96),Z6166,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z7211,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3439⟩,⟨⟨Z748,Z5461,Z748,Z748⟩,⟨(R Z1892 u33 33),Z6400,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7355 u75 75),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3756⟩,⟨⟨(R Z1172 u21 21),Z5658,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2064 112),Z6648,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R (R Z7509 u21 21) u85 85),Z2984,Z2984⟩,Z4212⟩⟩,⟨⟨⟨Z300,Z5103,Z300,Z300⟩,⟨(R (R Z1514 u85 85) u89 89),Z5865,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z7122 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3229,Z7734,Z3229,Z3229⟩⟩,⟨⟨(R u68 Z606 68),Z5283,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R Z7245 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5493,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1931,(R (R Z6470 u21 21) u85 85),Z1931,Z1931⟩,⟨(R u54 Z2754 54),(R (R Z7399 u21 21) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3810⟩,⟨⟨(R u96 Z1232 96),Z5724,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2116,(R (R (R Z6920 u21 21) u75 75) u85 85),Z2116,Z2116⟩,⟨Z3009,Z7542,Z3009,Z3009⟩,Z4767⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5146,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1549 96),Z5951,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2316,Z7151,Z2316,Z2316⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z665 u69 69),Z5368,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1770,(R Z6282 u75 75),Z1770,Z1770⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7300 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3618⟩,⟨⟨(R u83 Z967 83),Z5541,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1990,(R Z6512 u89 89),Z1990,Z1990⟩,⟨Z2816,(R (R Z7431 u21 21) u85 85),Z2816,Z2816⟩,Z3854⟩,⟨⟨Z1316,Z5758,Z1316,Z1316⟩,⟨Z2162,Z7046,Z2162,Z2162⟩,⟨Z3054,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3054,Z3054⟩,Z4904⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5186,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),Z6110,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R Z7182 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3392⟩,⟨⟨Z703,Z5414,Z703,Z703⟩,⟨Z1847,Z6338,Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7334 u21 21) u75 75) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3666⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5618,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z2023,Z6588,Z2023,Z2023⟩,⟨Z2865,Z7455,Z2865,Z2865⟩,Z3874⟩,⟨⟨Z1359,Z5805,Z1359,Z1359⟩,⟨Z2202,Z7068,Z2202,Z2202⟩,⟨Z3104,(R (R Z7660 u21 21) u85 85),Z3104,Z3104⟩,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5053,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u83 Z1404 83),Z5812,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2209,Z7078,Z2209,Z2209⟩,⟨Z3121,(R (R Z7666 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z486,Z5203,Z486,Z486⟩,⟨(R u96 Z1605 96),(R Z6126 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z7188,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399⟩,⟨⟨Z724,Z5429,Z724,Z724⟩,⟨(R u68 Z1853 68),(R (R Z6354 u21 21) u85 85),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R (R (R Z7340 u21 21) u75 75) u85 85),Z2671,Z2671⟩,Z3701⟩,⟨⟨(R u54 Z1113 54),Z5632,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u48 Z2032 48),Z6604,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2892 u118 118),Z7462,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3879⟩⟩,⟨⟨⟨Z267,Z5070,Z267,Z267⟩,⟨(R u96 Z1458 96),Z5849,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u54 Z3167 54),(R Z7698 u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z519,Z5260,Z519,Z519⟩,⟨(R u96 Z1652 96),(R (R Z6188 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R Z7229 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩,⟨⟨(R Z772 u75 75),Z5473,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1900,(R (R Z6456 u21 21) u85 85),Z1900,Z1900⟩,⟨(R u113 Z2718 113),(R Z7373 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3762⟩,⟨⟨(R u83 Z1192 83),Z5702,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u112 Z2073 112),Z6670,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2991,(R Z7516 u89 89),Z2991,Z2991⟩,Z4620⟩⟩,⟨⟨⟨Z335,Z5127,Z335,Z335⟩,⟨(R u32 Z1520 32),Z5870,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z7128,Z2295,Z2295⟩,⟨Z3236,Z7775,Z3236,Z3236⟩⟩,⟨⟨Z628,Z5303,Z628,Z628⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6246 u21 21) u75 75) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7266,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3559⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5503,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1941 54),(R (R Z6481 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2787,Z7405,Z2787,Z2787⟩,Z3823⟩,⟨⟨(R u96 Z1242 96),Z5738,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2135 u121 121),(R (R Z6975 u21 21) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7562,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4783⟩⟩,⟨⟨⟨Z395,Z5161,Z395,Z395⟩,⟨(R u96 Z1560 96),Z6064,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2336,Z7157,Z2336,Z2336⟩,Z3318⟩,⟨⟨Z671,Z5377,Z671,Z671⟩,⟨(R (R Z1814 u67 67) u115 115),Z6296,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2557 113),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨Z989,Z5581,Z989,Z989⟩,⟨Z2007,Z6540,Z2007,Z2007⟩,⟨Z2827,(R Z7436 u89 89),Z2827,Z2827⟩,Z3861⟩,⟨⟨Z1333,Z5777,Z1333,Z1333⟩,⟨Z2172,(R Z7053 u75 75),Z2172,Z2172⟩,⟨Z3068,(R (R Z7646 u21 21) u85 85),Z3068,Z3068⟩,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5058,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1426 32),Z5816,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z7085,Z2223,Z2223⟩,⟨Z3133,(R (R Z7671 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z492,Z5221,Z492,Z492⟩,⟨(R u32 Z1629 32),Z6142,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),Z7194,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3420⟩,⟨⟨Z738,Z5436,Z738,Z738⟩,⟨(R u68 Z1859 68),Z6380,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2675 u115 115),(R (R Z7345 u75 75) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3708⟩,⟨⟨(R Z1142 u85 85),Z5637,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2041 48),Z6620,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2962,Z2962⟩,Z3883⟩⟩,⟨⟨⟨Z289,Z5083,Z289,Z289⟩,⟨Z1479,Z5857,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7705 u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R Z535 u9 9),Z5264,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1656 96),Z6200,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R Z7234 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3488⟩,⟨⟨Z777,Z5478,Z777,Z777⟩,⟨(R Z1919 u69 69),(R (R Z6462 u21 21) u85 85),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u54 Z2736 54),(R Z7381 u75 75),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3767⟩,⟨⟨(R u32 Z1209 32),Z5707,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z6698,Z2084,Z2084⟩,⟨(R Z2995 u121 121),Z7531,(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4733⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5139,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z5887,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z7135,Z2308,Z2308⟩,⟨Z3260,Z7804,Z3260,Z3260⟩⟩,⟨⟨Z647,Z5307,Z647,Z647⟩,⟨Z1755,(R Z6260 u75 75),Z1755,Z1755⟩,⟨(R u112 Z2484 112),Z7288,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3572⟩,⟨⟨Z922,Z5507,Z922,Z922⟩,⟨Z1957,(R (R Z6488 u21 21) u85 85),Z1957,Z1957⟩,⟨Z2797,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2797,Z2797⟩,Z3831⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5746,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z7038,Z2144,Z2144⟩,⟨Z3044,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3044,Z3044⟩,Z4854⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5173,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1575 32),Z6076,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,Z7170,Z2341,Z2341⟩,Z3331⟩,⟨⟨Z679,Z5389,Z679,Z679⟩,⟨Z1821,(R Z6308 u89 89),Z1821,Z1821⟩,⟨Z2645,(R Z7312 u75 75),Z2645,Z2645⟩,Z3644⟩,⟨⟨(R Z1015 u4 4),Z5586,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2015,Z6560,Z2015,Z2015⟩,⟨(R Z2834 u115 115),Z7446,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3866⟩,⟨⟨Z1352,Z5785,Z1352,Z1352⟩,⟨(R Z2183 u110 110),(R Z7058 u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3078,(R (R Z7652 u21 21) u85 85),Z3078,Z3078⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5062,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1440 96),Z5832,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z7089,Z2232,Z2232⟩,⟨(R Z3153 u121 121),(R (R Z7677 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z501,Z5240,Z501,Z501⟩,⟨(R u96 Z1643 96),Z6158,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z7206,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3434⟩,⟨⟨Z742,Z5456,Z742,Z742⟩,⟨Z1865,Z6395,Z1865,Z1865⟩,⟨(R Z2679 u115 115),(R (R Z7351 u75 75) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3733⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5648,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),Z6632,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7505 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5098,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1502,Z5862,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z7119 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,(R Z7711 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R Z590 u4 4),Z5272,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6212,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7239 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5486,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,(R (R Z6466 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u54 Z2748 54),(R Z7387 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3774⟩,⟨⟨(R u32 Z1219 32),Z5721,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6710,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z7538,Z2999,Z2999⟩,Z4751⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5143,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1535 32),Z5930,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z7142,Z2313,Z2313⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z656,Z5312,Z656,Z656⟩,⟨(R Z1762 u66 66),(R Z6272 u75 75),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2507 113),(R (R Z7296 u75 75) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5537,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1977,(R Z6504 u89 89),Z1977,Z1977⟩,⟨(R Z2810 u51 51),(R (R Z7427 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3848⟩,⟨⟨Z1311,Z5751,Z1311,Z1311⟩,⟨Z2155,Z7043,Z2155,Z2155⟩,⟨(R Z3050 u115 115),(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4900⟩⟩,⟨⟨⟨Z472,Z5183,Z472,Z472⟩,⟨(R u32 Z1580 32),Z6100,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2345 u110 110),(R (R Z7177 u75 75) u89 89),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3339⟩,⟨⟨Z695,Z5408,Z695,Z695⟩,⟨(R Z1844 u4 4),Z6326,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7319 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3660⟩,⟨⟨(R u83 Z1019 83),Z5604,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z2020,Z6572,Z2020,Z2020⟩,⟨(R Z2839 u115 115),Z7452,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3871⟩,⟨⟨(R Z1356 u89 89),Z5794,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2189,(R Z7065 u75 75),Z2189,Z2189⟩,⟨Z3099,(R (R Z7657 u21 21) u85 85),Z3099,Z3099⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨Z247,Z5066,Z247,Z247⟩,⟨(R u96 Z1450 96),Z5836,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u75 75),Z7094,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3158,(R (R Z7685 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z510 u66 66),Z5253,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1648 96),Z6176,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z7213,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3447⟩,⟨⟨Z749,Z5462,Z749,Z749⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7358 u75 75),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3758⟩,⟨⟨(R Z1173 u19 19),Z5671,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2065 112),Z6652,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,(R (R Z7510 u21 21) u85 85),Z2985,Z2985⟩,Z4236⟩⟩,⟨⟨⟨Z308,Z5104,Z308,Z308⟩,⟨(R Z1515 u89 89),Z5866,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),(R Z7124 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3232,Z7751,Z3232,Z3232⟩⟩,⟨⟨(R Z614 u75 75),Z5284,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1723,Z6228,Z1723,Z1723⟩,⟨(R u48 Z2471 48),Z7259,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5498,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u54 Z1932 54),(R (R Z6472 u21 21) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7400 u89 89),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3813⟩,⟨⟨(R u96 Z1235 96),Z5727,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,(R (R Z6934 u21 21) u85 85),Z2122,Z2122⟩,⟨Z3018,Z7545,Z3018,Z3018⟩,Z4769⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5147,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1556 96),Z6032,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,Z7152,Z2319,Z2319⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z666 u69 69),Z5369,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u3 Z1774 3),(R Z6284 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2550 113),(R Z7301 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5555,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1993,(R Z6524 u89 89),Z1993,Z1993⟩,⟨Z2817,(R (R Z7432 u21 21) u85 85),Z2817,Z2817⟩,Z3855⟩,⟨⟨Z1317,Z5759,Z1317,Z1317⟩,⟨Z2164,Z7047,Z2164,Z2164⟩,⟨Z3055,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3055,Z3055⟩,Z4906⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5188,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z6114,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R Z7184 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3393⟩,⟨⟨Z714,Z5416,Z714,Z714⟩,⟨(R u68 Z1848 68),Z6340,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R (R (R Z7335 u21 21) u75 75) u85 85),Z2667,Z2667⟩,Z3668⟩,⟨⟨(R u83 Z1024 83),Z5621,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2024,Z6592,Z2024,Z2024⟩,⟨Z2872,Z7458,Z2872,Z2872⟩,Z3875⟩,⟨⟨Z1360,Z5807,Z1360,Z1360⟩,⟨Z2203,(R (R Z7070 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3105,(R (R Z7661 u21 21) u85 85),Z3105,Z3105⟩,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5054,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5813,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2212,Z7079,Z2212,Z2212⟩,⟨(R Z3126 u57 57),(R (R Z7667 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z488,Z5211,Z488,Z488⟩,⟨(R u96 Z1606 96),Z6130,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R (R Z7190 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3412⟩,⟨⟨Z735,Z5430,Z735,Z735⟩,⟨(R u68 Z1854 68),(R (R Z6356 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,(R (R (R Z7341 u21 21) u75 75) u85 85),Z2672,Z2672⟩,Z3703⟩,⟨⟨(R u54 Z1114 54),Z5634,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2035 48),Z6606,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7464,Z2946,Z2946⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5071,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1466,Z5850,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u54 Z3175 54),(R Z7699 u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u3 Z520 3),Z5261,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1653 96),(R Z6190 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R (R Z7230 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩,⟨⟨(R Z773 u75 75),Z5475,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1905,(R (R Z6457 u21 21) u85 85),Z1905,Z1905⟩,⟨(R u113 Z2719 113),(R Z7374 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3763⟩,⟨⟨(R u83 Z1193 83),Z5704,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u112 Z2074 112),Z6672,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2992,Z7523,Z2992,Z2992⟩,Z4716⟩⟩,⟨⟨⟨Z336,Z5132,Z336,Z336⟩,⟨(R u32 Z1521 32),Z5871,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z7130,Z2305,Z2305⟩,⟨Z3248,Z7781,Z3248,Z3248⟩⟩,⟨⟨Z634,Z5304,Z634,Z634⟩,⟨Z1749,(R (R (R Z6248 u21 21) u75 75) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2481 112),Z7269,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3560⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5504,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1943 54),(R (R Z6482 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2789,Z7407,Z2789,Z2789⟩,Z3824⟩,⟨⟨(R u96 Z1244 96),Z5743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R (R Z6978 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3031,Z7563,Z3031,Z3031⟩,Z4809⟩⟩,⟨⟨⟨Z403,Z5163,Z403,Z403⟩,⟨(R u96 Z1561 96),Z6067,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z7160,Z2338,Z2338⟩,Z3322⟩,⟨⟨Z676,Z5381,Z676,Z676⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6301 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2558 113),(R (R Z7309 u75 75) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3637⟩,⟨⟨Z1002,Z5582,Z1002,Z1002⟩,⟨Z2009,Z6544,Z2009,Z2009⟩,⟨Z2828,(R Z7438 u89 89),Z2828,Z2828⟩,Z3862⟩,⟨⟨Z1348,Z5779,Z1348,Z1348⟩,⟨Z2176,(R Z7054 u75 75),Z2176,Z2176⟩,⟨Z3074,(R (R Z7648 u21 21) u85 85),Z3074,Z3074⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5059,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1430 32),Z5819,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z7086,Z2226,Z2226⟩,⟨Z3139,(R (R Z7672 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z495,Z5224,Z495,Z495⟩,⟨(R u32 Z1631 32),Z6148,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),Z7196,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3424⟩,⟨⟨Z739,Z5442,Z739,Z739⟩,⟨(R u68 Z1860 68),Z6388,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2676 u115 115),(R (R Z7346 u75 75) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3710⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5641,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2044 48),Z6624,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R Z7502 u21 21) u85 85),Z2965,Z2965⟩,Z3884⟩⟩,⟨⟨⟨Z293,Z5091,Z293,Z293⟩,⟨Z1482,Z5858,Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7706 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z565,Z5265,Z565,Z565⟩,⟨(R u96 Z1657 96),Z6202,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R (R Z7235 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3491⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5479,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u69 69),(R (R Z6463 u21 21) u85 85),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u54 Z2742 54),(R Z7384 u75 75),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3769⟩,⟨⟨(R u32 Z1212 32),Z5712,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6700,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2996 u121 121),Z7532,(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z4736⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5140,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1532 32),(R (R Z5906 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z7136,Z2310,Z2310⟩,⟨Z3261,Z7812,Z3261,Z3261⟩⟩,⟨⟨Z648,Z5308,Z648,Z648⟩,⟨Z1759,(R Z6264 u75 75),Z1759,Z1759⟩,⟨(R u112 Z2485 112),Z7289,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3589⟩,⟨⟨Z924,Z5508,Z924,Z924⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6491 u21 21) u85 85),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2807,(R (R Z7424 u21 21) u85 85),Z2807,Z2807⟩,Z3832⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5747,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z7039,Z2145,Z2145⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4875⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),Z5177,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1576 32),Z6080,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2342 u110 110),(R Z7173 u75 75),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3333⟩,⟨⟨Z680,Z5393,Z680,Z680⟩,⟨Z1824,Z6312,Z1824,Z1824⟩,⟨Z2646,(R Z7313 u75 75),Z2646,Z2646⟩,Z3649⟩,⟨⟨(R u83 Z1016 83),Z5591,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z2016,Z6564,Z2016,Z2016⟩,⟨(R Z2835 u115 115),Z7447,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3868⟩,⟨⟨Z1353,Z5787,Z1353,Z1353⟩,⟨(R Z2184 u110 110),(R Z7060 u75 75),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3080,(R (R Z7653 u21 21) u85 85),Z3080,Z3080⟩,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5063,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1444 96),Z5833,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z7091,Z2236,Z2236⟩,⟨(R Z3154 u121 121),(R (R Z7682 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z506 u66 66),Z5242,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1645 96),Z6160,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z7207,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3436⟩,⟨⟨Z743,Z5459,Z743,Z743⟩,⟨Z1871,Z6396,Z1871,Z1871⟩,⟨Z2681,(R (R Z7352 u75 75) u89 89),Z2681,Z2681⟩,Z3735⟩,⟨⟨(R Z1147 u118 118),Z5649,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2058 112),Z6640,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7506 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4148⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5100,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1508,Z5863,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z7120 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3223,(R Z7712 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R Z591 u4 4),Z5280,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6218,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),(R Z7242 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5487,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u54 Z1927 54),(R (R Z6468 u21 21) u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2749 54),(R Z7392 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3793⟩,⟨⟨(R u32 Z1221 32),Z5722,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z6712,Z2110,Z2110⟩,⟨Z3005,Z7539,Z3005,Z3005⟩,Z4757⟩⟩,⟨⟨⟨Z377,Z5144,Z377,Z377⟩,⟨(R u96 Z1546 96),Z5942,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z7145,Z2314,Z2314⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z657,Z5362,Z657,Z657⟩,⟨(R Z1763 u66 66),(R Z6278 u75 75),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2509 113),(R Z7297 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5538,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1980,(R Z6506 u89 89),Z1980,Z1980⟩,⟨(R Z2813 u51 51),(R (R Z7428 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3849⟩,⟨⟨Z1314,Z5752,Z1314,Z1314⟩,⟨Z2156,Z7044,Z2156,Z2156⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4901⟩⟩,⟨⟨⟨Z475,Z5184,Z475,Z475⟩,⟨(R u32 Z1581 32),Z6102,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2346 u110 110),(R Z7180 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3341⟩,⟨⟨Z697,Z5409,Z697,Z697⟩,⟨Z1845,Z6328,Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3661⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5606,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z2021,Z6576,Z2021,Z2021⟩,⟨Z2840,Z7453,Z2840,Z2840⟩,Z3872⟩,⟨⟨(R Z1357 u89 89),Z5798,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2191,(R Z7066 u75 75),Z2191,Z2191⟩,⟨Z3101,(R (R Z7658 u21 21) u85 85),Z3101,Z3101⟩,Z4996⟩⟩⟩,⟨⟨⟨⟨Z261,Z5067,Z261,Z261⟩,⟨(R u96 Z1452 96),Z5837,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u54 Z3163 54),(R (R Z7686 u21 21) u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z511 u66 66),Z5257,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1649 96),Z6178,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z7214,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3451⟩,⟨⟨Z764,Z5463,Z764,Z764⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),(R Z7361 u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3759⟩,⟨⟨(R u83 Z1180 83),Z5679,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2067 112),Z6660,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R (R Z7511 u21 21) u85 85),Z2988,Z2988⟩,Z4320⟩⟩,⟨⟨⟨Z309,Z5110,Z309,Z309⟩,⟨(R Z1516 u85 85),Z5867,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),(R Z7125 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3233,Z7768,Z3233,Z3233⟩⟩,⟨⟨Z618,Z5287,Z618,Z618⟩,⟨(R (R Z1733 u33 33) u50 50),Z6230,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7262,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3536⟩,⟨⟨Z883,Z5499,Z883,Z883⟩,⟨(R u54 Z1934 54),(R (R Z6477 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7401,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3816⟩,⟨⟨(R u96 Z1236 96),Z5728,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u121 121),(R (R Z6947 u21 21) u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7546,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4773⟩⟩,⟨⟨⟨Z383,Z5152,Z383,Z383⟩,⟨(R u96 Z1557 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z7154,Z2332,Z2332⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z668 u69 69),Z5370,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u3 Z1783 3),(R Z6288 u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2551 113),(R Z7303 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5557,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1996,(R Z6532 u89 89),Z1996,Z1996⟩,⟨Z2821,(R (R Z7433 u21 21) u85 85),Z2821,Z2821⟩,Z3858⟩,⟨⟨Z1327,Z5760,Z1327,Z1327⟩,⟨Z2165,Z7049,Z2165,Z2165⟩,⟨Z3056,(R (R Z7643 u21 21) u85 85),Z3056,Z3056⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5189,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1602 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R Z7185 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3394⟩,⟨⟨(R Z720 u110 110),Z5417,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1850,Z6342,Z1850,Z1850⟩,⟨Z2668,(R (R (R Z7336 u21 21) u75 75) u85 85),Z2668,Z2668⟩,Z3670⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),Z5624,(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z2025,Z6596,Z2025,Z2025⟩,⟨(R Z2887 u118 118),Z7459,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3876⟩,⟨⟨Z1376,Z5809,Z1376,Z1376⟩,⟨Z2204,(R Z7071 u89 89),Z2204,Z2204⟩,⟨Z3108,(R (R Z7663 u21 21) u85 85),Z3108,Z3108⟩,Z5047⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28465 ok28465)
