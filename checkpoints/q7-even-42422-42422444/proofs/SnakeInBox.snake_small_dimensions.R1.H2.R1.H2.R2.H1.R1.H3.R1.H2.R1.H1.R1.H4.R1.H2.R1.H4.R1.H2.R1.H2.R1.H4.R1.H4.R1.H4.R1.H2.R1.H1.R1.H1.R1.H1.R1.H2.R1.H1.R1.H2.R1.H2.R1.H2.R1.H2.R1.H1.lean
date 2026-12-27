import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s40642 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3408225) (lf 9224480000436622770190) (lf 286731)) (node (lf 8560118009301034107016) (lf 7896161310237346398232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59929625468997) (lf 9150548930943806783542) (lf 59929625468997) (lf 59929625468997)) (node (lf 1153054011328954544) (lf 91270270189606) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 112711552835717) (lf 1080943082922598416) (lf 1125990074983677974) (lf 112711552835717)) (node (lf 16308986003) (lf 8855419025868775440412) (lf 16308986003) (lf 16308986003)) (node (lf 16376332501) (lf 9150666036628746534988) (lf 16376332501) (lf 16376332501)) (node (lf 136905641238713) (lf 1157562559563251828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 1135006070465789987) (lf 9003056033251550101540) (lf 13745439023113)) (node (lf 4094124077) (lf 7379517376979811090472) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 747686057956655112) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 1125974681821478920) (lf 2105585) (lf 2105585))) (node (node (lf 1315075283132653602) (lf 7895891089861657165840) (lf 1107994367904022598) (lf 1315075283132653602)) (node (lf 178126521434181) (lf 9371783754641110941742) (lf 178126521434181) (lf 178126521434181)) (node (lf 15638257831) (lf 1157562552718147598) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 9076842996352382992396) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 90167201529876) (lf 11208351879)) (node (lf 11879686285) (lf 7379409283991684235292) (lf 11879686285) (lf 11879686285)) (node (lf 5302214671) (lf 9298086856935755857978) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028053) (lf 108862456250436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43433863667727) (lf 954848888546943004) (lf 909835981346619414) (lf 43433863667727)) (node (lf 134702591025317) (lf 6862972508620426952734) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254830153943) (lf 9150666037728258162766) (lf 135254830153943) (lf 135254830153943)) (node (lf 13946297033705294348346) (lf 9224011622776840503304) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 6107389981) (lf 954873077803057187) (lf 7453376409769309945894) (lf 6107389981)) (node (lf 12684992669) (lf 9298059825442386935848) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1157562552315494408) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 909804095509004300) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 7822203192758487072784) (lf 9076897090125446414440) (lf 1368103)) (node (lf 8486466157489772093634) (lf 9298086850338686091310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 17247862804) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 78069889155086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261111941) (lf 3309943) (lf 134148203773972) (lf 110512261111941)) (node (lf 11745419407) (lf 9371720694350722990108) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 9298077857433082495048) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511223) (lf 1157536168196784198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837191354318991) (lf 963857187447529502) (lf 135247849947158) (lf 927837191354318991)) (node (lf 3825655861) (lf 7822257243650597011486) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 8855419057754612645974) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 6125057697579801018376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120957017759884) (lf 981897981551394894) (lf 9224471006431507546150) (lf 120957017759884)) (node (lf 17114325179) (lf 8855419032465845207080) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 1157552656979132428) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 7453223273088327909388) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981531652230) (lf 9371900831738748370960) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 9371765743541136310324) (lf 128107668906183) (lf 128107668906183)) (node (lf 876619) (lf 108862456250390) (lf 876619) (lf 876619)) (node (lf 3227973) (lf 9224110705267177717774) (lf 3227973) (lf 3227973)))) (node (node (node (lf 614411) (lf 3473789) (lf 1108013059601661972) (lf 614411)) (node (lf 11879702673) (lf 9150422815860589019164) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 9298239987019668127816) (lf 16174948497) (lf 16174948497)) (node (lf 140204310323383) (lf 141300801044554) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004497941) (lf 1080958476085461027) (lf 90167201792036) (lf 29139004497941)) (node (lf 16711622837) (lf 8043735266125826129950) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051466) (lf 9372081028500401651824) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 8523800639) (lf 1098953083654275080) (lf 8523800639) (lf 8523800639))) (node (node (lf 122058542678175) (lf 1080983770423492698) (lf 1126027458379579460) (lf 122058542678175)) (node (lf 1548473) (lf 9371864818334892130348) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 1157516373229092878) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 1098955282677530636) (lf 3277083) (lf 3277083))) (node (node (lf 92919941079177) (lf 7822176175558769311768) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519692063703115) (lf 9372026952319524274228) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8523751471) (lf 747687708901818404) (lf 8523751471) (lf 8523751471)) (node (lf 3260747) (lf 9002902898769591320590) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 108856348950548) (lf 1597573)) (node (lf 1425580) (lf 9371909843336049639448) (lf 1425580) (lf 1425580)) (node (lf 121509793849485) (lf 9298140897932261146678) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846348531) (lf 909818394999078950) (lf 16846348531) (lf 16846348531))) (node (node (lf 918828891648401540) (lf 711652306357305368) (lf 1044926379994693654) (lf 918828891648401540)) (node (lf 133053390684306) (lf 9372026939125384740892) (lf 133053390684306) (lf 133053390684306)) (node (lf 7986683991) (lf 9372062994310682837068) (lf 7986683991) (lf 7986683991)) (node (lf 9445854496202495295672) (lf 630578719186059272) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107194376) (lf 981884780365135907) (lf 1107975676206350372) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 8855256902879259574312) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1157533965012746248) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 639588117464072204) (lf 3219847) (lf 3219847))) (node (node (lf 95119098552453) (lf 7822122127965194256400) (lf 9224480031222948347974) (lf 95119098552453)) (node (lf 1468220762757857351) (lf 9371846805035894243374) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1108013067185733798) (lf 91270269943828) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3424553) (lf 78066802130958) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3285391) (lf 91264028819476) (lf 1122313)) (node (lf 97318390243469) (lf 8043492070646436053020) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 8043744288718243676218) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461525) (lf 127554154201156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961593105864873598986) (lf 1080949679992365084) (lf 1107994367903711254) (lf 9961593105864873598986)) (node (lf 34638307581975) (lf 7379508364282998194206) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 9372081009808703979598) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 891787497707831304) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270046982769180682) (lf 1080973869248479267) (lf 9076689888258703278118) (lf 1270046982769180682)) (node (lf 4228341807) (lf 9371864816135868874792) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 141296639590412) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1107962482066096140) (lf 3211529) (lf 3211529))) (node (node (lf 1324087980348203042) (lf 7896026197850478526480) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8486466157489704943750) (lf 9371900848231422787630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 141303619682324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 78072573509646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 1044943972181000212) (lf 110512261243017)) (node (lf 3288719405) (lf 8043591149838238384156) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 9371873840927309676616) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923153974) (lf 141300532609094) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 82208726765350394861289480) (lf 1116979577059827742) (lf 1126035154961088534) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 9150422816960100646942) (lf 3825639465) (lf 3825639465)) (node (lf 9150562459341049888920) (lf 9150666042126304673878) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792886373586534460) (lf 8560027915313891016712) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 981901273039798307) (lf 108858899480644) (lf 1302559)) (node (lf 12819226783) (lf 9150666016837537234984) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 1107974028415385612) (lf 1827025) (lf 1827025)) (node (lf 3326229) (lf 9224110704167666089996) (lf 3326229) (lf 3326229))) (node (node (lf 57727649128487) (lf 9372080975723843518480) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874766045382) (lf 7822338320538517733428) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 68726792478765) (lf 141300800765974) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162439) (lf 9002758783581515202574) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42333143932939) (lf 3383707) (lf 137447141638164) (lf 42333143932939)) (node (lf 16174686381) (lf 7822320292945868685340) (lf 16174686381) (lf 16174686381)) (node (lf 22683533398) (lf 7822347340931912024140) (lf 22683533398) (lf 22683533398)) (node (lf 9372063017957968232630) (lf 1126010968322555978) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1243039678521868309) (lf 963865983540641827) (lf 7453376408669798318116) (lf 1243039678521868309)) (node (lf 9150418326558640242840) (lf 9371909846634584522782) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 137453719216330) (lf 10805583894) (lf 137453719216330) (lf 137453719216330)) (node (lf 1153061709118619838) (lf 891787500258377736) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 270367) (lf 1144034160575987747) (lf 1126034055449444420) (lf 270367)) (node (lf 1515697) (lf 8855392013067104190508) (lf 1515697) (lf 1515697)) (node (lf 1990885) (lf 1157533965415399438) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077))) (node (node (lf 101716168335497) (lf 7379508360984463310872) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519692063694858) (lf 8855337975369133785142) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8523472943) (lf 141298250580004) (lf 8523472943) (lf 8523472943)) (node (lf 3457357) (lf 909805197302775822) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 106662426886276) (lf 3228003) (lf 134148203397140) (lf 106662426886276)) (node (lf 33538124849165) (lf 9372062965723380514840) (lf 33538124849165) (lf 33538124849165)) (node (lf 120960038027404) (lf 9372080996614564446262) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867093) (lf 91270270517286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 981868287690563608) (lf 1125991174495322134) (lf 1171471)) (node (lf 11363464596172608667668) (lf 6715371534432717832222) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7986667591) (lf 8043744299713359953998) (lf 7986667591) (lf 7986667591)) (node (lf 69827377979451) (lf 6051171642093026263048) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118759605141657) (lf 1144014369366392867) (lf 9224480012531250675748) (lf 118759605141657)) (node (lf 8389107741) (lf 8043618178033072422952) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1157552656710696968) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 639588120148426764) (lf 3285391) (lf 3285391))) (node (node (lf 125905424130181) (lf 7379409277394614468624) (lf 9224416983027188301898) (lf 125905424130181)) (node (lf 118211393167559) (lf 9150503890549486485550) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 108862456250388) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 891790796242714638) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 91266713174036) (lf 40134926082057)) (node (lf 3288719399) (lf 9371657643955939688476) (lf 3288719399) (lf 3288719399)) (node (lf 122609439694991) (lf 8855419042361449857082) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618513108) (lf 134151224066116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938927759) (lf 774706000279396382) (lf 1098989367538040854) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 7379517371482252951582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 8855419056655101018196) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513274) (lf 1107960283042840584) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1286173) (lf 963882476215304227) (lf 9002920926362240368678) (lf 1286173)) (node (lf 4228309023) (lf 8855392010868080934952) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 747686058225090572) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 76970377527308) (lf 3211535) (lf 3211535))) (node (node (lf 127005875314855) (lf 8043618164838932889616) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 9371909855430677545006) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 141304022384660) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408193) (lf 6125057700878335901710) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379454317793297612932) (lf 3162491) (lf 1126008766681628692) (lf 7379454317793297612932)) (node (lf 3288703017) (lf 8043600157037493141532) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 8855401035659521736776) (lf 14027448525) (lf 14027448525)) (node (lf 136905775538391) (lf 1157560357452955718) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849055752) (lf 963862685005709347) (lf 8560036937906308562980) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 8255168603) (lf 9150666044325327929434) (lf 8255168603) (lf 8255168603)) (node (lf 9445872513900345000124) (lf 9224110701968642834440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4228112399) (lf 1135023662652096547) (lf 1044946171204288580) (lf 4228112399)) (node (lf 516153) (lf 9372080988917983051816) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 88520215658510) (lf 1810641) (lf 1810641)) (node (lf 3326231) (lf 747674511205515276) (lf 3326231) (lf 3326231))) (node (node (lf 57727112224777) (lf 8043483061248158040088) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 9298113875234985246772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 17247862806) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 1044913185855406094) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217805837) (lf 107212987195422) (lf 747687700647411734) (lf 42334217805837)) (node (lf 12550856885) (lf 8043699236229295472668) (lf 12550856885) (lf 12550856885)) (node (lf 7852433477) (lf 8043735291414593568844) (lf 7852433477) (lf 7852433477)) (node (lf 2039929) (lf 1157560359734657128) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 1135002771930857507) (lf 9076689887159191650340) (lf 47830836387863)) (node (lf 16845873339) (lf 9371927861033094037534) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 725156514947497992) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 909801898767892488) (lf 2105473) (lf 2105473))) (node (node (lf 1319071) (lf 1144046255204073507) (lf 9002920943954426413126) (lf 1319071)) (node (lf 2105521) (lf 9150666019036560490540) (lf 2105521) (lf 2105521)) (node (lf 1990851) (lf 1157552657113350158) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9224263826554996965388) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289445) (lf 9371765728147973521432) (lf 128104984289445) (lf 128104984289445)) (node (lf 119860593516738) (lf 7896134305132256542774) (lf 119860593516738) (lf 119860593516738)) (node (lf 1648386739964330030) (lf 1157552658589745188) (lf 1648386739964330030) (lf 1648386739964330030)) (node (lf 3195219) (lf 1044913186124136462) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 90169349832837) (lf 3178857) (lf 90164517175316) (lf 90169349832837)) (node (lf 11068532865974057410572) (lf 6420178592157042720796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465223) (lf 8043699252721969889338) (lf 5436465223) (lf 5436465223)) (node (lf 1675405039931916340) (lf 1107976778603741222) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25840603766799) (lf 711654505380560924) (lf 7248314390) (lf 25840603766799)) (node (lf 16443187381) (lf 7895963155152276619294) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 9371909873022863589454) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243630683) (lf 8559928836122088685576) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 3959676957) (lf 1080966172666970147) (lf 91266713419814) (lf 3959676957)) (node (lf 16980091067) (lf 7822320299542938452008) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 1157559253780561928) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 738667307118788620) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631073957) (lf 7379454313390888255504) (lf 9076897073632771997770) (lf 1026919682631073957)) (node (lf 118210990497927) (lf 7896134300734210031662) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621357445551554600) (lf 127552006717460) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457327) (lf 1098956382188765198) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499207) (lf 3309941) (lf 108856349327380) (lf 110510650499207)) (node (lf 11142112670088899641358) (lf 8043537106642709839900) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 936862535504150670) (lf 9150666026733141884986) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298262528114529304756) (lf 137449758998596) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198828687) (lf 878304192522305566) (lf 1099005860212703254) (lf 113811198828687)) (node (lf 16577454263) (lf 9371765731446508404766) (lf 16577454263) (lf 16577454263)) (node (lf 14564384969) (lf 9298239993616737894484) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 909801896485765128) (lf 2072701) (lf 2072701))) (node (node (lf 4093878285) (lf 1135019264605519907) (lf 9003056034351061729318) (lf 4093878285)) (node (lf 8523341855) (lf 8855401018067335692328) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 891801246301208588) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 76973061881868) (lf 3408145) (lf 3408145))) (node (node (lf 819750800968704134) (lf 9150485859658302554128) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166948361) (lf 9372026949020989390894) (lf 48933166948361) (lf 48933166948361)) (node (lf 893035) (lf 91270269943830) (lf 893035) (lf 893035)) (node (lf 3522881) (lf 8560027918612425900046) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 3277179) (lf 1107996566926999572) (lf 106507)) (node (lf 7583703081) (lf 7822257242551085383708) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 8855419050058031251528) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440055) (lf 1157562556476244038) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 6493974569610265067656) (lf 918828887084204067) (lf 9224119724561060380708) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 9371864810638310735902) (lf 12416639129) (lf 12416639129)) (node (lf 1007707) (lf 9372063002007264231514) (lf 1007707) (lf 1007707)) (node (lf 8523833463) (lf 891787497708224520) (lf 8523833463) (lf 8523833463))) (node (node (lf 52231030431767) (lf 1080981565829988387) (lf 1126010965704917060) (lf 52231030431767)) (node (lf 1564857) (lf 7600977387255553949740) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 738678859104550926) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 891789696731480076) (lf 3490073) (lf 3490073))) (node (node (lf 89464347826477860678582280) (lf 7822131139562495524888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829979623499) (lf 9150566944242804670516) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429734148749316948012) (lf 141303753916438) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3539273) (lf 1125977980356034574) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95117487743109) (lf 783705503086960656) (lf 1044925280483049494) (lf 95117487743109)) (node (lf 16308936851) (lf 7896161312436369653788) (lf 16308936851) (lf 16308936851)) (node (lf 102762974726248130400518164) (lf 8855401037858544992332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 141303753916524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252047977422454807) (lf 963869282075574307) (lf 9002920925262728740900) (lf 1252047977422454807)) (node (lf 16845889723) (lf 7822203205952626606120) (lf 16845889723) (lf 16845889723)) (node (lf 6241820701) (lf 88519813021704) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 1044909887589253128) (lf 1056881) (lf 1056881))) (node (node (lf 303139) (lf 1144052852273938467) (lf 9003056051943247773766) (lf 303139)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1157559254183215118) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 9076707888363561631756) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160329) (lf 7896107267041817853976) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710789) (lf 7896161326730020814902) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279994892218925104) (lf 1107975679092113444) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342675) (lf 1107963581578444814) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 17314365450) (lf 3440993) (lf 90162369576980) (lf 17314365450)) (node (lf 12550791341) (lf 9371900836136794882072) (lf 12550791341) (lf 12550791341)) (node (lf 59928551661581) (lf 9371909859828724056118) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 141298384797734) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552966797) (lf 1134986279256350736) (lf 91264028819478) (lf 112711552966797)) (node (lf 102266796671122) (lf 9150566931048665137180) (lf 102266796671122) (lf 102266796671122)) (node (lf 16376365269) (lf 9298239989218691383372) (lf 16376365269) (lf 16376365269)) (node (lf 9445854497302812360888) (lf 1126035157578367094) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301641) (lf 1144013269854748707) (lf 9076843009546522525732) (lf 31337759301641)) (node (lf 4094124061) (lf 7600878305864728363048) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 88519813398536) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 639588114242846732) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681179164706) (lf 5829873768000938803216) (lf 1126008766681940038) (lf 1315079681179164706)) (node (lf 178126521466949) (lf 7600959373956556062766) (lf 178126521466949) (lf 178126521466949)) (node (lf 16577781959) (lf 10804707348) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1098955282677858316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 1098968476816801812) (lf 13355835527)) (node (lf 12684992677) (lf 7600770212876601507868) (lf 12684992677) (lf 12684992677)) (node (lf 6375989319) (lf 9371873833230728282170) (lf 6375989319) (lf 6375989319)) (node (lf 139104933028021) (lf 141300532297796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9961448981879765196810) (lf 963856087935901724) (lf 1044943972181000214) (lf 9961448981879765196810)) (node (lf 1098981675520925860) (lf 7822203200455068467230) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254427492550) (lf 9298239990318203011150) (lf 135254427492550) (lf 135254427492550)) (node (lf 13946306040904549089338) (lf 74768267247624) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 3959676939) (lf 963880277192015907) (lf 8560181054193896308774) (lf 3959676939)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 725157614727577612) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1044912086343385100) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012546469922) (lf 7379508356586416799760) (lf 1126035154961088620) (lf 10846928735012546469922)) (node (lf 7896134315035445444742) (lf 9371873826633658515502) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 134148203487252) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 891790796242731022) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 135247849619476) (lf 92919001391241)) (node (lf 12819226767) (lf 6862972507520915324956) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 9371864833728054919240) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 1044943976006484038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354310790) (lf 981871586225446942) (lf 137447141638166) (lf 927837191354310790)) (node (lf 3825655849) (lf 7896044219945569435678) (lf 3825655849) (lf 3825655849)) (node (lf 16711885001) (lf 9150566962934502342742) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366077) (lf 738665110243147784) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120958896832669) (lf 1080977167783411747) (lf 9224480013630762303526) (lf 120958896832669)) (node (lf 12819292335) (lf 9150566937645734903848) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 141296640294924) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178773) (lf 8560027917512914272268) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 8043744265628499492880) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 7822257255745224917044) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255266891) (lf 108860308766742) (lf 8255266891) (lf 8255266891)) (node (lf 3260741) (lf 747675608032788494) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155085) (lf 3506557) (lf 1126027458379579412) (lf 1155085)) (node (lf 16174686383) (lf 9297996768450533867548) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596500) (lf 9372026963314640552008) (lf 185823505596500) (lf 185823505596500)) (node (lf 140204310192311) (lf 1157559258209747018) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 1135001672419213347) (lf 1098968476817063972) (lf 46731190542357)) (node (lf 12416524441) (lf 9371900839435329765406) (lf 12416524441) (lf 12416524441)) (node (lf 122060556427466) (lf 9372081032898448162936) (lf 122060556427466) (lf 122060556427466)) (node (lf 115457138711704186634616894) (lf 1107960283043233800) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609742) (lf 1117012562409111587) (lf 134148204101700) (lf 999903581619609742)) (node (lf 1548465) (lf 7896134299634698403884) (lf 1548465) (lf 1548465)) (node (lf 876579) (lf 88520216051726) (lf 876579) (lf 876579)) (node (lf 3293467) (lf 1107962482066489356) (lf 3293467) (lf 3293467))) (node (node (lf 128104447402149) (lf 7895963151853741735960) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175256455500821782538) (lf 8043618185729653817398) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7583948847) (lf 747687706754334756) (lf 7583948847) (lf 7583948847)) (node (lf 3293515) (lf 9076689875064563744782) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 111055640641556) (lf 1204359)) (node (lf 1523884) (lf 8855419023669752184856) (lf 1523884) (lf 1523884)) (node (lf 120960239378634) (lf 9150666024534118629430) (lf 120960239378634) (lf 120960239378634)) (node (lf 2023667) (lf 1157536166049300518) (lf 2023667) (lf 2023667))) (node (node (lf 918828892453732493) (lf 900803493189935128) (lf 91266713174038) (lf 918828892453732493)) (node (lf 133053390700690) (lf 9372062967922403770396) (lf 133053390700690) (lf 133053390700690)) (node (lf 5973401623) (lf 9372081008709192351820) (lf 5973401623) (lf 5973401623)) (node (lf 2056315) (lf 630578721870413832) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007049) (lf 981891933365026870) (lf 1125990074984267812) (lf 119309428007049)) (node (lf 8389107765) (lf 9150404808059149271080) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 909815644542287880) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 7305550241306580729868) (lf 3227907) (lf 3227907))) (node (node (lf 125905692598437) (lf 8043483056850111528976) (lf 1044946171472969802) (lf 125905692598437)) (node (lf 179225630408775) (lf 7600977388355065577518) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908841) (lf 141298384551956) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 738668406630416398) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 891803990382395412) (lf 22541666230281)) (node (lf 103915460010125) (lf 8855148809891132719132) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 8855401027962940342330) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461493) (lf 141302814277700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87420906365063) (lf 1134992876326117404) (lf 1126008766681628694) (lf 87420906365063)) (node (lf 65424633159703) (lf 7822230222052832739358) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 8855401042256591503444) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857147) (lf 909801896485748744) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1270064574955225098) (lf 1117002666804314147) (lf 9224263840848648126502) (lf 1270064574955225098)) (node (lf 4228341791) (lf 7896134297435675148328) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 738678858970333196) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 1125976880844013580) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 9150404794865009737744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 8043744282121173909550) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 135250735710228) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391803) (lf 1098956382188781582) (lf 3391803) (lf 3391803)))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 108858899480596) (lf 6198790635083801870468)) (node (lf 3288719401) (lf 9297969746852769595420) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 8855392028460266979400) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 1098987171535028294) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907356971112272592904) (lf 1134993975837745182) (lf 747687702660694052) (lf 82209907356971112272592904)) (node (lf 3825639449) (lf 9297996769550045495326) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 9372026971011221946454) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 738665112927502344) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2080563215) (lf 981901280086278228) (lf 1098987168514752580) (lf 2080563215)) (node (lf 17114325167) (lf 9298239969427482083368) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 1157560353560641548) (lf 2105567) (lf 2105567)) (node (lf 3211543) (lf 747674508521160716) (lf 3211543) (lf 3211543))) (node (node (lf 57727112241161) (lf 5829873772398985314328) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211819656) (lf 8855355988668131672116) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 59930564993069) (lf 127554154201110) (lf 59930564993069) (lf 59930564993069)) (node (lf 3211591) (lf 9224119712466432475150) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740957921293) (lf 3506559) (lf 1108019656671526932) (lf 24740957921293)) (node (lf 11879653521) (lf 8043681221830785957916) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 8855365009061525962828) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 1157562556744679498) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243039680132481045) (lf 981880382318559267) (lf 8560181053094384680996) (lf 1243039680132481045)) (node (lf 1531963) (lf 8855419026968287068190) (lf 1531963) (lf 1531963)) (node (lf 137453853434058) (lf 141300800765985) (lf 137453853434058) (lf 137453853434058)) (node (lf 9445881521099733975230) (lf 9076689871766028861448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270365) (lf 1144034165206794330) (lf 1126035154961088580) (lf 270365)) (node (lf 1515681) (lf 9371900847131911159852) (lf 1515681) (lf 1515681)) (node (lf 1876163) (lf 909815644944941070) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 891789699281633292) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160359) (lf 7822230218754297856024) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 9150485880549023481910) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740367212622) (lf 891802896977936420) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 3490125) (lf 9002920913168100835342) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 9463472261) (lf 3260771) (lf 135247849242644) (lf 9463472261)) (node (lf 59927477723173) (lf 9372080980121890029592) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960239378572) (lf 8043681238323460374586) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727597867061) (lf 141298385125414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17043571204107) (lf 981891931351760920) (lf 108856349327382) (lf 17043571204107)) (node (lf 11363716799950966136868) (lf 6862945487022662680606) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5839052823) (lf 8855401038958056620110) (lf 5839052823) (lf 5839052823)) (node (lf 68727732002907) (lf 639585918440816648) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 972878685320454280) (lf 954865381221548067) (lf 891803990382641190) (lf 972878685320454280)) (node (lf 12685107381) (lf 8855274917277769089064) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 88519813726216) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 9002650696090946486284) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 7895918111459421437968) (lf 1098989367538319434) (lf 99517413499013)) (node (lf 127007486189767) (lf 9298077843139431333934) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 141300800765972) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506477) (lf 909805195020632078) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188972293469110281) (lf 3482023) (lf 1098969576328445972) (lf 1188972293469110281)) (node (lf 4228243495) (lf 6862945485923151052828) (lf 4228243495) (lf 4228243495)) (node (lf 122609439662223) (lf 9150566947541339553850) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298276040563618513076) (lf 141303619682372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113811198713999) (lf 783713199668355102) (lf 1107996566926999574) (lf 113811198713999)) (node (lf 12416639143) (lf 7896026205547059920926) (lf 12416639143) (lf 12416639143)) (node (lf 5973286937) (lf 9298140914424935563348) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 1125974681820758024) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1946329101) (lf 981896874993221667) (lf 9076707902657212792870) (lf 1946329101)) (node (lf 8523341879) (lf 9150539916047970631720) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 747674512614801420) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 891789696731103244) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 9371927869829187059758) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150634525732254580904) (lf 90170758299670) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 738668408778031118) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793767399558) (lf 3187075) (lf 1044946171204288532) (lf 7379454317793767399558)) (node (lf 3288702993) (lf 9371765730346996776988) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 9150548940839411433544) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672231) (lf 1126008766681628705) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 79724190736521) (lf 981877083783626787) (lf 747687705345048612) (lf 79724190736521)) (node (lf 8120639513) (lf 9150485867354883948574) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 9298239996915272777818) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 747672309497905160) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6375596047) (lf 1144030862041055267) (lf 111057922768964) (lf 6375596047)) (node (lf 516145) (lf 7822230229749414133804) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 88520215674894) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 9002758782482003574796) (lf 3408153) (lf 3408153))) (node (node (lf 89462576903014139050622984) (lf 6198817661073102192664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1044953874766045320) (lf 9371900851529957670964) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68726792233005) (lf 134151224066070) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342663) (lf 78072573886478) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887652997286160605194) (lf 702640709056036880) (lf 90164517175318) (lf 9887652997286160605194)) (node (lf 12282405011) (lf 9298077833243826683932) (lf 12282405011) (lf 12282405011)) (node (lf 5704818709) (lf 8855392030659290234956) (lf 5704818709) (lf 5704818709)) (node (lf 66528440393833) (lf 1126027460996972648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 1144009971319816227) (lf 9224263839749136498724) (lf 47832447000599)) (node (lf 16845873339) (lf 9372026940224896368670) (lf 16845873339) (lf 16845873339)) (node (lf 6241869853) (lf 725157614459142152) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 9002920909869565952008) (lf 1056895) (lf 1056895))) (node (node (lf 1319069) (lf 1144046259834699888) (lf 9076707920249398837318) (lf 1319069)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 133056343867586) (lf 88520216379406) (lf 133056343867586) (lf 133056343867586)) (node (lf 3260709) (lf 8560199054298754662412) (lf 3260709) (lf 3260709))) (node (node (lf 101716168319113) (lf 7379535382582227583000) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 8855364996966898057270) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 90170758889508) (lf 7584194665) (lf 7584194665)) (node (lf 3227987) (lf 9003056021156922195982) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 9597689991) (lf 3211625) (lf 891802890870751252) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 6641539521041959993372) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5302214727) (lf 9298077849736501100602) (lf 5302214727) (lf 5302214727)) (node (lf 1675407238955171892) (lf 1157560355305472038) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43432789811215) (lf 878288799225069596) (lf 134148203773974) (lf 43432789811215)) (node (lf 12685058213) (lf 8043537107742221467678) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415303) (lf 8855419053356566134862) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243630651) (lf 639585921125171208) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 6107160605) (lf 1135009369000722467) (lf 1098969576328691750) (lf 6107160605)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 1107974028146950152) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 747674506507747340) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102788) (lf 7822176171160722800656) (lf 9224471026222716846154) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 8043708253324154880046) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598065704) (lf 141302814277652) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506479) (lf 1107963581577723918) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110512261111943) (lf 3211639) (lf 111055641018388) (lf 110512261111943)) (node (lf 11879702695) (lf 9371702679952213475356) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378728590) (lf 9372026955618059157562) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298276040562678857908) (lf 141304022384708) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 783713206245908614) (lf 900806791724818462) (lf 1108013059601661974) (lf 783713206245908614)) (node (lf 16577388711) (lf 7379535385880762466334) (lf 16577388711) (lf 16577388711)) (node (lf 16711885015) (lf 9372026969911710318676) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 1044909887320145928) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6241361933) (lf 954876376337989667) (lf 1098969576329019430) (lf 6241361933)) (node (lf 12819325111) (lf 9150548923247225389096) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 909815644810723340) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 1098955282677153804) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531660455) (lf 9298077826646756917264) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 9372062977818008420398) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255283307) (lf 141298384551958) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 738668411462385678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3309947) (lf 1126010965704917012) (lf 5033271307)) (node (lf 7583703057) (lf 7896044218846057807900) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 9150566955237920948296) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 1044946175029739594) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850316) (lf 954857684640038947) (lf 891802890871013412) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 7896134291938117009438) (lf 16711622839) (lf 16711622839)) (node (lf 8255135819) (lf 9372081016405773746266) (lf 8255135819) (lf 8255135819)) (node (lf 8523833439) (lf 909801896486141960) (lf 8523833439) (lf 8523833439))) (node (node (lf 86441664369572614550765582) (lf 1117010363385823267) (lf 127550597431364) (lf 86441664369572614550765582)) (node (lf 1564849) (lf 8043699245025388494892) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 738668412871671822) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 909804095509397516) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678565896) (lf 8043492068447412797464) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50032947060747) (lf 9298140896832749518900) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788191944845393964) (lf 137449758998550) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3162443) (lf 7453376396575170412558) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95118293082253) (lf 927820693310300176) (lf 90167201529878) (lf 95118293082253)) (node (lf 12550856851) (lf 8043735265026314502172) (lf 12550856851) (lf 12550856851)) (node (lf 134155184308437) (lf 9298122895628379537484) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775554793) (lf 137449758998636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252047979033067543) (lf 981883680853491747) (lf 9076707901557701165092) (lf 1252047979033067543)) (node (lf 2056379) (lf 7895990182247599030312) (lf 2056379) (lf 2056379)) (node (lf 8389369933) (lf 141296371154952) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 9076842994153359736840) (lf 2105599) (lf 2105599))) (node (node (lf 319523) (lf 5829855753602429288464) (lf 9076843028238220197958) (lf 319523)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155989721252) (lf 1107974028549603342) (lf 134155989721252) (lf 134155989721252)) (node (lf 3211559) (lf 9224281840953506480140) (lf 3211559) (lf 3211559))) (node (node (lf 6789194545579406164104) (lf 7822338305145354944536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663492304) (lf 1157560355171254308) (lf 140753663492304) (lf 140753663492304)) (node (lf 3391829) (lf 1125977980356362254) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 91262015422484) (lf 1106053)) (node (lf 12483674284) (lf 8043744270026546003992) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114947084) (lf 8855419040162426601526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846332147) (lf 891803996489564198) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523460) (lf 1143993478645309456) (lf 891803990382395414) (lf 774704907479523460)) (node (lf 133053390700724) (lf 9298140883638609985564) (lf 133053390700724) (lf 133053390700724)) (node (lf 134155184308437) (lf 9372026965513663807564) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302812229816) (lf 1157562559697469558) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107210772) (lf 954863182198259747) (lf 9224416962136467374116) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 7896026211044618059816) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 141296371531784) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075))) (node (node (lf 1315079681447600162) (lf 6862891436130552741904) (lf 9076897071433748742214) (lf 1315079681447600162)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 90170758299668) (lf 16577781927) (lf 16577781927)) (node (lf 3375401) (lf 1107962482066817036) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3211631) (lf 1107975676205760532) (lf 13356032135)) (node (lf 11611185293) (lf 7822131141761518780444) (lf 11611185293) (lf 11611185293)) (node (lf 52232104501263) (lf 7896161328929044070458) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641205973) (lf 111061479538756) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9961593097067841052682) (lf 981870486713819164) (lf 108858899480598) (lf 9961593097067841052682)) (node (lf 1499191) (lf 8043564129339985739806) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101254) (lf 9372026966613175435342) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 738665108095533064) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 6107160587) (lf 981894675969933347) (lf 891803992932794406) (lf 6107160587)) (node (lf 16980091037) (lf 8855355982071061905448) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 88520081440780) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 76973061865484) (lf 3383707) (lf 3383707))) (node (node (lf 1324083581899038754) (lf 7822230214356251344912) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8486430125394151096454) (lf 8855392014166615818286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 134151224066068) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 909805195020648462) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 137447141310484) (lf 110511187435657)) (node (lf 855780697969049742) (lf 7379481341585722294300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 8855365006862502707272) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 1157552660871446598) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 981891931754414110) (lf 1108019656671526934) (lf 1187857)) (node (lf 3825655833) (lf 8043618172535514284062) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 9298140915524447191126) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 7305649318299359805448) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224588) (lf 1144027563506122787) (lf 909835981346619460) (lf 990895282853224588)) (node (lf 12819292319) (lf 9298140890235679752232) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1098966829160628236) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 738667311950757900) (lf 3277077) (lf 3277077))) (node (node (lf 22542605918217) (lf 9372026932528314974224) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 8043618184630142189620) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 141300532297750) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 7453232281387094294542) (lf 3293509) (lf 3293509)))) (node (node (node (lf 15944059559947) (lf 3539325) (lf 134148204101652) (lf 15944059559947)) (node (lf 11879686313) (lf 9371783744745506291740) (lf 11879686313) (lf 11879686313)) (node (lf 22683500628) (lf 9372062992111659581512) (lf 22683500628) (lf 22683500628)) (node (lf 9372063017957968363734) (lf 1107996569813041226) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46732801155093) (lf 918829986595848227) (lf 1107975676206022692) (lf 46732801155093)) (node (lf 16711622825) (lf 8043744273325080887326) (lf 16711622825) (lf 16711622825)) (node (lf 137453853442267) (lf 88519813898248) (lf 137453853442267) (lf 137453853442267)) (node (lf 140204578889919) (lf 1125974681821151240) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 999903581619609742) (lf 1135026961187029027) (lf 137447141638212) (lf 999903581619609742)) (node (lf 1548449) (lf 9371873825534146887724) (lf 1548449) (lf 1548449)) (node (lf 23757406242) (lf 141296774184974) (lf 23757406242) (lf 23757406242)) (node (lf 3391773) (lf 1125976880844406796) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824393) (lf 7379481339386699038744) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328513094859710474) (lf 9297996782744185028662) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8523702351) (lf 1157516374705487908) (lf 8523702351) (lf 8523702351)) (node (lf 3342667) (lf 9224263827654508593166) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 127550328324116) (lf 1597575)) (node (lf 1523886) (lf 9298140881439586730008) (lf 1523886) (lf 1523886)) (node (lf 114362968260748) (lf 9372026953419035902006) (lf 114362968260748) (lf 114362968260748)) (node (lf 2056435) (lf 1044926383820439590) (lf 2056435) (lf 2056435))) (node (node (lf 918828892453707908) (lf 954846689523687448) (lf 1098969576328445974) (lf 918828892453707908)) (node (lf 1482805) (lf 9372080982320913285148) (lf 1482805) (lf 1482805)) (node (lf 7986733143) (lf 8855392031758801862734) (lf 7986733143) (lf 7986733143)) (node (lf 69827377979499) (lf 639585915219591176) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 101165808427144) (lf 1116992771199516707) (lf 9076897052742051069988) (lf 101165808427144)) (node (lf 4094009373) (lf 9371765736944066543656) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1157536164036034568) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 7453124193896525578252) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 9371648630159615164432) (lf 9003056054142271029322) (lf 99517145063557)) (node (lf 179226167279687) (lf 8043699246124900122670) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 10805084180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 747675606019375118) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 909818389160312852) (lf 40133852274697)) (node (lf 846773498580074636) (lf 9150296715071022415900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 9298122885732774887482) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664330421) (lf 10805411908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387271) (lf 1144000075715076124) (lf 1044946171204288534) (lf 96216999387271)) (node (lf 11437260579666835849238) (lf 8043591150937750011934) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901717) (lf 9298122900026426048596) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 1044909887320129544) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1270064576834273290) (lf 1135017065582231587) (lf 8560199068592405823526) (lf 1270064576834273290)) (node (lf 8523341883) (lf 8855364989270316662824) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 1157515273583230988) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 738667307118805004) (lf 3178765) (lf 3178765))) (node (node (lf 96218610196615) (lf 9371765723749927010320) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 8855401021365870575662) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 135248588226580) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 1107963581577740302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 1098987168514752532) (lf 7379382255801213173892)) (node (lf 3288719377) (lf 6863008536317934354460) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 9150539933640156676168) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 1157559257941311558) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072140) (lf 1144001175226703902) (lf 7305658340891777351716) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9371783745845017919518) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 9298276023513268551766) (lf 8255152219) (lf 8255152219)) (node (lf 139105067245757) (lf 9002749773083725561864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4228112407) (lf 1080980466318344227) (lf 1107994367903711300) (lf 4228112407)) (node (lf 17114325151) (lf 9372026945722454507560) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 1125988426924900364) (lf 1826977) (lf 1826977)) (node (lf 3277079) (lf 7305658327697637818380) (lf 3277079) (lf 3277079))) (node (node (lf 26940786647049) (lf 6862891440528599253016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 9371864822732938641460) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 141302814277654) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 891790796243107854) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42333143965709) (lf 3539327) (lf 1126034055449444372) (lf 42333143965709)) (node (lf 16174686377) (lf 9371846795140289593372) (lf 16174686377) (lf 16174686377)) (node (lf 5973385285) (lf 9150512914241415659596) (lf 5973385285) (lf 5973385285)) (node (lf 9372063017957162926262) (lf 141302814310504) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1243039680132513813) (lf 1080959575597105187) (lf 891802893421166628) (lf 1243039680132513813)) (node (lf 1414197357364871227) (lf 9150566932148176764958) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1810525) (lf 141302814277665) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 9224263824355973709832) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270361) (lf 1117024657037197347) (lf 8560199086184591867974) (lf 270361)) (node (lf 2105529) (lf 8855419034664868462636) (lf 2105529) (lf 2105529)) (node (lf 1990887) (lf 1157536164438687758) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 9002902897670079692812) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402121) (lf 9297969744653746339864) (lf 128104447402121) (lf 128104447402121)) (node (lf 113263389532354) (lf 9371846809433940754486) (lf 113263389532354) (lf 113263389532354)) (node (lf 1648386740367212590) (lf 1157536165915082788) (lf 1648386740367212590) (lf 1648386740367212590)) (node (lf 3293521) (lf 9076707889463073259534) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 11074084997) (lf 3309923) (lf 137447140933652) (lf 11074084997)) (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8855337977568157040698) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1098969579348983846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25839664226315) (lf 1134990677302861848) (lf 111055641018390) (lf 25839664226315)) (node (lf 93091568025198314593222676) (lf 7379454321087469649950) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667543) (lf 9150548944137946316878) (lf 7986667543) (lf 7986667543)) (node (lf 68727732002875) (lf 7305550239107557474312) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 972878685320454280) (lf 981886979388424227) (lf 909818389160558630) (lf 972878685320454280)) (node (lf 12685107373) (lf 9150422822457658785832) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 141296371859464) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 9224011624975863758860) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 8043492064049366286352) (lf 1107996566927278154) (lf 125906229502117)) (node (lf 113812943986823) (lf 9371864819434403758126) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621361844068098120) (lf 127550328414228) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359023) (lf 1044913185855012878) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188989886728962057) (lf 3178869) (lf 1107976775717404692) (lf 1188989886728962057)) (node (lf 3154436111) (lf 7379454319987958022172) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728646) (lf 9298140900131284402234) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9298276040563618382004) (lf 135250735710276) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113810124955783) (lf 819741997224189982) (lf 1126010965704917014) (lf 113810124955783)) (node (lf 16577405111) (lf 8043600158137004769310) (lf 16577405111) (lf 16577405111)) (node (lf 8120901657) (lf 9371927890719907987540) (lf 8120901657) (lf 8120901657)) (node (lf 1135045111048782010) (lf 738665108095549448) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 4093878293) (lf 1080976068271767587) (lf 9224281855247157641254) (lf 4093878293)) (node (lf 4228243487) (lf 9371900844932887904296) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 88520081833996) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 909804095509020684) (lf 3293455) (lf 3293455))) (node (node (lf 127005875364007) (lf 7822320286348798918672) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 9150666020136072118318) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579047833768) (lf 90168610816022) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 7305649321597894688782) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767399556) (lf 3219847) (lf 111057922768916) (lf 7379454317793767399556)) (node (lf 7583703085) (lf 7379535384781250838556) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 9298122893429356281928) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 1126008769299300422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316511015049) (lf 1116985074618007587) (lf 9002758795676143108132) (lf 97316511015049)) (node (lf 12416639157) (lf 8043699237328807100446) (lf 12416639157) (lf 12416639157)) (node (lf 8255135819) (lf 9372026973210245202010) (lf 8255135819) (lf 8255135819)) (node (lf 1153060609204125884) (lf 7453232278088559411208) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6375858207) (lf 981902372551442467) (lf 1098989367538040900) (lf 6375858207)) (node (lf 96718788214909369626001440) (lf 9371765739143089799212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 141296773808142) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 9076545758776975998988) (lf 3424537) (lf 3424537))) (node (node (lf 89464347826477860678582308) (lf 6862900447727854010392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408012) (lf 141303619682326) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3457353) (lf 1098956382189158414) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797121270329483274) (lf 711647908310794256) (lf 891802890870751254) (lf 9887797121270329483274)) (node (lf 12550840467) (lf 9371864809538799108124) (lf 12550840467) (lf 12550840467)) (node (lf 7852433429) (lf 9298113888429124780108) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950812216) (lf 1157562558757945448) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447049751) (lf 900818886352863267) (lf 8560199067492894195748) (lf 47832447049751)) (node (lf 1564859) (lf 7379481348182792060968) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1157503178686709768) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 9076707886164538376200) (lf 1056893) (lf 1056893))) (node (node (lf 1319065) (lf 1135043453861691427) (lf 9224281872839343685702) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9372080991117006307372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443580645) (lf 141296774512654) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 909804097791148044) (lf 3309861) (lf 3309861))) (node (node (lf 128105521160357) (lf 8043618169236979400728) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388921925) (lf 9150512902146787754038) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 141298250907684) (lf 7584194641) (lf 7584194641)) (node (lf 3277139) (lf 9076842997451894620174) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 11208302727) (lf 3309929) (lf 909817289648668692) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 6715326497336932417564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 7896134307331279798330) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576213) (lf 1125991177113255974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43433863553039) (lf 878304192388087836) (lf 135247849619478) (lf 43433863553039)) (node (lf 16443220149) (lf 6862963501421172195358) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568621101254) (lf 9298140911126400680014) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243499579) (lf 9002650693891923230728) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3959660555) (lf 1144016568389681187) (lf 1107976775717650470) (lf 3959660555)) (node (lf 12685058205) (lf 8043681228427855724584) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 1157560353292206088) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 76970377510924) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613892) (lf 7895963147455695224848) (lf 9224480033421971603530) (lf 1026919682362613892)) (node (lf 118211393151111) (lf 8855364992568851546158) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915945) (lf 10805411860) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 1125977980355641358) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 127550328700948) (lf 92918464454789)) (node (lf 11879702671) (lf 6862963500321660567580) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378695822) (lf 9372080998813587701818) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2023543) (lf 909835987185123398) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321764486) (lf 927828389891694622) (lf 1126027458379579414) (lf 927828394321764486)) (node (lf 1107989974287311014) (lf 7527109338470707314718) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384921) (lf 9372062998708729348180) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019293) (lf 74774038626312) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736230924) (lf 963883575726948387) (lf 1107976775717978150) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 9298122875837170237480) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 1157536164304470028) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 6125057699778824273932) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583082487942) (lf 9371864802941729341456) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485877828) (lf 9372080992216517935150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 10805084182) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 9002749776382260445198) (lf 3178821) (lf 3178821)))) (node (node (node (lf 122891) (lf 3391869) (lf 127550597431316) (lf 122891)) (node (lf 11879702701) (lf 8043618171436002656284) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 9371927884122838220872) (lf 16174948553) (lf 16174948553)) (node (lf 135805995245751) (lf 1157552661139882058) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674638256168252850312) (lf 963864884028997667) (lf 909817289648930852) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9371873817837565493278) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139083) (lf 9298276037806919712880) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523833407) (lf 1044909887320522760) (lf 8523833407) (lf 8523833407))) (node (node (lf 104464343359630) (lf 1144031961552699427) (lf 1099005860212703300) (lf 104464343359630)) (node (lf 1564833) (lf 9150503889449974857772) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 747686058359308302) (lf 2105553) (lf 2105553)) (node (lf 3195163) (lf 1044912086343778316) (lf 3195163) (lf 3195163))) (node (node (lf 97318121824421) (lf 6715371531134182948888) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829040082955) (lf 9371927873127721943092) (lf 58829040082955) (lf 58829040082955)) (node (lf 8523751531) (lf 141304022384662) (lf 8523751531) (lf 8523751531)) (node (lf 3195211) (lf 8560181040999756775438) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112710479126669) (lf 954842291477176336) (lf 1098968476816801814) (lf 112710479126669)) (node (lf 16308986039) (lf 8855392004271011168284) (lf 16308986039) (lf 16308986039)) (node (lf 14765719765) (lf 8855419052257054507084) (lf 14765719765) (lf 14765719765)) (node (lf 136905775554745) (lf 141304022384748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1252047979033116695) (lf 981891933230809140) (lf 9224281854147646013476) (lf 1252047979033116695)) (node (lf 1548349) (lf 8855220874082240544808) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 738665108095639560) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9224416946743304585224) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 7379382255796850196496) (lf 9224416980828165046342) (lf 1351717)) (node (lf 1459212463857270853) (lf 8043618181331607306286) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16577798375) (lf 1157560353694859278) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 1044912086612508684) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 8043699234030272217112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 8043744286519220420662) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663492272) (lf 1125990077601628196) (lf 140753663492272) (lf 140753663492272)) (node (lf 3318163) (lf 9076897040647423164430) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 4563582996) (lf 1204357)) (node (lf 12483674284) (lf 8855401009271242670104) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082829) (lf 9150566945342316298294) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007283) (lf 1157533967026012198) (lf 2007283) (lf 2007283))) (node (node (lf 918820095555379332) (lf 702645107102547992) (lf 909818389160312854) (lf 918820095555379332)) (node (lf 133053122248850) (lf 9371927859933582409756) (lf 133053122248850) (lf 133053122248850)) (node (lf 1761367) (lf 9298276018015710412876) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 630578715964833800) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210760) (lf 963870381587218467) (lf 1098968476817391652) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 8043600163634562908200) (lf 4094074925) (lf 4094074925)) (node (lf 14832853149) (lf 891801246032773128) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 6124958620587021942796) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 7379400270195359711248) (lf 9224471024023693590598) (lf 99517413531813)) (node (lf 47834058006599) (lf 9150485876150976970798) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 141298250317844) (lf 15503777959) (lf 15503777959)) (node (lf 3408169) (lf 1125976880844734476) (lf 3408169) (lf 3408169)))) (node (node (node (lf 891803995215036551) (lf 3244399) (lf 1125990074983677972) (lf 891803995215036551)) (node (lf 12684992653) (lf 7895918118056491204636) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 8043735281518988918842) (lf 5302181903) (lf 5302181903)) (node (lf 136905641074869) (lf 141300800766020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961593105863934074890) (lf 981891931620196380) (lf 1098987168514752534) (lf 9961593105863934074890)) (node (lf 65424767508503) (lf 6862999530218191224862) (lf 65424767508503) (lf 65424767508503)) (node (lf 135254830145734) (lf 9372062995410194464846) (lf 135254830145734) (lf 135254830145734)) (node (lf 139105067229371) (lf 74771354255368) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 6107389983) (lf 981894683016511560) (lf 9002902911963730853926) (lf 6107389983)) (node (lf 4228341815) (lf 9298077839840896450600) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 88520081457164) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 1098955282677137420) (lf 3178761) (lf 3178761))) (node (node (lf 1324087979945549858) (lf 7379517363785671557136) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8486466154191170060422) (lf 9298113871936450363438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 134149076582420) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473719) (lf 1044913185855029262) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110512261177481) (lf 3424633) (lf 909835981346619412) (lf 110512261177481)) (node (lf 1450033) (lf 7379508363183486566428) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 9150512912042392404040) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537923154006) (lf 108862456561734) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 9346855575561) (lf 1080950779503992862) (lf 1126034055449444374) (lf 9346855575561)) (node (lf 8120639543) (lf 8855274911780210950174) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 9371927891819419615318) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 7453223270889304653832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282853224588) (lf 963886874261880867) (lf 1044943972181000260) (lf 990895282853224588)) (node (lf 17114325175) (lf 9371927866530652176424) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 1157559254048997388) (lf 1827033) (lf 1827033)) (node (lf 3293461) (lf 9076536751577721241612) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 9372062961325334003728) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 7822320306140008218676) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 111061479538710) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342661) (lf 747675610717143054) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42332338626571) (lf 3359103) (lf 135247849947156) (lf 42332338626571)) (node (lf 11879686289) (lf 7527172387765978988572) (lf 11879686289) (lf 11879686289)) (node (lf 22683533396) (lf 9372081006510169096264) (lf 22683533396) (lf 22683533396)) (node (lf 9372063017957968363702) (lf 1157560357721391178) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46732801187861) (lf 927837185984806947) (lf 1125990074983940132) (lf 46732801187861)) (node (lf 16711622809) (lf 8855401012569777553438) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967399051466) (lf 10805583892) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153061709118619870) (lf 7453376393276635529224) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1318945) (lf 1135026965952036954) (lf 1108019656671526980) (lf 1318945)) (node (lf 2105533) (lf 8043735273822407524396) (lf 2105533) (lf 2105533)) (node (lf 1892581) (lf 891801246435426318) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 7453376395475658784780) (lf 3440925) (lf 3440925))) (node (node (lf 128104984289447) (lf 7822203197156533583896) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328519691929477130) (lf 7896107283534492270646) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8523702319) (lf 90170758561828) (lf 8523702319) (lf 8523702319)) (node (lf 3391821) (lf 8560199055398266290190) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 7247937556) (lf 1597587)) (node (lf 1417261) (lf 9372026936926361485336) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 9372062982216054931510) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007157) (lf 1157552658723962918) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980976582788) (lf 963853888912646168) (lf 1107976775717404694) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 6420223629252828135454) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054807) (lf 9150539936938691559502) (lf 6376054807) (lf 6376054807)) (node (lf 69827377979483) (lf 639585915353808904) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118757994471560) (lf 1135007169977434147) (lf 9224471005331995918372) (lf 118757994471560)) (node (lf 8389107757) (lf 7379535391378320605224) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1044923633363648520) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 8559928838321111941132) (lf 3260675) (lf 3260675))) (node (node (lf 125906229469349) (lf 6862900443329807499280) (lf 9076843030437243453514) (lf 125906229469349)) (node (lf 179226167328839) (lf 8855355985369596788782) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 17247535124) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 78069889138702) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 1044926379994693652) (lf 40134926016521)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 9371909862027747311674) (lf 113813078204559) (lf 113813078204559)) (node (lf 134705544077493) (lf 17247862852) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113809185431687) (lf 756691601501478942) (lf 111057922768918) (lf 113809185431687)) (node (lf 11437512784544570728486) (lf 6863008537417445982238) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973385241) (lf 9371909876321398472788) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513306) (lf 1098953083653881864) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1270064576834289674) (lf 954875276826345507) (lf 909818391442309158) (lf 1270064576834289674)) (node (lf 4228309039) (lf 9150512894450206359592) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 747674506507853836) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 747674506507763724) (lf 3326221) (lf 3326221))) (node (node (lf 127005338443943) (lf 7379535378184181071888) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 9150548926545760272430) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579048063176) (lf 141303753916436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 1125977980355657742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 1107994367903711252) (lf 7379454313395251101828)) (node (lf 7583703087) (lf 7379517370382741323804) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 8043744296414825070664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204444672243) (lf 1107994370789785670) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 82209907429036952849072136) (lf 954855485616750627) (lf 7453232293481722200100) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978123) (lf 9372062999808240975958) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 9076536749378697986056) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6375596055) (lf 1117009263874179107) (lf 1126008766681628740) (lf 6375596055)) (node (lf 516157) (lf 9372062974519473537064) (lf 516157) (lf 516157)) (node (lf 1810649) (lf 1157562552583929868) (lf 1810649) (lf 1810649)) (node (lf 3293463) (lf 7453232280287582666764) (lf 3293463) (lf 3293463))) (node (node (lf 57727649128485) (lf 7379400274593406222360) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874296258696) (lf 8855392017465150701620) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930605) (lf 10805411862) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260743) (lf 909805195021025294) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217707533) (lf 107212852977692) (lf 1126035154961088532) (lf 42334217707533)) (node (lf 16174686353) (lf 7822338307344378200092) (lf 16174686353) (lf 16174686353)) (node (lf 6241820741) (lf 9298086866831360507980) (lf 6241820741) (lf 6241820741)) (node (lf 9372058511608756486326) (lf 1157559260223012968) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650343447) (lf 1116988373152940067) (lf 9002902910864219226148) (lf 30238650343447)) (node (lf 1548475) (lf 9298140884738121613342) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 141303619682337) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 8560199052099731406856) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270353) (lf 1135039055815114787) (lf 909835983628353606) (lf 270353)) (node (lf 1450145) (lf 9298140892434703007788) (lf 1450145) (lf 1450145)) (node (lf 1892547) (lf 1044923633766301710) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 9076689873965052117004) (lf 3178789) (lf 3178789))) (node (node (lf 97318121808009) (lf 7379517368183718068248) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860459299010) (lf 9371864823832450269238) (lf 119860459299010) (lf 119860459299010)) (node (lf 1648379043382935598) (lf 1044925284308811812) (lf 1648379043382935598) (lf 1648379043382935598)) (node (lf 3162451) (lf 9224281842053018107918) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 11074117765) (lf 3342691) (lf 747687700647411732) (lf 11074117765)) (node (lf 11068316686594672459788) (lf 6346391615862070296604) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465227) (lf 9150485882748046737466) (lf 5436465227) (lf 5436465227)) (node (lf 68727329169461) (lf 1157559255793827878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43431850270731) (lf 1143997876691820568) (lf 127550328700950) (lf 43431850270731)) (node (lf 12416622757) (lf 7822176178857304195102) (lf 12416622757) (lf 12416622757)) (node (lf 65427317907479) (lf 9298122896727891165262) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727731871803) (lf 7453124191697502322696) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 2080612363) (lf 981891933633462330) (lf 1044926379994939430) (lf 2080612363)) (node (lf 12685107357) (lf 7600959370658021179432) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 1098966828892192776) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 76967290503180) (lf 3326211) (lf 3326211))) (node (node (lf 810742502202318980) (lf 6420223621556246741008) (lf 1126010965705195594) (lf 810742502202318980)) (node (lf 127008023060679) (lf 7822347324439237607470) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361844068098088) (lf 127554154201108) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440943) (lf 78072573493262) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 1125991174495322132) (lf 92918464454791)) (node (lf 4228243471) (lf 7822176177757792567324) (lf 4228243471) (lf 4228243471)) (node (lf 8191291231262545068174) (lf 9371927876426256826426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150688575524852891828) (lf 141303753916484) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113811198697607) (lf 837756396002107422) (lf 127550597431318) (lf 113811198697607)) (node (lf 12819292327) (lf 9150404802561591132190) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 9150666041026793046100) (lf 14564384981) (lf 14564384981)) (node (lf 1144052310303523002) (lf 74771354271752) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 6241361941) (lf 1117004865827602467) (lf 1044926380263669798) (lf 6241361941)) (node (lf 8523341871) (lf 8043744278822639026216) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 141296639967244) (lf 14966972575) (lf 14966972575)) (node (lf 3326223) (lf 1044912086343401484) (lf 3326223) (lf 3326223))) (node (node (lf 127005875298439) (lf 7896107262643771342864) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259986953) (lf 9298239972726016966702) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 141298250317846) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 7453223274187839537166) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3244411) (lf 1098989367538040852) (lf 1006739467)) (node (lf 3288670225) (lf 7527109337371195686940) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 9371909869724328706120) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 1126008767151816774) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316510998665) (lf 1144006672784883747) (lf 9076545771971115532324) (lf 97316510998665)) (node (lf 12416639145) (lf 9298077834343338311710) (lf 12416639145) (lf 12416639145)) (node (lf 745547) (lf 9298276025712291807322) (lf 745547) (lf 745547)) (node (lf 2089087) (lf 9002758780282980319240) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 981902379597906006) (lf 1107996566926999620) (lf 34636696838159)) (node (lf 1564861) (lf 8043618180232095678508) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 738668406630522894) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 9224119711366920847372) (lf 3473689) (lf 3473689))) (node (node (lf 89464347790445215167578120) (lf 7379409281792660979736) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 58829174317131) (lf 8855419039062914973748) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788193594314407980) (lf 135250735710230) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3490121) (lf 1107963581578117134) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9887797121271134789642) (lf 774698303698001936) (lf 909817289648668694) (lf 9887797121271134789642)) (node (lf 16308986037) (lf 9371873816738053865500) (lf 16308986037) (lf 16308986037)) (node (lf 64327135043605) (lf 9371900864724097204300) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 141303619682412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252030385236410391) (lf 954862082686615587) (lf 909817291930681380) (lf 1252030385236410391)) (node (lf 16845889723) (lf 7600842277067709333544) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 88519813005320) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 9224281838754483224584) (lf 1056889) (lf 1056889))) (node (node (lf 1319057) (lf 1144050653250650147) (lf 1044943972449714246) (lf 1319057)) (node (lf 1630403) (lf 7600869301964008489006) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1098966829294845966) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 9002920912068589207564) (lf 3326245) (lf 3326245))) (node (node (lf 128104447385737) (lf 7822320290746845429784) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162635) (lf 9371873831031705026614) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194609) (lf 1157559255659610148) (lf 7584194609) (lf 7584194609)) (node (lf 3293523) (lf 1098956382189486094) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 13355786375) (lf 3178861) (lf 1044925280483049492) (lf 13355786375)) (node (lf 11879686309) (lf 6862900449926877265948) (lf 11879686309) (lf 11879686309)) (node (lf 6375989323) (lf 8043708259921224646714) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028069) (lf 1157562554328760358) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25840603750411) (lf 918820090991108124) (lf 137447141310486) (lf 25840603750411)) (node (lf 16443154597) (lf 8043555122140730982430) (lf 16443154597) (lf 16443154597)) (node (lf 122060287959238) (lf 9371927887421373104206) (lf 122060287959238) (lf 122060287959238)) (node (lf 67627146502203) (lf 9076437670186895654920) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 6107144203) (lf 918844280247222307) (lf 1125991174495567910) (lf 6107144203)) (node (lf 16980091061) (lf 8855337967672552390696) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1125988426656464904) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 891789696731086860) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049348) (lf 7379481334988652527632) (lf 1099005860212736104) (lf 1026919682631049348)) (node (lf 127007486173319) (lf 9150512897748741242926) (lf 127007486173319) (lf 127007486173319)) (node (lf 128108608430249) (lf 8657928212) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424565) (lf 738668406630432782) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110510650499205) (lf 3277175) (lf 7248314388) (lf 110510650499205)) (node (lf 12819226791) (lf 8043555121041219354652) (lf 12819226791) (lf 12819226791)) (node (lf 999912930287337614) (lf 8855355999663247949896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69827109511255) (lf 909835985037639750) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837190414786694) (lf 954849988058570782) (lf 134148204101654) (lf 927837190414786694)) (node (lf 1515577) (lf 7600896314765679738910) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9372081013107238862932) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 1098953083653898248) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103364831715468) (lf 981897974504865827) (lf 1125991174495895590) (lf 103364831715468)) (node (lf 12819325087) (lf 9371909852132142661672) (lf 12819325087) (lf 12819325087)) (node (lf 1056857) (lf 1044923633632083980) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 738667309266403340) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981128999046) (lf 9371873810140984098832) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 7822239241346715402292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007723) (lf 108856349040662) (lf 1007723) (lf 1007723)) (node (lf 3195205) (lf 9076536752677232869390) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033287691) (lf 3416479) (lf 1099005860212703252) (lf 5033287691)) (node (lf 11879702697) (lf 8855274910680699322396) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 9150666034429723279432) (lf 14027399313) (lf 14027399313)) (node (lf 140204310323415) (lf 111061479817290) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7674638256168252833928) (lf 981879282806915107) (lf 1044925280483311652) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 7896161313535881281566) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356811) (lf 9372063014101892137072) (lf 138003676356811) (lf 138003676356811)) (node (lf 8523800671) (lf 74774039003144) (lf 8523800671) (lf 8523800671))) (node (node (lf 122056529404046) (lf 1080983764853276707) (lf 1108013059601662020) (lf 122056529404046)) (node (lf 2105535) (lf 9298077842039919706156) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 747675612126429198) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 76973062258700) (lf 3244315) (lf 3244315))) (node (node (lf 101716168335525) (lf 7379454317788934766616) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081278475) (lf 9298239976024551850036) (lf 50033081278475) (lf 50033081278475)) (node (lf 8523751503) (lf 747687700647411745) (lf 8523751503) (lf 8523751503)) (node (lf 3244363) (lf 891790798793261070) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112711552868493) (lf 981863889644052496) (lf 1107975676205760534) (lf 112711552868493)) (node (lf 16308953235) (lf 9298113862040845713436) (lf 16308953235) (lf 16308953235)) (node (lf 134155184308437) (lf 9298140910026889052236) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775456441) (lf 1157560360539963508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 1116991671687872547) (lf 1044925280752042020) (lf 1253401)) (node (lf 4094124085) (lf 9150368779262130241576) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 738678858701897736) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 1098953083654602760) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 7822104113566684741648) (lf 1098987168515063878) (lf 29140078370853)) (node (lf 178125984563269) (lf 9297996778346138517550) (lf 178125984563269) (lf 178125984563269)) (node (lf 15638257863) (lf 1125988427059118094) (lf 15638257863) (lf 15638257863)) (node (lf 3260711) (lf 9003056020057410568204) (lf 3260711) (lf 3260711))) (node (node (lf 8560118009301034123400) (lf 9371864807339775852568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162629) (lf 8855401025763917086774) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753663295664) (lf 1157562554194542628) (lf 140753663295664) (lf 140753663295664)) (node (lf 3375457) (lf 9224470993237368012814) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p40642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30443088701181a11042e68bef0b9e2d54378837106ce19e4423871d0e764bc468892e11a3226b42ba825b0c7618c4418856d045a061c2d852f18df61bfc6078bfb095a1bf460886110de219e4423871d0e761c0460684410b9a2fbc2e78b550aba154c97984131063018c03f89ad02de4bc2220c6fb0dfe303c3808c0d0dfa30443788d151cda0f14979844110621c7442392f925ee2fec30884ad0cf14bde37d86ff181e345497c8e6d078a38bc72483ab08d64bdc254838d25fb0e0497dd1d90f914be616882d3161a01244f852f79a2a39b41e286fb0e023034979844110621c7442386ff181e1bc42ac85530cf24bd6307848488831bec3808c0d0de215742a9854b0bf2111c220844d17de2fdc4d6841301a610f2979c25904b62c3402389aca5e3113406852ef84b611342fc52ed86161b22975c31109fe19e436492e9908a4b9e42f885ca5cb4b844d6802b25c704544f852e18aba0dcc1b8807f01bd4b7e3ba87c58ffa1f125e0cbc1030e0a8a3adc7230eb54b762398da8a5b71bfc37e837106da15cc3198587030e07f296ccdaf0ce6366a96bc37f0f7b15943de92d590a62032969c55906e60db408852d18aa60dcc1b38146a59f017c1f252cd838e2d32965c41b1cb147c62bc860723e11fd6234870f80061fd4414870ea59315742ac801307a54b1e3bc872790a61c9a962d2110351492e3c1924b07194b0e1478184a58309940c381fa87530ddc1d4529ba53604f295fc54b08794af61af854b02c54aee2a186e310ce1ffa95cc31d256f05cc0a152b582e60c5c19d8374a54b0d0c0d592a4a56718142b952b1897e11fa300c70108ba180269bcd351a6e0dd2957c54b0a9a0dd2956c7010c01361e6c38d8506e910de1f584368f631ec41aa52ab8be617ba954c18704014a9e30186668cdb0ddc1ca80108cd319a42b6866ca54b0af4951c60b05114a863048664a53f1c8c405529d8e3a211a94dc5430eca217c400529986aa085c3d8929790be1e3a944c32725114a560b9851101060512949c85f0ff5201e39088070a854a4624990f08fd720243f548618f2220cc430486790d2219a3a5c8550e954a3e26b90fca5130bfc160835525120a42946c85f0f394a2e0ff802507a14a263ce885f0f614a1e2618686a50b04bc941c7f30ebf20f43af52819bd2379c1ba42f785ee183415b82849a5b16b43444d2b9a5a34ac1ba527f9bfa37fc1ba4767827a0a543b3879f90921e7a93ec6090ae549ee2c08572a4f30c6c1328374821b05d4086415d82e205726c5cd891b160dd293bc50f0da949d60b8817513a513160ba84c5022549ce0ba8112a4e305c419f815c8e631cc442a87dca4df1f7c3f9526d8ec61ff442d526b907a1cca934c22f24c9499e1bc83f08f5321a43d4526585f608321d0c3770741498e37a84ff06aa04f43d8926190be1d9292fc85f105d49763f9925b907a215a66dc225010932a62bc8572987b182c2b9481f90a6207a382c705103e17525ded21103492e5640785648e9b20a43a64b158e021bf437d8ca90bc2328a589c7010dfa1bec5de8bb90b9a2e52587c5530a96139234fc01308251a6e26c923c8d271bf437d86930d2a1a6c34f8cda8d331c0437f8b15161e163458946938dfa1bec34c8c370d2630f234cc6990d1a30d2922d245071549663fe87d08e331e0c23487190ff1495e00d80bca4ab47f43bc52538e161d7a928c149025d48fe38086ff247d493e38c8782a49b1e0c1c7924b8e321f4a384c7090f960e3a924c14b025e02a43ae924790aa1cc2922c7d10ffa1e02921c70f0005490638086ff0b22164c605523f8b22164c664523d892248ee1c7923988d248de3e588550fe11f7e41e87dea46b0164919c38324631ef438287038e06000a917c5b90ac91dde38c87769027071c388c6ff0dfa159440688130e0a1c443b787f50306119c146846b0c6948b61bc922b8c1a15ca914c6fd0df615a490652278dfa1bec306920ca44b1bf437d856d2419488e8ec87eea3a3000c8e881848e87214c3a1522180b204cc096520f82f6483a3fbc7fd0fed487e90c8564a43b185c90dc56508ce4866409921790521fd290ac2450419484e2b2880f0e1208343bd822f035148462b2877b10aa203a907c2350351483617d86b0a4131704904520b838e069a904c5b91cc1481e0728da8a40b159c38086ff0aba15642bf83cb0b6d480e2ac85530909480609980eca3ff204c2b251fd90a61dba8fdc17b23c51cb6429872ca3f346d43ef470b907a1c2a8fbc0d3003602fa8fac645177547ce3218ca6a3e31bfc37e829f0c6547be8ef83e8a3db1ff43f151eb9bda071c72e51e987f20f9a8f3c023002147966fb81c71cdd2d2638086ff0df62d3c5a485e115fd478e1f387df0e1a47863858002a3bf46fc3ef51dda3821f728edc7db23b3214c3de51d78352471e8e3877aa3ab159440a87138e2a1c4c00151d3800647463b788530e05473e00d8010a39b05ec2b251cb871e47263e591c78e121c1e3838002a38b15941c791c3901e470642a87caa37f1c348dec8110ac92dde37f86fd16ee2e7c3098ba0a377327c2f08c9aa373127c33251b78ba2174c66951b5907a20428d9c8550ef546c6030841b07d146be0bd81a8a35b121c23151ab8dfe1bf437d86690cca09c42b38632a353161433351a78aba15648d2c3910791) (ReplayFast.packedGroup 6 0x159211bc04500c605f437d86ff19121bf46458701190a1bc411b8c43096211242c6821d16c2061c5e6861306160b3433c88450f3b1c6c3ce82928f0f1bfc37e85590aa61d9e23e8634843b09542e7830f043a17e492f878e846f1bec3b38047046e26f23b3c6fb0dfe322437e8c8b0ab2154c3b3860f0f0d1d9e022801700c605f437f86fb19121bf4645855906e60db43f38a75011a13fc1888187179a0b343b380e115711d9e0b587668fcf0dcc2a98367028508de0628045002e1f9a022c17d0dfe1bec64486fd19161c0464285590aa60dcc1b68367008a16342c78c4316522c4c4de8b5502de08dc0c38bcd0616051c53a8d41022a27fc07085f31b4135061668029009227fc25a80e102120a549468752981f15742ac837106da00ec9454c0d804a07fa11bc6fb0dfe32243808c85008a1634621858f16522c4c4de86fd1916154c1b9836716c2173c6a1806b046d2d5637d86ff19121c0464280450b1a310c2c78b29162626f437e8c8b0aa60dcc1b38613179a061c0c68b61011e08da589c55d06e60dc402380de808b1bec2a9837306ce01146078237828e29d2022c2370df61bfc64486fd191615642a980450f0f184423f8c76808b303438086ff0df6322459482d10b6a30440be8044846f303460886fb02fa1bfc64487010aa60dcc1b3860f028e29d46078b290b6a0b44022c6fb0dfa322c1b3855306e6051c53a831109fe05ac2ac836d008a26f411b802916a908de38086fb190a113412c86fd19161bc41b8835f03b61e1c3c4871b0e3a217439d87b30d92033c1aa8091046e091458940458e021bec64282590dfe3224378855d06e60dc406f8029008a076c4ff878b096a1c7c4258678981f1bec6078bcd181a1bf46458701190a15741b98371030e06340fb8b6101be023c4de4c118aee1c0437f858103c616c2607d1f10df61bf464586ff19120b34185861302fa1bc4149879d0e36211433c84ad240631da606c6fb0dfa322c73691f11cde1aec5fdd2271ce92fbe3de838297db20342b24bc18aca47e41f24b5580562ae2586c76510be1d4a55cc11513fd294e1b683670c1e0a8a2dbc0130459023e098820f0b9e01ac0478d428b6b16dc2b385b48fab342468283b11a2118ee41987d48c6b18ec2b4863493e3005c00849ad86e20db40fe81ff092f00548e7444182fa0a8a0acc1592406125a0acc6fb0e02303437f8c0f02b22fb42c684490dfa304437885530c1e2ae42ba85af0ada18cc2208b5504aa173c18785f9105e1c6c42e86c909fe4ae45294441957215d437f86fd0e0205642d7856d0c6616042db860f0df60dc41b683672582061c014822d08824b4c4f8444180c61bec3808c0d0dfe303c0ac8bed0b1a12c422486f105a619e4423871d088205b439d8a5300f626b412d80d08883018c37d8701181a1bfc607815917da163425886fd18221bc497584410b9a26b403f8bee95731bec3808c0d0dfa304437f8c0f02b22fb42c68e6d0b9a2fbc2e78b550c1e12c42ac837306da2ae4031807f010626b452992e308812ae637d8701181a1bfc607815917da16346cd855306e60d9c6a081470266294a24bc6fd0df6304437f8c0f17f618443808c0d02b22fb42c6855d0aa60db41b38ab917de104c03192e525c239dc2e78b5500fe020c4d68a53092e0b441668bc116194b962a9855d0df61bf46088701181a05645f68ab917de104c03186ff181e16342ac837306da39b42e78b5500fe020c4d68a53092e4b8e169811113e14b8638086ff0dfa15d4318856d0b5d2ae62e6837b1c5d056637d8701181a1bf4608815917de173455c8bfb1a3338bc5fbc4731b411f9e112808882b3056401487010dfe15742ac85530fce2fdc1e992050b6215d42424bf78df61c0460687e7161a056401486fd182215641b9836d17ee173c9728b5497ef1bf437d8c110dfe303c5fd86110e0230343f38b0d0b1e39b473b857517ed1f9e0ac80290aba15643f388318b160f4a3f3c7e7106239dc73685a515722fde37f86fd0c0e18c255cc5590aa611f2418c6fb0dfe303c37e8c110ab2154c3078611090a2fea3f3c15900521bec3808c0d0dfa30442ae85590aa6173c4188b5525c226b420983d300c6020c2c58a53092e2fec3f392f508811f9e0ac80290df61bfc607855906e60db425a92e288831bf437d8c1109fe1c04606844d04b605bc37f8c0f0de20dcc22044978dfa1bec60884ff0e023034226825b02de1bfc60786f106e6184425684418cf2211c38e873b100603342a1815301224af455c41598aba1564220858b07a61bec3808c0d0dfe303c220858f161a162c37e8c110de24bcc97c8049008e27c44d6816d096a11340ac8bef09f6173468c806301a21ce439d873d0e361c7438f87e70eaa201420281070a86107c5fb91a7180619a424b8e789a331bec3808c0d0dfa30442e68d4300da34620acc6fb0e02303437f8c0f0882163c5868047135a01244f892f925e615742a98159082534669688a5282b31bec3808c0d089a1bfc60784b502da1bf4608806301a21ce439d873d0e361c7438f878f0eaa1ed4402810702b2294c0418b550b9e0c3c10c41598dfa1bec60886f10a960dcc1af84ff0622150c1aa815902c22ae2220c5590aa620c423e844090631bec37f8c0f0ab20dcc1b682d325f24b8a220c6fb0dfe303c5fd84ad0dfa)) (q (ReplayFast.packedGroup 6 0x894064825316e500ee01b80ab0e021bec4b9803b002e089400880cb0afe15dc2b9816584f2067a065ccfb1b761c0437d837106da37340ff80ca815f36ec37d86ff0e02337c9698a0f05a605b403186fd19c21bc45dc8235046608c46aa80af007605f41128b73061e4a62065c1cb169902ae37d86ff0e02337c9698a0f05a612d40b686fd19c21bc42ac8553015600a408387590e422134065858b25f219e2065c6fb0dfe1c0466f92d3141e0b4c25a816d015600a408387550e3a200c3a9871b0f1e152c1af8373019605945798d551b8a36ec1b8836d1b9a086c0fe92cd1b6d086e37d86ff0e02337c9698a0f096a05b403186fd19c21bc40be822516e60c3c10b821b04a6072404789c5169a0114023807d18c62a241da84ff02a6150a055c35f01960dc412280aa819736ec6e292d30e021bec4b88739045e032c976803b002e15dc112819b038606943be870d104e17b42dc8dd08197024401b86fb0dfe1c0466f92d3141e0b4c25a816d00c625c4014801301a6041c4e2804b009a1d540e183ab0e3a069439d878101961c5422187d107151ce637d8701177202ac057c0910df61bfc3808cdf25a6283c16984b502da018c01480d3020e27143aa824d0e3a1cec06440ab80760894104403b99f636ec38086fb06e20db40fd8db7038a2d3201bc6fb0e0225cc01d8037004602b40578ca50156371420d8dc9041201fc1f640ab8df61c0401d92d3141e00dc0558af30046006c01092ed0b161bfc66f82d3096a05b403186fd19c21bc42a9837306ce4b94077863d02b219dc422871b0eca050c54484ff0232388c61d80e1007309c45f040378df61bfc3808cdf0aba152c1b9837106be037401c803702ca2c8c2da8af31572373201dc6fb0e020dc41af89c525c23424014801b003e007401d8c6308961ce42c592e3048a2ee2971c6fb0e02152c1af837302ca2bcc37f8cdf25a6283c16984b502da018c378824d013203446aa873b25ca1c7431e88470ced1ce637d8701138a4b84684803b18c6112c00e802906e20db40fe817d0df61c049698a0f02da018c37e8ce1044a2dcc1878253042e03443c7885f0e71342697086fb0e0227149698a0f25c64c04631802d260633d468487010df615742a5843d084e3292981c00b0e021bec4b986ff06e20db401089ad19f607ec97285770afa16ba97bc0e125ed4c0637d870125a6283c4e292e125c615642ae83caa5ff0dc41af81ad04894b8e00580050e021bec37f854b06e60dc41b6835f004600940b281ff03f62bcc2bf857725c616bc665866d01e2329404d8d54a5c31bec38089c5001600149698a0f02da018c5a6802b04ae4bfc5aa93010e3a1cec06880c908860244652866d25c14c0612b802b0df61bfc3808cdf05a612d40b686f10aba15643aa8789108e041c98083d10b16076433b81a10c7a4b92980c00b000a1c0437d854b06e60d7c3368023194a33d40b2809b15e54bfe37d8701138a2d3412b92d3141e00ac37f8cdf05a612d40b680630ab2152c1b9835f0036007c0b28af325fe034439d871d0eaa041c078849f19954bfe37d87010aba152c221843d19494be63078611090a32ea97bc14315114bce0b6810901a24bc63aa88490e754bb62ae855906e20db40ff83d116a94b9638086fb0ab2152c1b6835f094a0af466580f302b14b8e38086fb0aba0dcc1b8839d003e0e6465280dd18c62714016809b19e94b8637d87010aba0dc41b980dd138a156422583cb18c54b4643487a0822b15641b9836d00260452945c0630825497e404875898ef164463b52079c8a106c72e4b8997122e8c1c38bb0a3f300840084e23862204f25b0c61325d91f565b087d51c460edc7154c8b9c2e37541b6835f057a39fc155815896471c0437d8b230b1a322a591c7010df62c8c631473d8eaa2124401471f8e3e1cf23b5c8690ed520ee42a883aa38715e43194d4186e20d9c043822c96c31f541dd8b6096eb39242488e78811f1c0437e86fb011e2dd46704c8b8b262d32644c5790339321671b83f91ccd2c8e2c78b2298ef00bc6884a119422190c5044c438c86332a5e6c5430cf24a744014b758ba22dd2047c7010df6023a5b0c3b31c892d5638086ff0b6a1bec66f8a0f169a318c2c980311a21023e2e685d316e5011637e808f008a15d437f89ff8ab2154c303847d0c61011602286fb0dfa322c37f8c890ab2154c1b6836705464b4c23f8bcd13fe31dc594c613240d2b661c192df030529d637d92d114ea1c0464286fd19160d9c1b88045045a2d842e789bd9a8604cc6d047238e461d0211bc6070ae5023e02286ff0df632243808c8506e20d9c047822d046e2ca42c78ad92592004c03c8c431a2200bc4de4ad98dfe1bec6448701190a08dc594858f008a023c1b38371045a154c2a5837306be4b4c6cd81431b9a05844ff808702022b645aa8d10846f0114047836706e208b437d86ff19121c04642854b06e60db41af820103fa00740098237188616349698dcd02c2013456c8b5581a62ae60a58d70846f0d9c1b88045045a004c2a98373008e050c043408f808a1bec37f8c890dfa322c3808c8506e20db45b085cf1cda16342c78c43165208040238041137a023c53a808925a1011637d86ff19121bf46458701190a011400b82371652163c55c8b610336173c2bb8e6c957308940224449a386) (q (ReplayFast.packedGroup 6 0x1bfc37d8a1096ab1c0437f8b9f173a16345c14b3d8dfa2cf491f8c5496a332642f08c92942328445a886410c7e2de25a8c6fb0dfe28440ac86431761209642a88249677163459d4b4d998a1a446634817902e1592594d1f11bd92c4e66e8b4b0b263182579c6fd02b22f8c3478be48d2f1a7434b804895e32a3464f8acd8d22327255cc41b1c912a3637e86fb183e308c3478c2095171bf40228c1b0d1e3062544cd4f07fa39f2543c5e90bc600da53ac17b177929b637d837106be360420d84db1ad2161c2c182451afa1b6401b85e31765299663f8c7d0b9e2d6a399c0450e021bf463585df16b2173c637470b970631242f08c44816b052c05480030e161cca02ac3730169014e02a800500a5294e0b580e3059e0422314c02d04a601ac979461d8c3a18a42b94a4184ce036a51dd1ed1055284e29586ee94232dec8fa8bae879f118413780dc879b0f342ab83ce941f0c94369443788a210da4ffc4590a0615824e4c45f01b5271e37e82e10c461a120a3c173028d1b1e18886c68bf318242fc49c586d20d643be49bd82de01b427e813c8fb3000c92981288e7b0b4c25a85430e7a04123d0c4bd0221012637e86fb0fce2a3402486fd0df615642a98485197e1f6407187a08fb31bf437d80490ab2154c24287d9197d263692581a692e7156442ec54b093d211e120820c908b0b440ed47d99b5211c46c747418e821eec3ec47fb9cee37d41478da08e7f202439f40cd84b6113406647a1a5a6284a024c6fd0dfe01244ff478f892637323c5c55d0ab20f223c3c01300211da6107808c809315d437e86fb0dfe338c01b855d0ab2154c23e8cbf0eb216342c78c6716a20f241e98049008e00a450989c904b600dc22686fd0df61bfc67182d3095a0dcc2a98367011e018c97980e302862a323accd9b08e638aa38dc6030aea17e62be85728b3f167c2b944478aba152c21d403b8076011210dc8090ed108462bf83d281971bfc37d8a10811f0ddc1b8836d23e2181c06585870afe07f439c855d0aa60844047821a8423154c1b38373028a00dc37f86fb137a1d6473640cb8aa60d9c1b981450c1e00dc37f86fd0df61bc43c3878b008a111c04789bd1a8637d45458a8d1482032c10884fb04aa2634364885d0e3620bc2fc858f0b1a28ec5898a6c8f1715742a984128f0f1e1c2b947558eaa2a1c532812714611d563aa8acd023630da3c3c37106ce15e4116477d8b0e09123b2c377085e0fc23acca8b0b1e28ea3aac12102322bc239cc37106ce08b2065c06d00de290201cc0370dfe1bec63289c718ee2d3a01bc7010df6154c1b98367006e00e40a38a888077023c6a140398e021bec2a5837306be058457980390236335201cc6fb0e0215641b9836d0e721bec380835f0a9600ec1b9816115e61bf42ac855301e203bc665815900721394250865d0d6100e637d870106be152c01d837302c22bcc37e8ce10dfe337c37885590aa612d416980f101de332c0ac84a109ca18f434580cb0c2600e2065c31109fe1b149748674816b02d495e403b806e34a406586fb0e0200dc1b38371007608b45b982151b6d032e37d87010076032c38d885d0dfa338418884ff0dfe337c3788b610d92294c5f0403b806e15742a9841300751ce60888a0e8077032c38d803b0ab2154c97a80cb0e36011442e86fd0df61c04670831109fe25cc37885530a961b14364868b0e720ff40998d9309ca0fba39cc03723e2351a01dc04510ba1bf437d870119c20c4427f86ff19be1bc465d8611095a1b2401d87fb0eca13fc0b58e23080611e201dc7010df6038c01d4233811e011210dc41314e9032e37d870102d600dc37f8cdf0de215742ac855306e60dc43a9884525a6283c25a82d3020e041401480e301be32ec4e2802d18c60f4c242860f0b1619e201dd2d3141d00de37e86fb0e02338437f8cdf00c64b4c507816d096a0b4c01b8be100761f9c10d40ab82da13fc0708e2280771c0437d92d3141e0ed457980f1199600ec2ac854b0e42128201bc6fb0e0202ac01b897325a6283c01d8721002209cc065823302b11c9696c8da88e431bfc37d858505761c7630586668e2b20cc3c5470d8dfe1bec95342338df61bfc3808cdf0ab2152c6ec84a1188508c6424875481571bec37f870119be4b4c50780170156183c16984b50de20dc4009836d046208042c58679108e1c743d988430e4a1e843c383b515e600ec0d0823302b203bc19882ac81571bf437d870119c21bfc66f85590aa60db41b380aa876b152c1b9835f02c108ce01d86fb0dfe1c0466f92d3141e0b4c0b686fd19c21bc413881ab18762ee4182832906aa093412489c500f22dca118c01325a61c0437f855d0ab22d5496483cb0afe15d42d8421b951213fc0708e23161a0412057c7b306a900ee37d870125a6283c01d803712e602bc00886fd19c21bfc66f855306e60d9c0658be10c26086c97b8da884374b4c01d86fb0e02283c01b8973015e00443c380cb8e021bec2a5837306be09cc0ac816101de2bca057c6fb0e024b4c50786fd19c21bfc66f855d0ab2154c1b8836d06ce005c00981fb16aa4b241e5857f0b6215d4055c485054632ec5948be080770dc41af80af048a00dc05586fb0dfe1c0466f92d3141e0b4c25a816d00c60dc41b68091007600a400980d3020e2714025804d0eaa0f1438e81fd0e76) (ReplayFast.packedGroup 6 0x46ac5978b4902f616fc3c78beb0b7e05ec3e886ff0df6136459e85e100922c8c66c8b3717b92cf638086ff0dfa334c5a08bd719a22cde3098e6e965f1bec37f8669054a15f43ea822f105a383c70985f3167120b692691ae8fab1c0437d84d91756331c2f08cc0881f0d7c2a5837302c2157421a8b37169205ec2df87d5045e103c8d787830f5a20b43c087fd0fc616fc37f8693197617bc2c68591165d1f562ae854b086a1f543859207150e2e12385c7010df61c2a59bc55d0a9610d42f88acd240e2cf4591923f0d1e2cda566c6fd0df6325c64c868f19211f56061801b0fa917c637e86fb18ae313c3478c5480ab152c2a984e5007615f437f86fb06e615641b680070016044424f8669054a09ec106822f00aa499c20a80b30be21a4c70f8b4902891a4e92291ae8be30eac02687d4828b1bf437d8b4d0d2e30bc3478c2c80ab15642a5849f0aa613942ae843500aa387c6ee8e6b09264b2c633405580aa2d248d787830f5a20b40a2840f8836124c6e441458d261bf42f88a8d0d2e2b3202ac7010df62d3434b8c2f1856177c60e403b8df615642a5849d161e051402a822f06da0d7c01d82bd076a2c3c2ac854b093a15b42b386ff0dfa332c5dc840f24ce10546118a0109b218cc13a8b4c9847308c1c74bbd907a209a207cbb9161e15642a5849d0aba10d42078e6708362d9626b8c90881f152c5dc8ccb161e156424e86fb081e2d3434b86d9185d103e01d8275081d01561b6835f00760af41da8b0f0ab2152c24e856d0ace1bfc37e86fb041a09d43198a01081e015472c4a778db2136424a8cc6881f15642a9856d0dfa159c37f863308fe152c24e86fb19962ee436c8049191632bc30b8bd484670aac24a8bfc807715642a5849d0df6154c272803b028b396472880558db213645de8cc68077152c2a984e500aa16242b7855d0076499c1f780b719aa104a056c2a3050d00ee02a8ccb0a96154c27285890ab212741b9855d06ce10d461b8d29040600ec66a8005015a050c042403b8df60dcc2ae855306ce051420782330db2106c5b28a77007601c40224d298ada34a261bce67083613545dc8c9080ab083417580551cb2394470385bf0db205ec26c8c6280ab16242a5855309ca156424e8ccb1a9e0154610c6fb186d044e429876f0301015693383730ab20db41af85bf09b2308400d8055057a2ee46ec811315ca2ff40778a049843386c0bd8cd51841353e2ac854b093a15741b6835f086a31dc15e8bb914222a1c5a84c778e021bec63b8e669997152c2a984e51c3e3a140bd84911a8e332c9334d479a8e4b2c7354d4b8b222d0a6a3ce851cd6135c91e4d2986da0d7c15e828a9a1346cc3df4ce38db21a8a670c5cd008908ce7338e610db208ca66fc5bf239933562b7801106e20db4009801703f64812665c415071e1f2c664ce7d10aa3316407922e997f0eac0e185b499773974653c5c300c2327626d83e898cf05ec03091ca98cb15742a5837106be36046b08d6918ca15f4122843d1ae2083464e84cb18ce0bac2df857d1ae205ec38086ff0df619a41528565101e204442a883d0f961dec42b81a9034e1a8c54385e1071632962c98ca0993b15bc38086fb07e235b463bc41b09b646ec5cd4c67890e083417585bf02f61c0437f84cb0aca203c4088855107a1f2c3bd8857071e0e343518a870bbe2ed42c981a4969b1bf437d8b4d185131966c08d7d1ad235840bd856f0df615742a5837106be091421e820d0b7e1b641758c6507e235b420d84db193d31962658c638d4646fc42b4c5189b22c2a624c5bf1875310e2349219245d30ee0bd91c4987310549334b418e021bfc62c8cd10b262d0257ec7010dfe2bf260bc17b25891a662b786ff135a1e2c34c8baf0b22163c60b4c378db2124426c8cc698471f342df86d9107a209c2f84c219a9601648ea4c1b97722ef47284bb989222ee260ac17b161530062b784cb09aa0fc46b64bf9994e2e7c2f08ca096a31c0437d8b5117312fae11792c497d31bfc37d8037199e163462b4be597e2190464a4be18e021bfc664864117fd28062ac855308fe0dcc1b681110a9612747288daf1bb239fc23a849315be2fe40778a0095f7161c5c381b115f612445dec4951b892bee5918afb0bc22ce63808b38970f15bc008856d0ace1bfc37e85590aa60db41b38287037206345c34baf96461c0437f8b130d221a6461c859318292c4e38086ff0dfa2c4a5b9cbaf16461a3c36c8b7316792ee62498dd89767152c2ac84a50df639147388dcd0db2126401b8bb10c9a178c4209259071d2dee2a58559094a1c0472c8e751d0a377424c8b7b16732ce491f8c50975f2ebc59186d916e737642498e5096471bfc37d803716462dcc2c88c64975f1c0459f86d91ca211a43f888550f960e3c1c685df247e2ce25c4c6a324ba11a25c3c47d0c620a8a5c2cafb0e021bec5a487d1082a0e1c5c485df17092d262498dba8fa306a43c087830ffa1eb43e8882d071617bc2c6859116912bee38086ff15f52e0e2c78591170d2bf65da8afd0b262e1259fc6ff0df600dc667858f167d2dee2f98e7c95f72ebc57d858f17592c2e90f846896131c0437f8b0924822fa42c78bea96131c0437f8b09161616345804b79a422069a596cbff160a163c6004b17965a2cbc2c68b1696e71bfc37d8b23169d2d6636c85f09423)))) (q (q (ReplayFast.packedGroup 6 0x15bc57e8397150e108457a8e5d07e248945874afd8e1600ec04886990b0e0d7c1b882450e021bec5438afc8e1700ec04886990b0e0d7c1b882450b0615642a5870b169212845a84b49807602441b883730aba161c1af8245041215fc1b681fd044a036c0ff801f002a0e4c5a2d2d300992cf65f485f317c11c2e01d80910d32161c1af8371048a160c2bf86fb167a2d441cb870b1c1e39c411a8ba316771b645fd470b8e161c0437f8b3b16452cf601d80910b0e0d7c1b882450b0615fc37d839307361dbc7078e71046a2ec436c92251ce92cee58b8b4916a92b6e5f28c9894032cf404e80a113251a662ac854b1402161424e855d0076024421e92250d322c3c1da92671672306c60e8adb024e324234cd2250ab2152c5008585093a157401d8091087a1604380855309ca499c59c8aff16c6080c59d8b43168e1a645ba4b3b96762d1473e4b638ab2152c24e86fd0df62d445d18ba117361a3c5a34aff8a96154c2728559093a1c0437d822f16a22bfc5a34af58dfe2bd25a4c5e119492c5e38086ff162d2cb638086ff16592d1e72c84911d0929b65368e1a968b1c0437e8c93192e173c5b14b439c8a12447384b3d8e021bec5cc8afd975a177c5d84a018a96156424f803b1402152c2ae8091087a154c912835f06e2091410684e524ce2ce42b686ff0df619a48d58afd04e22cf45cd8b7709b23a0259ecb3d046a381a59ec23516912bde2a5855309ca1c0437f8b9d173e2e6c57b84d90b1e39d257fc4d923752bf62a5855d012210f459c8b5095eb2bf45c18aff0b1a2bd2500ca011ca200ec048855d0aa6152c1b8835f244a3a1421e824509ca499c63b4b3b8aa6152c2728acc94db1244703476f8dfe29b43b74b398842109c7204b378a96154c272809106be0dc4122836d057a08cc11a8a10960f381c1558dc495f71a6c56c4a01807602441b8835f048a280256cce1f05563772500c20d24ca2804138854b0aa613942ae803b012210f4933856d0dfa159c37f863315b2381c7208e4d046a10845bb4ad98a96154c2728559093a30846654a6d8dfe2ce491f8b3a9403152c2a9926509ca156424e803b142208d47038c211c3d204e722869b1ce900ee2b686fd0df6483401d476f9672314c2c78b1a8e7302042094711830a050e2b292d50edd032e0bc8ad88077154c2a584e5007616142c385590a96127437d855d019636046b4843d1afa300436c8491198d032e01d85850b0e15642a5849d0b02090401080cb170e1e2c0d88b7b02862dcc7384143970e0a942c285870ab2152c24e858115f62eca065c20d007616142c385590a9612740d0856d0ace1bfc37e827b04ea0ed431992d31402284406585e10db22f842488e5881971bec3788049006e0564065824f065e05b416282390f3220cc3da87a706aa0ab418580f317a900ee2b686fd0df64834587803b0b0615fc37f86fb0286499c1c9842f1b0235c46be86d909b200dc66c858d18b9050e01d8583028615fc2b7856d0dfe0dc41b6836706be1ce46c08e1f1cea3a147358023135a05ec2e084d700222d3459e8b07102609c4105819324fe071c5a18711166d204e2b685670dfe1bf43198e810ce62f6490e8cd68e7300ec2c181430afe15bc37f86fd0b7e136439c8d7d1ce2386c4d6817b169a204c73f8a6d05d61a445058b450b1e335a409c17b0ada47c44094a6d80aa39e239cc6d9028600ec26c87390df615742a5843b1ada29b464f47398db216fc2bf856f0df6008c4d68011169a2d1c7078b85175609c410581931be2071468880130e712eae37d8969009215b42b386ff0dfa18cc5ee921d1cdd2e1636c85bf0ada0a2c0ac82eb14ee2e22583c7010dfe301c602858f160d2d3637f86fb006e33642c78b46967b1c0437f86450c82330c6688b43072e164462d4b378ce63a02579c5530a961382392caf30d2e1c9253bc6ff0df61b643218cd88e4b1bf40ac8af30d2230220a1c03b0b061bec2ac854b161e12840a18d811afa29dc6aa41438b062c3c1198765028508ce2a5855909421bec70f8e1b14ee36ea0a1c36706e6154c0a183b5161e160c2bf86fb0e4a08cc73a8b371ce108ce2c18b0f06da0d7c15e854b0ab212845978b3d1d0a08cc6ee4b3d8b060d9c1b9855302860ed437d8a0b0be639e459bc6d90ea9204e4098dfa94171c0437e803719a61a4461847258b06152c2ac84a1161e15fc37d87251cea39c453b8dcc8e4b15fc2c18b0f0ada1bf42b386ff04ea18cc2ac855308fe0dcc1b68111165e1c942f98b371cf91c9638086ff19a232c45058bd701ca1c9259bc6fb1c5e39e473b8da108ee1b6465a4b2f89b2135c735403b8ada1bf437d920d00751f462dc91fe8bdf132c234403b80763192207c38f0bde2ef43e640558b7e1aec91786a124b6204201dc03b0afa15bc2a9854b09ca015472c8e071c8a16fc26c840f135a1e2c5a0878f8be63922207c17b0dfe1bec2ac854b093e19a4152827b242501562a5855309ca00ec2be856f00aa26b42078e1f0f1e124c6ee478f8afa39d43c585590a96127c59186ff0df619a459c82a50bc2177c416440f8ab2152c24f840e8d3313642f98c9a8d272c8c2f084d91681103e2be878b0ade26b437f86fb0cd20a942079267082a1f441068145045e2d243c786930d322ebc34b858d1a951f4637d86ff0cd20a942be856d04e2) (q (ReplayFast.packedGroup 6 0x15642a5849d082a1a5c5a38e1f1d0a1c041b6835f057a2b6457f8ab28d2f152c2a984e50b7e306c61d82328d2715742a584350d260ed450046939416154c2a584e10aba10d42ac849d0faa204c2df817b0aca203c42a877b0d261a5c26c8a87083646bc53b8e668d27204441e8857102a1ff43f185bf05d6136435186d92362399a0d4c20f041500f601e81a91c0e489c39086929403090401080c292e71c0437e81791bca47c470b8e130d7617cc4b7403d928200f23b7c4d5247500f60d4876f244e387c500855d0a9600f421e8d81084e29b201ed22706f200ec1208957041a09ec4b9803d0ae529b62ac854b093a1c0437f8e851cea2d1c4dc8c9516a2324c2c781ab1655282e2ae854b086a39ac9658a8c94031dbc91381a9141615742a5843514da2804546c54b0aa6138c2ac849d1cd62d1c5b24a6d8ab2152c24e855d086a09049328e6b168e4b2c5a84a0ba44e387a4dcc9b90dfe1bec56d403d80760904010803d0379280659c841b1ad900f61b9854b06e20db41af824100420824008818b02c2080401e80ba8fab154c2a5868b09c2156424e8a6d1c16106c566476f98361dbc42e85590a961274345855d0aa6152c2729267087a09043ea49ad810200424b9c03b0aba154c2a5827d09ca499c21e8957848200840e0485d8ab2152c24e855d086a306c409c5530a961a2c27086fb159a106c73384d90db2331a3b7c5590a9612740d4837106da383c70d8a6d0db21dbc59f867303fa47c470b478b86f215ca3b7c68b0dfe1bf437d85530a963334667868f09ca330a2f8c241004215cc1c3c27d038106a62f881a9244e39620d4c76f007605ec1c385f1244e1bfc2b486fb0cce0a943328487199206a23b7c5f1070e489c742856b034215642a9854b093a2d1c6a3876f041a08bc3c582a5105a10541f8c4e507e11e2e2b4828515a628023b7c5f1070e489c73a856b034215742a9854b09ca499c21e878b0ede26b413d8b3d1cf917c637f83870ad200ec37d85f110b91f2e1228208835305ec3e5877b071e2a1c0d445f18dfe0e1c2b4803b0df617c43338665090e0a940bd85bf1026255c1c748138b7e05ec224478f8b7e1b6463145f18ab2152c24e878f0d160e1c2a984e524ce10543c58813183617c24b5d2fb06fd17c61c785f10fa6493c4b54813902639c24b5c1a102f60dc41b6923f0ede06940fe822f0316082242ec85d12e6199242ec68b0d251e3e2ac83870ad21bfc37d803b0f1e21743324957950e4b123c7c54b0ab212942a9868b09ce157421a87010df6136460d8acd198e177c6604697951a1a5c3c74387870e250601d86ff0df615642a58ab6924f1aec737478f8dfa1bec57846939ca2391472c878f0db200da1c3c55d0ab21a4c1e492270aa6152c1bc84e10df60e1c7288e590db213644b543878aa6152c1bc84e10aba10d42ac849d1a8e13644938941070e255a349c03b0ae61bfc37d85530a96489c30384e515f606843499227041a08bc2a5855309ca282c1f88415162e3a145a38ab2962f1a4c913854b0aa613942ac849d18360512505c54b0aa613942ac849d1a8e13640a28a0b168617cc5ba4aff82b217845ff4693807615cc37f86fb0aa6152c913860709ca1a4c57dce511c8a396472686d90ce6136466c46938a96154c91384e5007615cc1408559093a06842ae869315f60fc41048415087a08bc4d6878b18361dbc5598e7095f71a4c913803b0ae609dc13e82810c0e0bac0d0817b06e20d7c6a38aff09b208bc12289ad033216fc2b2880f1022215441e877b10ae069435091eb23ca1aec5ba8ab918911a4e2a58553244e139401d857304fa0a040d0855d04062bec42a87cb15fe0fc420a92bf07160e3c4d683ab16862d1c3498af495f7152c2a9922709ca156424e81a10aba203c57f83f1082a4afc4d68cdf1d0a39d45a38afb16592bfe2a5855309ca156424e855d086a351c63b8a11150e2bfa57ed1c907151cde3d687368e6b1ff439a4af782f21c4256ec499071d2b4e1b8836d031e07f255bc60b23712ace57d882c94030db41af82bd0aa6152c27281451d0a39d456c8b2c93532acc04d89a8937f2b7404c89be816b017405a49b98dfe1bec4dc91f302b126e631f864517e926ae1b9855d06e2037400980da90b32adc04d89aa907f2b4c04d89b88f071c0458b87830b26163c62247838e021bfc6508591188d1c2e2ae85530d330894209439f905220fa0c2c17903090e5e414885880ab0a948eb403b8e160db434c857f0b0e0dc41cf856f072e121c01d809106be091410481fd044a159c2b692db0aa6157420983ed041a0bac2c19225161e2cdc1198e851cfe39e40bd8b2f00a91c2e1cf803b01221a642c3835f06e209142c1857f0aa6152c91284e524ce1c2c11a8af7084239747358e670db213645a6470b9c1e386c7058e1f09aa1b645a6439f8076024434c858706be0dc412282090afe0dcc2ae836d07260e7c38581fd03fe08940c480db16891c2e01d80910d32161c1af8371048a0e5c24385830afe1c2c0bd823515ea39c450882a5035248943c18e750f5a16fc40b470b9c1e386c59186d924ca387a1cbc03b01221a642c3835f06e209142c1857f06e615742ac854b06da0824385839703fa089406d8afd094210545004afd86e64af21cbc70b082a00ec04886990b0e0d7c1b882450afe) (ReplayFast.packedGroup 6 0x1b646d751bf9cea1b6473845dd8bba15928ddc02503f546e62ac854b09411dc60c08771236b46cc0d351ab972a20142cd4e898e561f4a5ddc1e11cb12ed654387010dfe1bec5da85df1775396600e81bc95eb2bd454387829ca3124c5834e4d87623902722d2fb071539064b5838a9c470ec496b4e0786e20db4100801301a61f9c0434dcd85b61a1a6e2c20d07da02e46cd4dbb84c617fa6dbc0250381366e1a481629ad317cc61685d89acb358c6b285609a9f1fdc2344b47845e2d1a6a5c0ff00a1351e6e68dcb06e934b636292e70f6134a624a84649a230a948d74c3b9d123d640e583b71876069a66fc1610185336e18d825d06e90c7e35b86b10a0a0c7a66bc3f9160d3356302862d0d69333e238861a999b11c48194ccba3b22bc2664c2690bfd32962c08ca499870a940d34cc18d8613c43dc4bd9892a2f6265dc491071932a622a83a4994b078c0de48538776214a64fc7df07cd326624383a2992f0a7c1434c95968620f2649cb07205532469188b5085430a846444c8b8996119a63bc46518cf0eac24383a698cb00940118fb098c71f141c14adba3c230743ef8ada98bb08bc05a4c5b8d6a1ac41a38a1298af1adc35783190da90c7e18f86d498ab0b6c3424c5386fe312696f8180988f08bc0e18a74988b0ec41bf4c3b871a190c2cd4c378d721b5c3574c2f8396069a56dc3ab15b5203e155880e985b207c5f64c2ba3fa2f5a611d1d906fd2cbe23287f30fde1f7c8ec83e5165e0df2610c3ab07493076918837e9837135c8f74c0988aa17fa603c46b170d30161468634980349bc2334bfb8be616625f5c1e703792fa623a846497cb18145f0c5750ae52f7626b8b3c97b30aac07e472f8e5e1f1a5ebc1c503012f5620d838e97730aac8d7476d8eda0d525d9c39f10692ec68ee83e8975f11241c64bad87f22f025d5c6d70d612e8e1d8838c973f034c0274b9d863e21a25cdc3b707192e663398618970f2b4c2b24b85a46e11925c1c10101f61d349214b7b8d72176a5bbc47107052dd615081df19112dce3ff863b077d2d9622d80dc96c70ecc1c64b618922125483a4adb95b60e925acc47108ea40625aad0e308e6408a5a8c3f908e60e0a5a4c1d103012d1e15281c0968b070c0c04b43890e10541d44b3f89ae0e941d38415090e2cf61f4926f10792ce623a8a6d08ca2cde3fb8774965f0eac20a83a4962f181436586b4962b407c583c47315652bfe1f291db06fd2bee146820f033d2bc61fc838295b710541f24ad38fee1192566c70723820e3255bd26f07cd2ace2328a53a4460e0a42fc605195121561f291db06f9214e1fc837e90930a340c2483d89ae11a241bc41d071d20d632684690dae132c35b483382d64a6a314c44b0c511cf60b6873c90531bd4975482185ae4a9240dc16b24c5087637a821c903312bc52946c78dea1b1a404c6f716c11ff616e92788faf1bfc69646798dee19e233bc6f70ced04f60b5813c8dc71bcc37140c982de032233ac6f70ce906060bc8180830705e40c140d182de0342084c16d021104160b68104820f05b408346c58dea1b12364c6f50d911eb640487d68edb20243b640038f5a000a3a8c7ad0ea11d263d687488e5f1eb4397472b8f5a1caa227c7fd089d1d8e3fe87628e9f1ff43a747478ffa1d1a3f4c8330fd11e6641987988f2320cc3c847a590921e923d5c85f0f55205641488368ec320a43b0474590521d12405c83d1041201642a881a8e532154394480390a620d2400c8531031159640a85648a87202c2a147ff900a150a3f6c8030a851ede40085428f6b1ffc2a1444f8fda113a1aac7b706a91c5e3da835480071c5c00140cf82de033a0d3c17b034d068e0bd81a2834b05ec0d2415b82d2056a21bc529086d284e37d8a12951b1bfc9434a0f8dfa283a520c177148127260bb89c88f4305d43d040cd82de033253bc6f925dd29b60bc92c294230b749604a0b802e336a434c6fd24ed21765438b1481bf05dc06f40d982ee036206ec17701b9036e0bb80da828305cc0a0413f82e604fa1f6c37907d905860b881608bff1c042ff45fd8e0217f22fdc7010bf50e9e1bb83a687470ddc1d143a586ee0e92087c175021d04460ba811087df0de41f746d58dfa1b52344c6ff0d111bbe37d86ee8d0f1bfc34346858dfe1a12341c6ff0d05057e0b8815e82c705c40b146ed8df61bb2375c6fb0dd51ba637d86e88dcf1bec37346d38dfa1b4a368c6fd0da11b3e37e86ce879f05dc1e7470d80761c3242bc5072571209e1909294901b07643d9c3550f661e2642487888f730d542a1929f0f71044e2b2811310191ebe3d783548f770d543dd87b89027008c1d4481181a60222407c17b24151dbe248876e887f15948da8826887310fc2a484388fc708d43cac42701691a4e2df8b5887e326e45438a10876b21a43ca43738db239aa01ed227128200f42ae85530a961a4c3f1837907e200ec1b9855d06e20ed21f8c43d07e11a4e3498e591ca21b64728836d06be0af458381588fc71a4c72c8e510db215642a5849d0df6154c72084e109aa306c66347d582f62632349c9410d251dee2438b0a8d27152c2ae8693087a154c34b885d14151a5e1bc83f08d2700f401d83730aba0dc434983790d2e0ed6120802112ae211c10481bd04f60ed40f68011017601e406f46978d260de42a5855307e2))) (q (ReplayFast.packedGroup 6 0x1c2c6ba87670be600dc36c85db041e16e401d86bb0ba624a473f85791c6e37ec0bc91bd17da00f45de91d906fe08241d5822f24a60e9420a92aa925317cc01b868f0b721bfc01d86fb0ad219942438721161605ec4b9485d8ad200ec37d86ff0cca121c3908c151c2d1d9e38585db1aea15a401d86ff0df61d9c2ba885d0b9e1aec2e980371c661b6473f8665090e36a242ec70b00921b642a987670aea156423d85770bb635d42dc87010dfa217473f8e371bf611c40bc8cb917da1744494485d807a35d42dc856900761bec37f8667054a1d9c2bb85750bb6083c42e8df702f21c8440b93070ef647ca42ec70b0d16154c2a5872110ba1a5a4a0c0490e021bf45db8ba090bb176c107877b0aa615d42ac847b0dfa0dc41af842f048a363c5d3477b845e08223b3c70b1aea16e42b4803b0dfe1bec3b3860f0d76249c36c8e710cce0a9439089411c1e05ec40b924f241e46bc6b8842f10b91d9e2ed820f0e1635d42dc8e6f0af237c40bc820b0ece0bac8de925b09b21a823b3c5b90ad200ec37f86fb0b9e00dc36c868f1ce21dec33245db8e1635d42ed8cbf26021c2c6ba85db00921aec65f856900761bec37f87670cca121c2ba8e331b532c1c6d44d4f829208bc06145dba6061c2c37f803b0df615a43b38665090e35d42dc8721260a353c2ec85db0be61aec5bbcb77260f383c2ba8e1696ef05ec5bb4d4f9a9e208a982c4d90e154c0e385868b0aa6152c1f98c2d89ca0fba5bbcd4f0bb91d9e3858d7516ee0fcc1f78b77197e1b642dc803b0e021bf42ac855309961d9c73f86bb185a15dc71b847b1bf611c40bc8cb90bba178401e922f24a62e9a616c5b90e021bf473885f30bae25bc61647678dfe1bf42ac85530af237ec57b828d0ecd32fe01b85cd00912dde2dc87010dfe2ddc36c80490d764c042ba85771c6637dc0bc8bed23fa47640c08cbf06fd4c0601b85f30b721bfc37e89270af238ac6f8817917da47f48ec818507064bde146846b0c692dde5bb8e7f0af237ec0bc928696ef16e435d85db10461f145bb8e36924f00dc02485f3124d4a1e2dc8bed1ad2207c73885db0aea1aec73f470b8df61bf42b493010d5e35d41f7928726061c2c97b8e84a50f4c0437d86fd0ad21abc9438dfea5ef4c0401e9267085e0dc41af92f704114a1e0bc930107de0fcc93384150df61bf42b486af1aea16e45f691bd23b22ef4943820f041208bc9558e3b1cea0e0c2ba84711d014a1e0bc85b91ad239d42ba8e3b250e3a02981c7010dfe15642a985790aee38ec23d8e811cea11c42f98673196d4c062a9854b244e139297ac5f312994bbe1d592d71c7535d66ba8dd0a42305ec908920e9aeb15a4977803b0dfe1bec97a8667054a35d497cd2271cf935d601e85530a961a2c26c84e508d2499c3f8842f23661c846ba920f1c254bde3908244a5eb15a497786fd0df615642a9854b09424bd417586b109ca051473e52f59cf215a497792271cfa16fc26c8b898db22e22977c03b0dfe1bec24384950cca39e2924c495161534868fe81848e6b1cd40544c2f803a004256cc05d249124a68ec8382923f012c2d2804c91df1c0437e892d1252173448f471d88d6482a32ec80517290f9601e858b075623bc913871d06ee00ec1f2841512c20e8432e8b0887cb0eac47792270e3a4bb401d83e50fba46cc56c83a7003e00946908c2f1c3d2b66477922725da0f943f092171cd6121c41e43e59cfa39ac2de83e48e3b0a9438e8ad8a5db303473e4ad99d0a00ec2ac854b09422b64975c025074d1c7601d86ff0df61c72974c225002e066a965c03b25954b962c589610f050f9603083e48cbb19742b952e38c121282970c55d0a96090421d52dd803a00540f08050a583005496052cb86ee15ca4b0c03b06e20db44b04c0d9cd60fe471d4961874a007c60648ef8e0215742a9854b0d1623bc01b92dd0d1e258420584e118f9258696e92cb11de00dc347868b00761c042a9854b09ce25842b9860b0db2321296ec8ef25b14b6e3058664a5b31c0437e85530d16152c27084d919a54b2e47787010dfa39849658af325ab13546694af38d162bca965ce610b8623bc01b868b00761c0437f86fb0aa6152c34786d91cf213844af91ff242e182c33292c3890e11a2477d2cb075616342f9803d0b8600ec2ae854b17f210ec01183a7090e476c0bd88ef0482384a477c6ff0df623bc2f0897697f300ec9618bf8976b00ec20a92c317694b3661685daa59717cc73052c982f2044a962c1c703494b0e92983a4a58307840cd52bf851e060a5d2cba51c66363e23884751b1d313638086ff189a2c642c78c4aa57b154c2a584e2a573071c0c0925503494a9e14682868f0f007c3c352a5970a0e3a94fc41525370ea424392998bde499a94ac14b01514a1e0bc85650f8a2dda93cd259071549de0e19263841e0602929c37106be008c0128244a49b2b4c2ee524b88e22e1a1cbc3970d4549162df91d4a48308d40d2523f80ba1c4a917c7f70f8a11c490c922598ce0e0290cc47108c5484e00f83a6a41b1844905c7bd0701481e00381930511481697387b697f32ed438086ff0df62fe28fac719235d47ce92791aea3cb135423451db89aa2c2a5dbc5df176d197632e91b8a3af05ec8de51cd82f615925d4c4711cdd2e9623892dc972f1c0437d8ba9174a177c5cb51c59b62) (q (ReplayFast.packedGroup 6 0x2dda0e7c4170df61bf42b486af09960dcc2ae85db0aa6102c0bf86490f0648240e783f91bd205e4291c6fb0dfa15a435784cb0a45073e3808935039d105e01b857506e615742ed8553081605fc01e86490f06482438086ff0e2246fc20b871d8bb6482436c868f1bf632140bc81ce8e2300dc2ba855d0bb6154c20587010a9613843888e2b1cea0fe43478c7c8e23154c2ed854b09c215a401d86fb0dfe199401b855d0816482438087110d1e105e71d8c0d19022c9420b859306fd1c46380871119350dce32485db06e648a473586bb1cc615d44948e5c8e230e445a043738c92176c73387110aea39742f9803724520dca388c5db0f0637b471381790c92482438086ff173d1b8674086fb0dfa15a435784cb0bb64824291c4012379107e2ed92090db21a3c42e8e7e88031f7c1ffc06107d1073e8ef83e082ff176c38086fd0aba154c205817f008a073c2ef8c8282ff0ffc2ae855302fe108420a803d0c9215642a5837106da0d9c1af83f907fa35947158d3700462bd41e980d302c202f20e7c6490aba176c2a9840b17ee1e0c1ff817f08422a1c20a803d241200ec380837106da0d9c1af8b25171e24d492983a5075610040e792d72501073e2ae85db0aa6102c38085590a96071c20b837f039e359220bc9350f7910062ae85db0aa6102c380893525ae38aa1ffc55d0bb6154c205817f007a19243c187010dfe162c2ba85b5078a0eac2008bf70aba176c2a9840b0842105c20f8a87082a4824380837106da0d9c1af83ff25020fe449a92d687ff15742ed855308164824380920307fe2c9459883f90a450ffe380855d0ab2154c2a586e118e62e5c1fc83fe8dc31c0437f86f109ee148c1fc8c81176e0b442568cef179918be94e87ec8a4705e47198bb70c2e174c388440188422a1c20a87010dfa15742ac85530a9601244a085df1696320c1fc8de907ff359468281c5039f0904701417f950e105401e86490f06176c01d87010dfa33ac6f68b4d009225042ef852324a62d2c1d283ab1c4e05fc72e85751cc6073c65c84771b25073e2ed87831bda389c0bc92090e3905fe38086fd0aba176c2a9840b19060ffc20086ff19ba0b44904858b039e15ec370846b0c5e0e045ef87c102fe202c2eb46e18c1e1bf437f870119ba01243788cb90c6a12b414688070a86213433a86e115ee084c3dd4af580760e949298af4969b19242ed855d0aa6102c5a68bf78bbe33825a6c5db0f0637b471381790c92482438086ff169a2e7e731857b0b6a0eac96b85d3169f05e440b8bed0eee47640c2861707012d362ed87831bda389c2ae8553081605e420a864924121c0437f85751cba2d342e98b251902164c96b4b4d8bb6389c3c18ded007a48242ed85751cba05e401d86ff0dfa205c5f68af70eee47641468b490c6a3434235801f18420e02324c649007910fe21f86928c934be43c18df5169e39e432485db1cc21bec2ac85530a961a2c36c804909aa13845a68e6d0aea11ec73b861119692da697081bc969f05e42ed8e61241215a401d86ff0df61994243922923b639f2599c471070119263c18df502f2176c904803b0dfe1bec2ae855916d215d47368b331cf247fc1cf92271cfa1b643248b4f16460a940e383d31c26007c0df4b338aea176c904856900761bfc37d8665090e301c7368e2f17ee1c0437f86fb196e32f459985df0b22323c8d38c4c96d31e0c6fa8e2f02f21c0437f857b1cee16d41d585db24122fb48ec8b9f07011e0e2bc8b691c5e39dc3c18b9f88ee36823c1c5790ab2154c242878291ab23548d547838af22da42bb8e6d0f062e7c71786ff0df632f44a78b330bba16445fcc7c507012e7e73b8e2f0ad200ec37f86fb0ab2154c2c786731cf21994243847b08e2233c9268b348f072da42bc8e770bb615dc7368e2f241215a401d87010dfe1bec2ac85530f0619cc73c8665090e11ec2388ab9929a2e1a3c1cb691c5e176c73092090aba154c20585791cee15dc7368ba707f6350c00b87830e021bfc2a5896d17da20042ca83ab07762fe468a843b003e2e7a3c1ce6d1cc215742ac854b086a0f2455c878296d3176c2bb8579182a39742f98b6916e3398c71387010dfa15642a9847b08e232e25b4c5db1c4e48242ae8553081615e473185771cba17cc5d384031a7a1c0437f85d316e2176c2bc8e630e02184c3089203179e06545b44ba78e021bfc5d38c81164a24d43088593189130562ae85db0aa6102c2bb8c15175338ac1fc804517522cee59d8e70975315a401d86fb0dfe1994243855d0bb6154c20580450aee38ac2bc87010ab211ec5d48c73125e493260ac5db0e021bf42a9854b0be630541fc8d75245238ec27092d49aeb0fe42bc8e330bb61aec61fd22918192dc61128b70982b17cc01b855d0bb6154c20585770af248242b4803b0e021bfc37d86f1174e3204592893505a2164c61f8c1519de35d463984ad09ee363c73f86750cca21348d38c6b0a46105c4034d8f85a21b643708d69061e09446964d759c6611ac624c7bd06f930562ac855308f62ede38086ff190218446394ba78e021bfc37e8c83164e163c6434ba186e20db400f91ba92e7119c3f7921723b247fc2e583828ecf16440c0470b98920e022edc5db041e1c2c6ba85b90e021bf43b385f312e625bc8de880b24b617541f9820b07de0bac26586a092e7) (ReplayFast.packedGroup 6 0xaf41558c0b0c7e2ffa1dec03b0dfe1bec96d41cf839e008c2a5835f19bd0dce61a81191509073e2a992270a961384735803d06ee35b4730804100761bf41af81631b9213640a58aef0d7608dc731419180ba4a52089c6fd008a31fc3488a8a81731c0437e8a64808f0dc41b6836706be105c1fe8d3707f2105a020c11306e602e402081910ab216942ae83d3008e062c04485db039e12c469e41cf8bb6489c0898373017201040c581910ab216942ae83d3008e022490485530a96139c0f0818f0af2070c0e783bd0dfa39b47378e2b0d760fe426d8c7e877b1c041de8e771c6617cc1fc84db18f90ef61de84170be60fe420f44179c5e0fec6a143bd808a12a42f985e10b35073e7408a891cfa105c73a404182260db405c83710b4a00f402081fd181e176c01d872104124b848dc83a8808302e408985a506da0dc4100804700820dcc2a98367256e3502089c0b90386176c0898e610b72073c107818b259237b20e7c5db0aba154c205803d0bb6044c73085b90172070c01d83bd1a7a12c46f68215030247f42678ba1039e0e92267c5db1c1605ec5f644b18bb639842bc8577031e389c7318e5d0806105e2f984a8877b00f405c85db007615742a5837106da082492983a508764b8405982130112005c0fd421380262042089c113042615dc2ed92090172070c01d855d0a960dc41b6803d17420e9421d8091077a08241178241016607ec014841714ea380a20bc209045e15d420b8a751c2d105e2ae85db0aa6102c1fc8209045e00f41c285770b161bf431d85f5099e105c53a8de4882f105c5af8c411376085425880cd0e820efa1dec55d0bb6152c1098577017200f45d0803b074a10ec089920906e20db410783bd0bee07ea1dec36706e208b42ac836d01a6004c1de45f78aee176c2ba81c325c217dc9648df68bef15dc2fb836d06ce0dc41af92c9250117de2ae85db0aa6102c1fc80450c7617842fb463b8aba176c2a9840b0aee15d41b68367054612a22fbc3f90dfe1bf44728b9317222fb43088cca8227084c2bb85db241202e40e18df502f217dc10781128bef02e410985770aba176c90481c30076152c01e8ba1074a10ec104822f0482166e53a8e12828705e43098142882f184c30880ca8427176c05c855d0aa60dc41b684170af2102c0fe82130172176c2ae854b0b3600f421d89608b370d9c1b88e070459148e10785d88287050c0c144178bb615742a9857b0816105c5d48e6c899f1bfc37e8c870b9e2d7220bc417017215ec0c7855d0bb6154c2058191031648240e186ff0a4638bc267859b076216342fb8e491a862ed402d83fb126e2f022cdc56900761bfc37e86fb0b3619cc73c8665090e492c47a86131259166e2cd892b0cb917de2ae854b07620eec7248d1512c2204421d44cf8e021bfc267896d0cba165a267c4cf0e0215642a986110c2611ec5e744cf8e021bfc37e85590aa6133a291c417017215ec0c7855d0bb6154c20587010dfe1bf42ac85f3095235d4267cbdf19ba18542428cb889531c0437f86fd190632043098bca883f1c0437e837106da0d9c1af8e3b1a6e1aec1fe8c82882f15742ed8553081602e438086fd1cee38cc2f983f9006e24d4641803d12c2107c20a86e0877b044402642138172176c01e8961039f4b84104417f89ae119a05cc5db0e021bfc32483bd0be602e40bf85b51cba0fe4715417f8c920ef405c85d1039e01242f9817f007a1e0c10983f91c560fe41e28de91a0a05e41fc85db2412205c29187771c762f5c36c8e030e4238da109c649077a02e42e885f30f06176c9048ded1cba05e42ba8e63102e1ddc5368d9281730ef432485f30f06176c90487010dfe02e46f68e5d02f216d471383ab25ad02e60e78049077a178432485f30bee05fc01e87830bb615a401d86ff0dfa1bec378855d0a96105c1b98c6f17262c9c643893908760e4405c82d10cca31ec56b863f0952147c0b483391bf619dc421884f10ce1eec3718213250d105e0e785db0dfe1bf42ae8553082e102c64344178e021bfc2da81cf0bb61bf42ae8553082e102c62044178c920ef42f987831be205e467681cf009217842fa817f007a0e142ed92090de212c420b863b237a489c3ef8e7507c21b6c26787fe882f1bf42ae85530a960efc2058c6f17262c9c21d80b3005e26ea1dec1cf02fe00f41c286490bb615a401d87010dfe1bf437d855d0aa633746518b4b05a2105c31e8665072216d46308b130962397433b884b0c760ef42058c82877b11141fc83bc882f15742ed86fd0e02073c02486490aa6102c6418c850db230fa1b9c5db0aba154c20541cf82fe00f432487830bb615a401d87010dfe15742a9840b06e6073c2bd85b5078a105c01b86af0e2232045928c6b07220e5463c863f1bf634740e28b691c351c462ed920907f232146f486d902f2148c60646af80761c0437f86fb0ab2154c332839108f632846358c8d07f218447194417875615742ed8553081615a401d86ff0dfa1bec2ac85cd008a178420b8665072211ec5c5873318da31a410186110d62107c74044178b9e17342ae85db0aa6102c02292090e3a489c7408e3b169e37fa0e7c55d0bb6154c20586490aea073c2f985cd008a2cec32481cf0be615d42e6855d0bb6154c20580450c1e15a401d86ff0dfa1bec33292bd090e1abc73a868f0e42))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c0158219166a4a5c100882f0b1629da01cc03d01721bec2ac855306da0d9c1058e2f0072005c6d0847d0c0e11cc15187fb17a500e601b86fb0aba15641b88367045a023c60880150312480c5d28e6d07a600e42c78b34899f15742a9873889632dfc5c0868f16f912b630d846709531fdc41c444f966e119a223c38125be060a20fc1e1037d0e860e1819c808f39f438086ff06e20db41b3835f008e05ec0bc8e1f24fe47c43908c111d023a1473a86730741011e73e85b9008200ec38086ff0aca011c3e28e750b5e0eac71d838108e636c2023c03d008a011c1f983ed085e360420a8e7d0b7201041bc803b0ae646f45de92ab045e08d41068e1f004a0e1a1fbc5b923a9011e73e85b9008200ec38086ff008e39d497785ae808f39f401e85b9008e494c6b4820f0411011e73e8045007a16e401d91bd0aca35a45de87f7041e0824117929f255501160228047244e37721f8c52506724aea1ded2e30ae50e862f9896c839f11c4559415987e20e0a089cb95100a2fea023c03d06ee010401d811324fa044c0e7806109ae011c96183bc808f073c02385bd008a1fcc3ef92ed07cd044e0ac803d039e011c2de8045007615642a584a1075210549138e8500c2044a1ccca7115aa046460c4395942e2a7c0908a9c843b034c026414387b64752089c49517b902e601e80412595011e97c80458d16154c2a584e1039e13541ca80451c5e0104380803b0dfe16bc1d585b10386073c2e18047182237d41cc83a10dfe1bf437d86d90aca2fb40248cd90f8a47f40a1838103064bdc73b4047807a0e54020870100761bfc2d783c50b620dc41b681fb008a47c410e40458aba154c01e839508160104380803b0dfe16bc1e2837106da16c434581cf0a9601140fd80b9008e138426a822507ed02e62ae855308161a2c2a5811309c202e2089c4db039d01162ae85530816011436c8112808b32fc02243f78e021bf41fb8b5b16de17345b6411389b215742a9840b15e602e43908c8481731c0402280b9022631f410185e117190fde10787010dfa46dc05c43f182f21ef21f2c17b16f108760be81cf09aa154c345854b09c20e54717855d08161c042c586fd0ab239dc23d847118e232cc65883fb07ea011c10e822516cd0f860e581a4872b073c2e1868b007a056401d86fb0aa6152c27083e51cda13541f08721237e32fc4b4839487c30f940e784d50b86383c0bd875924350e568de87df23fe485c1ca83e087cb073c26a804107ca154c345854b09c2073c2e1803d02b200ec38086ff0dfa1bc41f885f3006e3344669895f0db21b6c36e86bf0d761af45ca91ff0aca486c4029217095a16643f382d108d22a0433a848702d6213442783a9100e1eec20a83f704ae113a1f8c5530d16152c27081cf0b860e8468c921a87431bec0bd89691c260e7636c83998e4239e21cac41525860ea20acc03d02b2010401d87010dfe00941ca83bd073a0e642d7841f1c1d0e560ac8025004635842ae8371003e03742a5835f02c6010401d87010dfe0db415e8e1b072a0e741cc85af12c2383c1f292e516462c24320883e872b05640128e1b06da0d7c15e80231ac2073c2238421137105660e7804100761c0437f855d0aa605642d885af007a008c1ca839925fe102c1de83a11afa39e4642823508422e2a1d0c36d06be06841de82bd07e1056601e81a1039e15742ac854b06e20db41af801f004649cc0b180dd03fe0e841d5839507320ef415e81590952355467a8d7d03960aac5488b0501e22772254c36d06be06841de82bd09522cb425881cb1a3a0aac67d44b195322cac04d899c89530db41af81a1057a156493986ff095212c46e88cfb1bb216f40e5864311a912c615580f501e634740e589d289531c0437f842117e62c0c2c78bf482b30db41af81a1077a0af42a581630dfe0dc41b38d711a8e39c44dc82ab02b226a431f88588743008c0bd81cf07420ef424384a91ae2489c02f8e7509aa1fd2254c1a107420ef41ce841f86e20db400f81ff15e90e862ac854b0942008c2a5803b0aba10ec1d04417a3a62f5a0e7ce271cc2105c72e85f300820f942dc87010dfe1bf42ae85590aa6102c2588e63039e0f4c62f88ef241a31820e7c4b11cc6107c6f6855d0aa6102c73084171cba17cc2dc81cf008207845d38403095112c620f8b2889534ba469e441f882e397402083e51cc216e437f86fd02f2107c73184a90aca1f141bf83810ba611ac6028af68953107c73181791cc2105c72e85f300820f942dc920b0dfa1bfc020846b0c62181496c8e6a883f05e473084171cba17cc02083e50b72183c2b28bed0f8a20041c085950c222dc220bce27039e30446f6817900821c0401d86ff0b5e0eac2d881c31cc216e437e88170aca1ddc3e2818103060dfc1c0828d0ba2174c235863519ba185473141cf839e39842dc822f1c16010401d87010dfe475c4058a75038616c472e91eb0be6072c9748d0d1a7a0054713819b0806148a0e7c03d1c1605ec73085b9102e382c73085b90dfe1c0401d8041039e16c40e185af0756389c20b8e67249e069c1558dc8882f05ec40b8565249e1f140d38381054a11c43868e62839f010472e83e51cc21c0437e85530a96073c2f9803718c2489c73584e10d1e31620e7cdc91cba382c73087010dfe0db41af81cf072217cc01b83bd1cce) (ReplayFast.packedGroup 6 0x251454e88ed0bd2250a54ec5e10bbe239a54cc52b0d5a1baa548c34b068208324a2c94512e2178c479470186861c02545c34b12552a263598a878d6e181436a4937899e24dc3694a7787da499c1d283a9028b149c0a248b3813a026c4594a7186be09124e9c017044a4ba444089d3033d29962b184d718020ffa525d2050d89283626a846693db001410582090336067c4dc831313d9274e18989d2940700042b18afe93ff082c10489ed867a274e12f8044938314440a349bb8f7e0e024dcc19f05ba066a254c4a9173126ae00a81f3033926a61dd837e9103089400b92e905ba067a43bc8771106173c440463b804a18ea4b0c01503c225824b6c8e3115601ac441496183360c6c0ce495b804a0ea24a0c223041524de18c820a91c30c4c10544118ace06fa206c4110aa2103246cc8e1126a23642e7893891c323842e885cd11c5238647085d312dd1cae39587c6925b0ecc1bf492b8a6a1bba31fc90d0c8218fc483490d921a256c32289769253115c06e49278132221247ac01d03d206e2477c5871b6d2396080803491ab135459e48a98b5a0802443c6d912b906c60d8820910e21c34133804490e70ec41c04871841a0c54104486f847609a4104485d8a6a1bb242cc321041520fe0bc817b00560b3c3d9c7b303a520be230826f0bfd204636c864c828b12e40a247fd8db225a23fdc2f304151fd6465869111991e0e2c380250f051f9e104833b0faf0b5c3924783837a0b5c106833b0e671ccc106473188420fa439880a88eb308fc1024741847e0832399c2090e4b099418a80448e4322a403588e08e3b1d243fc47118be622a2386c1b90e030cec10646ff843e082237ec0210d791b862ad854d02ee05c40b9817502f205ec37e800700161b846c48de11b72282c6988133110e226408080f1029634044518d5d009a127c1c880bc8dc3156c0b881730aaa05d40bc86f10dfe1c043708d851ab2052c44c888901c611f445f47019b661bec67c46ff8de205dc0b981790dfe36cc6c18d5314161c0469346ff8de205c40ba81790dc2361437f8d588df705dc0ba801d0df51bf60bb817302f61bf4505870d0e221c7469387250e663404390801510de0042399c17702ea1bec67c472582ee05cc06388730266360a390c1331b111c7637e817302ee282c386871102f636e43788d528e2305cc0bb8a0b02e205d40bd86e11b1234c40998887113204040a587108dc305cc0bb8a0b02ea1bc437086fb802a1bea388c17302f636246ae8d010266005443791ce8e1b05c40b9817502f61c346c48d310266221c44c8db90202052c680801b1ab91c360bb8173004200743708d531b06349c67c87018266031c43946e182e605d43708d2319e635440998101110d1b860b88173029622643708cf1026633da370c17102ea052c44486e10202349237ec17102ea05e40bd8de11b0a1bf4010801d1ab236cc67f86ff8296040444446fd8dfa05e40bd8de102e2004437888711ab2052c6d946fd82f236140bd8de106d605c40b9836506de0d740ba80050de235646d9814b1132222409981011a56004c67f46fb83c2012a378c17702e21af2370c17702e2052c06388748db71a5c1c146bd848202ea357c3f307051a5e91184668cdb124c91d465d838a069461587788c93115413192ac8c77161c1d2445d88ba17ea318c53302bd17de07e838f0ea21f4a2fac52f011d176e30682888b630cfc29681608b3f170c64e459b853e0a122b0c60d050d157606980130426021c2acc321256d154e06f82610411152e25d86868a8312dc25045238a7a14fc2a08691065a34b2270c2e50fad0b3616686130ce9133e19186d2898f09bc06f447b898e12f433443878c0e0a741424375898e04421b8c5a50b3d0db6586810486cf15dc0cc435f84120cf41054233a48e1d2c0548b4301f900de01b8cda828b00dc4ff40b9806e1ff204bc0372569023e01b8560808b00dc1ba404189220e2201dd231070100de022803706f2010401d922a8093132c61c404787e600f620a83ec806f010402280b906e20d7c01b803d011e091410485530a9613941f784cf041a0a04933866d0c0e182c119817b0e0200ec37f85af07e6083c02480470b7e249c6b491be811f011401e85530a9610bc34b4049806e011c2df837106be384c0bd85650fee023c0248244811f011c2df80371c2602e48eb925b0c1639e436c820d05d613643514049807a011401d842f00464a6a01cc2eb041900de01e80b90076009401b8387041900de01e822f048200dc012804501720de401c80110c0e182c04789ab008e16fc37e85590aa60db41b3801708f62e9415180970d7601245e886d9238a0a3c6fd4097808e1bec73f8d791bee1b640bc8817087e270404b800280731c848dc80b9050200f4012803b074e00e4390814483130dcc5774145809202e402386fd0aa6181c58792d304fe09e495881450e4a19146d784d9031100e639080370172011c35d8607161e0a048dc8e7f007237521cecbd113da038c525418999662f6c0728a0c822b046c5314037807a00940228379006e004405c80470c162c3c1408e792372374401cc495028900de023839d048226ac01c8203006e0114047c55d0aa6152c2098c2c806f012401b86fb0ab2154c1b8836d00c6004c00b81151a2a38bc6d0847d08e62dac50189c104aa)) (q (ReplayFast.packedGroup 6 0x5cc3818c1d23fa0fcc4c98180855301a401d8d8d02ea05cc4e7817113ae045c08c89f3000a0aa437081770406022c1f98c1c855305d40b889d702ee02ec4f281a381323542064c3110d8900ee0ba81710192275c0b989cf00d2045c0ba817113ae05cc4e781a3000a001c00b801300120aa40ba8173139e1b843bc80e700751de61b5836506de05d44f482a30c0e09c43bc8db319f2268c0fd82010b022f824d1c36b06ca0dbc1ae817513be07440e28d47161e36e23bcc17513de05c44eb86e101ea27e4381872723fa1de40e189af19fe1ca46f081cb055637bc4d18df88e531ca40df49af8dc21c0c8fe817702e630740c283f31327083c0454779806a060c67f47298ab615342c2858709490aa63708d031bce36f43818727006a070c0e281d11c0238a42c081bf054a2e0c24383a71c42126415d8e34831b156c2a6817702e2157c2aa822f013206320d1c11913e5032603480130192340c0808dbc831b02ec6b240c9800a01a400b8013034600ac67c8069000a005c009818d034600ac0648d010ef205dc0b8805d13250326394800500d2005c009818d01c2038c1c087c70eee061418687bf2366068c12b802b059e1de404a805d19ca059c064873f06aa0aa48d7409582ee05c41178095017633ca4d1c36b06ca182c2be8287054615d433d85b28e53001403480170026068c015818d0e52156c0b98555134609c452380e508fa29a24d1c17102e6288452a81230ef1264e35e8cf28ef31b840bb817300061c0c60e87c723fa0fcc1c0808b01ca083c0c2472982e605c45108a4f01de33e20d1c18d0dc20dac0b8817306de2e3c4dd8a21146a07ec1008581034606ac52780ef0e06024c4ab8d528a83181c14341a382e605c451081770176291404c8cf30202354a0c6ccff020236ca034c36b02ee05c40b9836506de0d7469a854100d226445108993152a34940708b8f1552063469540698a8234d4370836b02ee05cc1b2836f06ba34940348119130e2dc44c98cf1024600545b5870280d334942a0817702e601a44c389af0e5203844d38271134501a669285411a6a0dac1b2836f06ba2ddc4c989f71a6201a45b78b71054a33c40d180150ef22dae4dd8d2a93ef15044c98d251a6a0dac0bb836506de0d740ba89f719e21bec0298d2b171e2db40d58b6e93ef34945b58540937747648fe838101ca060a4c9c17702ea070c015805319e115060ba8173139e01a4394817513de05dc4be817113ae2ddc4f281b5000a153469382bb1a9226ec2a08992937705d44fc83a7093234e24c9c17702ea01a439489ef12fa05c44eb8b7713ca06ac0298d3513ee349423b80e717160062394c069000a156c2a6817702e205d41528d270e52070c02981bf19e216142c38d49094a34e424c8993005627e2394c1751a4e2dfc0348d35171a07840c68cf11a4a040401a89e90e52039c4dd4b8d82ea05c40348d350dc20dac0bb836506de0d746958d25171e25f44eb8b8113ee039c0c187750e26024c5c68d22971f038c0708446971b00143784b7f82e205d454a80ef13bd01a60348d2496ef00140bb817116fd01a60348b7702ee05d402980191a6a2e044fb847701ce2e2e6a2829f13d12e062ad855508f901a65bb817702ea014c67880190ab6155407180e1170200ac0344b818ab605dc2aa89b513460a7c2424b7982ee05d458089ef0056269a5bbcd310012001c1b5836506de34945bb82a51a4e0aac6a4860b050e06340fe871b05452dde0e1800502ee05c40ba8b7712fa275c5bc8b7f845e026405d8d2296f334d41b5836506de0d745bc8cf1002a34ac0d187810ef21f148fe838101ce060a5bcc035258e068a5bbc1c31a6a156c1b583650aaa0dbc1ae80e301c2111c695818d08fa2f1a5b8c0291a6a0dac0bb817306de05d44c389cf005628d45b6822f16de0a940d581fb1a6206340d18d25148e1e040728bf896df05d40b989cf02e2288452780ef1a4d2db60b98171144205dc4c380050176291404c8d2296d704046934b19946a045c54a406988fa2c62033c17702e6019c034898696d30eec1d88d0685e3183417886b096cf0b7416a81be96bf149c2714b5d89b211a25adc507028d2d3e1e2801f0749117e025805108be29025a6c14b1f15264e4c980ef13012d2e21383b10715129e16984b5020e4bc406744a3894e151c2514b4381320cd40ad4b4185ae097c0d581fe967b0b4c33a4b3b89b2119a59bc4bf096e0e9a0b2c56902c92cd62a28551087508ae28384e4845308a4115804496631194596d22307012cae21783ec8c03180465492ac8973161c012863b075212e41e94b2984ba0112593c58524f92c96249846496471d243e34b138a5210f2587c581037d2c3628992b6961306fc1a189c985aa00da39ac7351055104600e801513920b7c16c841103392c16112820a9393012c4e492dc96071b3c36a85450a0a1bbc35b4aff87a60e9a476c50f0da5239e1a6853902c522f628286d291670ecc720487b884e390243cc8ed0132231a050c0a1117a22cc43a40a191ce21e4050887a91cf026445988e695ef082c1068223043e2bd611f804492df08944b7497188aa25c2579c5770bf12b5e54886ec92e3192437f92ac92df0824105835f13a524de2878936923324644b8869112dd2a7e23886da953b25a408d88ac928b1a4434e89649287) (q (ReplayFast.packedGroup 6 0x1f5e19d819f0fae32222cfc06108362f548ee859e93ef083435b82430ddd279e239846693c316e45f649b58e8a1dca4d1c013239d2686233925d0d41264e35a86b10696284a495d26505f6082c12e860d24ce264c35b80451256266e15a899785320a124c9c35705f22a445444709a37a2ef4955449d8b724492032c0650aaa153427140958e121fc2034c2150301019604a806907d6132c02c841502ee05cc91d849300ca021c6934065870a156c2af8d271b7a004c1e58cf9076601920c6c17702e6005c0434095812a063424e89e892e708bc349449d82ee05c437e418d812a01a41f5817702e6021c00286f103190db624a89f2831b02544fb855f0a9a01a421e858707d605cc0bb8087002e001c045837906d60d942aa820309ca18342ed828b0ae60a8c315809f8576316a04ac06907d6027c595809500ba357204ac06907d62cac4f4836f06ba09142ad836b02ee05cc2aa808b010e083c0028017002607ec23e80951aa2361467b81c517ae4954920409582ee05d404a8d591bce33fc11a847315f2279c01589a0812b05dc04a818d133626840e2823519e506360bb813d08e608d468181c5132d02560b88095027a11cc11a80931a060714547409582e205cc0ba8095038a28dc4f08a9715f20db45c7818c812b05c4679809501262a8a1b6c17513c22be40168094813f01a41f5809f1c0a156c1b5817702e6157c2aa836f02ea018c0438e21002e004c0fd8deb1b2211f468383cb038a11cc01d899b005a278204fc0591a7101a6034817702e202f401080c1045e268c4c883ed07e605cc04f8973093a282c1b6820f12fa2da41bf87bf23820e342498db9043626d224ec069132205dc0b880bd13461274010899292e7027c034817702e202f401089a313220fb41f9849d1c0a264c4c88d0702ee05cc505836d1c4237ac1078b690d791de614f8c88813f01a40bb8171017a12740108e0d1346343c4c88e4307da0fcc0b9899314160db47148def041e1de2034c49d00d201746b74039845e00e2034c3ed07e61274265806912e6015c69a8a0906fe1f0c90b8467013e3492504c36b02ee0dbc0ba83ab07620eec69c8cf10c76007c029804d002a07f24b9c3ed07e6156c2a6855f0aaa35944b98a09070525ce3e192171412119a034c3ed07e612742ad854d02ee05cc2af855502ea132c505805d1aca35cc6ac8973148e299c62981c303a233cc034804a94cf15542af854d0ab635941d583bb139e33ca523c5550abe15342ad8d6500c6004c1e98cf3077600ea4b9c5550abe15342ad8d65000225cc504c13d1aa1273e0bb8175002601a402649bb8b7235a2032c065007512761bc855b0a9a0d7426589cf137612742508a4714ce16042bf86ef14d2125423487f1238228245548add17e20aac7024aa98abe0dbc2ff84950bbe281e0b8817517fe2b9c0778a06941305c40ba8c0315d203bc5044a698002373c6e089e51885299e1bc89bb149f15d411b4a478aea0dac1ae82bd0c0e49ea522c24524c927de2a6855524ca139224ec49d00ba35ea24ece350ab615341b5817702e2157c1ae81751322268c05e849d0796393c68d802113ca0ecc15e8dd717ce2b3c07789f893e716fc5c449e980b2017469149bb93760fb41f984cb00b2351454f8d348e331c640d249e58922124c6eb49bb939e156c1b5868507da0fcc4dd817702e6282c2ad836b02e2157c1b7899113461bf41e581fb0bfe16d24e7c3ed07e60de42a6836b06ca155438d857d0c1615cc4d385771376068c1b6834f0406139415185da9377132c4dd8e311b4a11cc36d49bb8aaa156c2a6855f09962a7c02e8d64936b36f46298db2936716fc8ff49af8756070c2d949a78abe155420949a382ee05c492b406793be03c454a406582ee05cc03389b300ca299a4cfc55b02ee157c0ba83c900a5264e02c8d311a7234fc2ad836b02e205cc2af836f19e207fc1e881cb076e2c624c8c17702e2261e011842f017901a600f855b02ee157c0ba83c900d2014a4becd031bce1974700477987661af60e28c52869f05dc0b88173000e002c1a7808686db05dc0b88173010a022c002834f87d602f2154c3b30075086e67c81c51b65073635d92cc834705dc0b881730176030400283eb010d04f62ad854d0abe15542398d64813f11cc69a406986d60dbc100801d03f900ee0bb817302ea00ec4c3897d00d2038c5c089b480d305dc01d817512fa05cc4c380690026005c1b5836506de0d7467b8ce71b1a361c5c0809f136a13e4257813d02ee05c44c8817512fa05cc4c38167022e1de44d782cf039a0c240828157846202ba09ec34f06a20db409e409f800a0dac034836506ba0dbc00b8d87002633dc01d8d8d013e07146c581cd02ee05c44c8817512fa040c6738173130e059c5c089b509f2068c4d78309027a086c1aa81570d79068e0b9817102ee00ec4c88117130d027e0bb8171132205d44be80ef134e0d941b5836f06ba361c4cc877903f606ac05d899f013e354201dc00500d2005c009803b0552264c67b802b06d605c40b9836f144228d40fd81a30356293c0778d82834705cc0b88a2102ee02ec0d18a44932701a4009803b19ee0aa4015836506d6005c1b7835d1b0e3634002817113262a540fd877902ee05c402e86bd8d7a35424c9cd8d06ca0dac1b7835d1b0e045c3bcc6e102ee) (ReplayFast.packedGroup 6 0x5c446281730f520ca4193832d154a2ad43aa898b93161b062a6835d0d81262e0d5854d06d60d942aa836f06ba1b4c36a864f03fa1bbc330885e8d831bbc36086ec8f530a5408c817702e226542af836f0f52096c454c5ff15d5213e3628aee8f530a5408c816707320c0c3d787a9109d229e07189bd183a11e2427c2950606040c17645ab8abe0dbc2d592ac8f3f00b422581090d3f04cc068439982e21be437b8aeb03122bb214ac4b106d605dc0b8816702e60d942aa836f1452262c1958399150a1b54307869f0c4618845248a7b05fe0b2c07284af19ce055c51c81891502096c05782310f3e042414a8029005a05f44548a6a82af00ac12b815702111a7e2aa836502e60e6454286d30daa1814307817114520cac0bb898b114e12c42af836f15060b4c25a89d5255a2a0412d844d14c21a7c18082ff147e29243158573109e28e4015858f0cf2212c14f871f045a018c068484f86d60dbc0c381fd035e083234fc17302ee262c12d84b505a61bdc307854d02ce0d743dd884f0d3d29860b98399150a15541b28a51950e1b4a4eac1730aaa0d9436986d50c0a229c35b864f8a9a0d7438d86ee873305c40b98a29065612c4182839915060b4c25a864f0d72183435a46c18c121ad234fcb3d0c7a1bba327c17302e2040c2a6855f06de0d7473d864f0dd61d54360858b255a1a7a360c17102e628a429286f502ee262c0b389d11502096c22687bb0f72213c360867893a3157c1b785fe8c9f1bd40b981771316059c2af863d0c9e162c33b884f0f76094c12d8a3f19922a02327c1031cf605cc2af836f13a10e6635c81730962040c2af836f0c9e1acc73d839913a34ab4739869f8be62a021ccc1031cf605cc0bb898b02e228a44e88a810b9a173c1cc8a3f0b6e347c016802b14d616b451c45b782ee157c2aa817513aa16dc2d6869f009516de0bb836506de05d4029804d03ee16da4eac01b1afe052c6ed49d182e605dc4c581750312169c51c80530056347a327c6b90ab615341b5835d0c9e1bac34286050d69193e35c817102e628a425881030c9e195c52880ef0d6a376a081c54d06ba1a2c3768102939b05dc0b8898f04b62b1a406c17102e62b2408d8a60822b05c40b981148d3b05c40b98175139a046c4ea462f819a04cc08245a9823213fc57744b182e205cc0ba89db02322742158c6f705a612d431786768313157c1b785a92559040e2aa83650d161b4c0b881730eaa06245d38a5d186a13fc1888ac50a4a0ce40ba89f502ee26c4379854d02ce157c1b785ff1862178412d844d0bbe12c460f82b1086a10ec048869d0ffe1ed43dc871f0ed6033c081815a8d3b12ac2598c290722304a158c55506ca1a2c3698189174e157c1b785ff1862177c0bb89b104b6178436c8171158a05cc52e8c3509fe0c443468525067205d44fa86f302ce0d7434e860f175209140d0880d162206ac5f180ef058a1ebc96882b0901b096c01582cf0f76203443285f30d912ea60bb89b10abe0dbc2ff8c3104b605cc52e8311122e05d44fa8171158a1b840b38091132209043b68ba90be6205c92791af1c1a1c6c70c469d8aaa0d9434586d303122e9c60f81771362157c1b785ff1862096c0b88ac502e6297461a83110d1a149419c817513ea1bcc370854d02ce1a7421e809104821db45d486bb102e47cc70a4ba99c8e384441680f11b9d1db607782c50eda056a34ec42f0d3a1aec6b9814b1b9d1a766bb814b1ba506260b881730d3a1a440c44ba782e205cc3478115822a2b2a5d2c49117d12e865b587d307152e7e59b808e972f0df4494c7bf0f86470490b838b0092119a2b0c34b048a161437743b984ba08b2096c473025a132c08d83ef07e60e0c58387c701e21d24074412d86f22e5c0a6814f08e6119c3f887f30fde1fe4412875f0e8647641c08383088a0fcc1f68415025a04c409b811902663c145cf8b6b08e6119c3f7874301d60fb41d587f10e960de46ad8d571f6224a40098e9107760ecc1dc8fb91f6a1fb42c092eb0f4a121c14680fb054a0b042b082af13e63f02494c011011a021c00e822112512e7e0808e910006004c0bd8011003a3ec2096c12d01da0bac146820d045e4a8c2ed8fbf0d263f025cbc001172d2e6628392b6972f04947dd84730b72486a5c8c00b074a0ea41d5848716612d565a69002814f15a42ba8b930ace002c5c885a502f622fc0538b968b4b2d645aa40a78ad215d45c984150ace002c5c888bf014e09ec2b385751722244c09381190416252445085598a0e1562053c0010ace15d45c88905037e07042d281ed03d608bc1d38921021a121c446846501de1fc475a924712ae00b40538f9e972f105486a9071171a052c867842f1f612e4e29b816106ae0d641a2833f05460a125c8cb3709012e3e0308b8d2046441c871847314ca32425c6c4d700c22d64532870f8e1e119a5c5c14b1f752e267528be91d992c3e177820a95ff2c3c57f4b8382da05a424980f897031d7c0954b7f87622eba5bbc24103792dc617086270d112dbe13380de96db01740014b6b82f6000a58cc06117b929a62e0805f14d12c3e1d3845307512be60bc8a6d051e1594574c5c90c352aa697e838895472d7426c9284952f0fbc547c45124cd29a621091ee94cf14e43754a37853e181c31c4a09848608f402242118a8e15241d482110745)))) (q (q (ReplayFast.packedGroup 6 0x40c370854d02ce0d942af855506de0d7405b8807109a218c2ff86ef158e18f433a860f0daa045436385c523a902de2698104815704dc0b88135020a05cc09c80b70156145c28d8ac307321d5209bc171026a22e40b983650abe15541b786f90de61bd4563875515964ab432786d4816f05c409a8173143e041434e81030ab60dac25784ab09662b045618abb07321d5409b89cd027602dc343868916e2196c3108aa7155e045418580e105960ccc40d40b7826e27340b88ac7073204e40bb898f0a9a0d942af855506de0d740ba858b0b5a2a4c01582cf01a21cec3c481d903b606840be85e10bbe2a8455f8245072202dc21a820b15120fbc1168d1f0102012a09dc17102ee263c0b98a1f0abe1554031806d08262af209bc55f06de04da09cc17102ee263c2af836f089a112c5638abb026f169c95640ab820a05c40b98135143e13cc0bb898f0d3a059c2af836f100e1edc2a1886324c24a4c391875b01562b1c95681890b4e2a4c55d8257059e1e7a055c10502e205cc09a8a1f023e13cc0bb898f0d3a040c1b2855f0aaa096c09b860f0daa045436385cd0b9e2af41ca8139154e4a2c055413982e205dc4c7836b06ca269c03180d100560a8c0c38a92826f05c40bb898f02e6287c37083650aaa032456586d50c42188c5608aa705960c243cf88a6826b04dc2aa836514a205dc0b98105023626144e88a5f089a096c0b881370eaa1bcc09a851d0d3a040c0b381150d6613c473d85cf0b9a17cc51e8a571ce604e440682d3096a1ee440386c3109a19e209cc17702e626142db8d1f005a00ac52a85ad146504de0b981050236157c1b781370bfe297a09bc105023605cc0a78a43026a05dc4c2851d0d3a15341b2855506ba1bbc37681390c7a182440684b5027613c453186d50c1e04dc59e865f0cc2210c52d8a4d0ed603d45a1414f826a041428e811b0d3a15340b983650aaa0dbc1ae86ef0dda18f43048139101a12d409d84f114c61b543078137167a197c2b086611086296c0488a4d0ed603d40ad413b820a1a7425a82d302ee05cc08d8985089a1be428e816706ca1554403884d0cea183c36a86b4827315341ae86ef02ee05cc08d8985089a096c37c851d0d3a0dac0b383650aaa0dbc32b8399149a296c07782c51b9e12ac2f98d470cf61b546e98cc1022904de0b9889d06ca155427884ef14c6296430e86d4826b05dc0b981050236261444e869d02e20d4c19c8151029a0cd41988755148629344e8865714be203422684a70056262c519410582ae157c1b7835102ea055c4fa8295186612d41698441122e05cc52e8177136205c4562836b02ce0d942aa836f04b611340a983730da61b543028137020a0c24186813502722f145ab92f30c5600a40158b11030e284493d8200826f245c0ba89f502ee26c40b88ac502e60ce40a8814d066a0cc43aa84a716fa2f8c327802900562d045884105829e113412d87b906aa04dc09d873f24be03340a58104829f096c0a7415384b612d4169831107e2053e0aa8153029e0d5439f925f0c5d0fc618884ff089a096c25a82d30f72150c0a8814d0e460334099873c852b11040ab817513ea05cc52e8177136205c456281030ab60dac0b383650aaa147c14a82cf058a0b2c5888be3178a062432b8c310eaa113429284b10daa1a1427083730c7a304c27f84b307e112c60ba89f502e629740b88ac502ce183c3138623184e0dcc27c84af149511060ab855f06de1be41a8c5ff18610a560ab853b0a3e0a540ba89f502e629740bb89b102e22b14081855b06d6059c1b2855506de0d543d880af0e7e497c22092e70f12304c2588b110056206461383510daa1a241b9858b0b4e13fc36381db186205f422685cf01a22d5c031822c8963055c29d851f052a05dc4d88103031212c42268c308a7705c4562817306720cc43aa865717c5147e0b9815714ba05c456283650aaa0c241888bc5137a0dca258c17513ea05cc52e8177136205c4562855b02ce0d543d8925f25ce110460984e106a2309c27c84af01c61ee40a781048883497c39f84b30f3d0d46307862106e613fc362429582ee26c412b825b162206246184157820605dc0b8816702e612c414a8119060626540ab853b0a7e14f425784ab096612d45708ae515a22bb41a883990eaa110428f87bb04ae096c54d85ab15d5147e2ad8171059e0b2c54d8aad0c4e1382220c55b06d605c443688650dc618f4342860f0c42213a1ccc54d06ba1954377435182e205cc193832d156a195c3aa415782e20a5408c8177132a0c0c258836b02ce05cc1b28351153600ac12b82cf07321d544e88aeb0df211340ab8327156a195c576858f0a3e4bcc06880e10e762ab494e87890cf2211430784408a3f0b3c12b802b02e205cc1b2836f00c601ac0998395021208b43ab817d0e2a21120abc2cf04ae00ac1aa81570e7e1a7a1ccc4b1059e05dc0b88119132a095c015830302ce157c1b786f3065a055c1aa81330e7e034422688a886a305c414a811902ee2654258810302ce05cc1b2855507321ea41a882c505a60b2c55a8aed155a0624575844d0cae1d5436f863d0cb62b9428f86e310d6201c2d489bd8c461b5236fc17102e6046432b875502ee265422683030ab6059c4e38c550b522bbc359860f1d061b1443186df100d195e2a6835d0cae1bba3d4c2950232) (q (ReplayFast.packedGroup 6 0x1a742e185bb1fd11a767f785bd1ff519de26a85c3243519d67f285bb1fbd197e23b8f8a8cb711dc7c646558d5e0fba310c5690c420fba329c3b3038a111a328c9290701193e11387fa8c5f102404746298aaa13940554627828a499a310c40918ad187e2a384e48c3b0fb493383f309961b6a2f6c7f91675177690d81590b8b132c1f983ee8b6f11dc14791ff102e05643a2877707e603b453681310ed116ae23884731f3116a624984710b45169e24985a388ca1fc43f791c123b20e0c023838e8b37499c1f684cb07e62a7a2c6c16d0ed9154e2dc8708836305dc0d8453f80c22cfa14ac2d70529062625781888a7b05bc41f41138b72044a29dc5bd175910460f084108a4715e43eb451f867a274a28ec1790fa1146e0bc8712896712cc3144519847e1c3228bcb6f0aa513ce3c188ee89e308ec37f421d8026087209cc57d0271032627f80c889df00845bb44eb8af228da0b2c00702c913a6303899a89c3181c2cd44cf86961bba263c4ff0d8d040e1a081028963161c4ad44ab8afe2d3a253c34d14cd11e62c392ea88871184263437585ce0dd2220c34115310fc628784ce87a3144c50743bf88e232ec2488b8487330eec1c041dd837e07040ef81dd15e90e56177829b05090dce171811086ab115c06d43538aae104a1a8c38307e60fbc5788fb686230c8c169c50b0da50b361bb85870ae50b2e213823510590ac61778a08852b0d0c15e41db89d6151427441d988ea486a0e6c6070c6d059e28286d0826b0c6435386d0820f3f7420d8fe682071ab405bc52b0dd90276055817102e628a4081817102e604d40e68a2f0dea13c40bb89831446110c0b385190a861d6c0838a2d0abe0dbc0ec80b702e205d40b989cb026a073451786f502ee260c511844302ce150c3ad8107145a0b4c0848723100e218c370825b01a2033c02b809d248628643a28203142e0c3c2e786c91012184407641d982e205d40b989cb039a28bc27881771306110c0b385190ab6157c014802d1442076431e8831056107662a6835d0ddd041e09a817102ea05cc4e581771306156c1b5855f06de195c1cc8a1d144e0b140798107005200ac0168a15144216b41e8868703fe160c4ad41cd86ca155435286d2820705cc0bb8171130602ac51489d1145611340ba89cb113615340b3835d0dda1bbc35586a50c7a28bc27881030ae6194c32f8661145a289c50e851701e60ac40aac5f31b9d040e0b88173145202ac2a6835d0dda1a9451784f10dde18f4355817713062744515844d026a05d44e5855b02ce157c0e68103145a076c15881d90a2e055451391a51441076e0b88173015628a44e88a2b0a9a0d7437686ab0d4a28bc27881cd020628b4377863d02ee260c22686f9026a156c0b3855f0b1a163c5108a1503b621344038517234a289a0edc17102ea05cc4e582d3059a19d450d860f031e15ea081c17102ea05cc4e586570732040a0e6c54d06ba1bbc31e817302ee05c44c1844d04b604d40ba89cb0b160734510802d02aa076451686570732168c50e8a2700a603cc67c41d985a619da0aac17302ee05c44c18175139600b412d8155109907362c5817102ea05cc4e581771306226c2a681670abe0dc42d08a15145a0b3c01582b10cee145c4258a270e3e0e440678091087906260718157821211e4949875282ab05cc0bb81711306112c0ba89cb096615342af873f0f5a033c1df8091070a109c21e8a2282a748043a1870282a310548f7414f86ba0dbc90a403b879600ea09dc44d019d04e62ba867b0b5d04de41285ec822b124495241058b76073205bc5ff145502ae0b88173020a02ac093812113a228ac44d8175139615341ae8115026e02dc377865f0e361984081ca27143a03cc6e785f31b9502de09b860f022a02dc0b981050156049c0bb81710242260c4e88a2b089a096c37c81751396040c370816706ca15543aa8a89065a1b4c73d8a2f0be613c418286c51ce6218c43285810afe201c3dd8e1d1caa12ac25982cf058a263209bc1150ada02dc0b981050156049c0bb81710242260c4e88a2b089a096c37c81751396040c2ad836b06ca155436a8137145e1ad43aa84f1060a39ec19685f3027239cc25a857d0d0a28b208ac0b702e60414055812702ee05c4090898313a228ac226825b0df2226c0ba89cb0206156c1b583650aaa045436a8a2f09e20c1409b87550d660cb473d85f31ce604e425584b3096a289c5108a2d0d0a16843288572827305c40ba81731396156c0b387b50f72219c16282d30dc62874516863d18a904de2aa83650daa1b0209ac17302e205d44e584ab096a289c1cc8a2c822b02dc0b981050156049c0bb81710242260c4e88a2b089a096c37c81751396040c0b3860f022a28bc27883050d8a218c40384af095612d45128a27145a189c1cc8a1b0eaa0b2c291411582e60414055812702e2048444d83650aaa1b4c30281150c5615ca08ac55506ca1b4c05b8173020a02ac0938171024227445158a8902e605c450d855506ca1b4c30281771306113444d8175139615340b3835d0dde18f42b9861d0c3e289451684ef01ca36742f982b0815705dc0b8855f06de04d44c780ab089a17fc56340ab8abe0dbc2ff810502e205cc09a8a1f01561d5408f86e1158e1c4c2ee40ab820a1a74055880d096a0b4c09b817102e604d450f811f09e6) (ReplayFast.packedGroup 6 0x15a417a828b13370d0c10648e1a4ce0fb4293850309c9212e216862e8ceb02145b2808c86a304b41a88674902b0fe460e470d82e605dc04246c58e1a3ef2355c31d0636288c1b1831d0636037404243518b560d422d0c3ed0a5213921a8c3510d8a0d442d08feb1fee3e643558faa8b430d442d0881483770aec0dd48458ace002c13a8b6704160c6c151481593363eda355c3f91ca10d461a886ab1f790d4614683511f6a172c7ef435186a20a342e585a71f511d5e18d88e08d5b0bd435643518af63eec1a887571f8215a432782a305f60acc1454757851a1aec66788390fee2c947cf43519ab20a342b3800b16ce0d447e08567028608fc40a43518d7612b466784cb10721f141a846a18d761a82362c6c51f6919d62d586748e77032c0c1877523fa1fdc5f683d908cd1c7e1a180368ceb04b433a86b30e1a16863ab8fe90e76168438f4757851a172a33ac6751fc2169c7d54675825a0a344228757109619d23abcfdf0eae3e42425c5a70b423e243abc9b107061f1c3e187c50ead19d64228a3905f605e42ee85a30ce921167d8817b1096211251ec007051a47f48ec81850706083c1f983ef10ae023251cc20b041a0c6c11082a306b20912096c5ab025928de2e0895a9467284c3584a2d87663072515c3ef07da132c20a8469246e0e22513c5bd12b528962de83f90dc51f5e2dc87d69447023422d808494430cec022462f880e18ba50fc33b067a23ba50ec317256d286e18c8b0c943312647df45f5a4ce2a5c2fa4a11803a06fa4d3c52d02bd245e2dc8564913b30242da48158c9e011411d8bea8d5b0bbc356823b00891b7e22b843c8d5b0bbc10482210089050e2b3820d041206f40e081eb0e021c92096c6ad028604b444e812d090215ec40a86df117120562b4817914221f1c3e187c50eee485c40a8565122e0a3c57c84651f52269c24a8ff8942305e4508828f1f2e285e2dc85dc8dbf15a42b38a17051e1b7c3e387c30e92485c07584650202121c24a89a70e123a7a36fc28f004a0e0c1c083ab08f2121c23287ef0e861b7c075801303da352a50bcf931f2e285657887c3242e05fa508c0250ace0e0c1c083f307560fbc1f684cb085248bc3ba8839030618640e18671037a36ec2da46df8e860a3c07586df02023a6a4e9c5c10ac9274620a87ac92530ec434bc6970701050e356812d0286227638686ab82f224a42ee41438d5a04b40bc89d10d563f6c2e081428f6b05e42498b25113a274c3da46ab917205e4508817909261aac44e4a118d4e22724e9c3b116592746356812d02f2274c7c889d11fbd283e3e287f713eb0e0c4eac5c508cd274e356812d0b4e05e47c48fa913a316e432a49cda3b20e624e5c4d707cd271e2b485670cd6199c25b89c6937b26f41c149c78a62127a4dec7c3242e2c924d8c3f307de132c23384ad0fde174c690473da3b21b7c1c14621a4ce2a5c39e8620934f0aec1428bbf24e203d455545a19fbe124c7d4412d934e04b47db857b1f3e3e2c7dd83f9160e121c24a85a11f7d269e0968fb71f6a266e7c5899b1f3d1ef62de87bd16a1266e2498b0707f23eea096c985109635640d08c651f7a159c7c584810caa13cc53b823f1f3e057445f812d132b029c2bd498f83da01422d0c5690ace11e42d0898b857619aa4c2c9851f6919562b287c50ca926162d38f9e8cab19540ec46ad8b561ab24c1c2610489256e03091d4925316e47fb49178b723e5a433c179102e1ddc43348a98b7211c47fb465f8cbe3ef2433c1c517ae1da453a46c59fb61b147ef483f8b7216fc7fd473d8a6a10f2356c83f10ce1ab445488a702f615a42b3873b0aca205c5c387c5249e121c1c0873d07563f9c1d3870900163a5c14381c5198522a645488b9914e22e439d8fe891731b147d248a982f62274453c5c10b723fa244ec73b170e124c7ed489b8aca205c3e2921b07060f6c001486d89ba0fba435c7750305219e41f886702f617742df85b90ad23fec327886b08ce132c1f7886905f61ad2435c7f12366499417d822f1a220a12433c83f10cb05ec425884f8aca1f1490d865589961952425c5b91f7521162b2921b0f8a132c1a88fba907f3ec441f879f8f3e3f1241fc83f0ea5210e280850907dd20fe2dc8fc69063125440dc8190ff220f240cc0610005203626b89e68f3f1b147e346ab8d561e7a404c1790e3e2e1a355cb07051e1aaa403c4cb07dd1a9e3538f928ff749643fb87ba8faf47fc2b2921724b21eee1c787b7882a4a623dac71f1fcd1eb61d887a99c8a0e023cfcfe90e3f05e438f84648f070bec144477b87061efc3e191c1242e0e3c02484628edb07145eb81a50ed3083c3bd47578eee205457c475382f2177232dc65b1f911cf62b3838107320eac9098e968e7705e40a1c1590286486a391c4d724351c7e3f791d907ba0e0a386cfeb0d8a3fda384c01f078a0e9a371c4d700c2478a241c38307b6119a240c4830a9e120236fc28f23fa200c36dca6d0ba6333a364c06115991b1e1d892c51a120e02362c5bd07f20562353c5bd1f2d172e36285cb07061f1c3e18777102a2ba40c245cb8b96171c0c286a70c351b160bc91ff102e056440a87770c36174c0c246c196d6205a359cfb10d5b3edc7dd817b0d490f761ec83dd0e1d1aae2e585c7030a333c353c8150ee51a962de83f917dd1a7e11792c48d3b))) (q (ReplayFast.packedGroup 6 0x24ae23981d10e5704041dd83990e5600d2064c431085615d430785d9019245f22ecc0070c9e0bec932820b0166020c043840907d602ac49540c98bf610548c18e531cae42ac82884730b7217cc06483ef07e60e0c3df87c1104a202c95587690bb103261f584e509da153c421879f0a0e14141e48c73195629f465c8c4b088a123c24592050191199635386650c4929860058a608ecf1d9c2ec48e5876e0744472473b89260e3a332c5750e76499c1f683f315062a242658179212e42644dd89e10a3a17cc1078801242e11a410581030cc92a2693384cb07da05e42498469242e47fc28e85bf15024592541c3ed07e6499c2658a5f1506124c23487ef242e4764622851d20b92a0e1f683f324ce05e4806900f188a1f142b285bb1502405239dc41508621cec2ba81791506425c84c85f313c216e44008b95238220942f586d70cca0e3a543c27b038119962b48567090e124484e86650cde19c415d8597038e420a541c56909260e3c91d91c109962e542dc85bf1c5a459417d8a6b13ed1cee2b38575082a05e40058a830e76403480783b10aa6044c11781c3038e06f4802473b82f2124c1c7873b2382331482e4a838aea05e423985a70bba2a0c26583ef07e62c1c24885b90b7e373c8608a6b21852a0e239869713ce0ec490b851d216d1a9e3538625150645248a5903914f711d414781790a3a16e43a28a7b03b12a0e5428a830c392a16238847320992a0e0bc8a83209a412c2388a16950705e423985dd150616e48bf4a83800e0a3c2e585bf2306193c17d9265041602cc107808314da021c3ba83f318c51a9e312857b0d4e2a0c93384cb07da05e4542903f200e124c234921723fe16ec5409044950b2a0c93384cb02f2001c542828f08ea119c3f787f70e8647f440180ed01d629b457c8131041e4264042810101a63b7a540c4df15012a0e0bc8a83207e26148034a8382f22a1420a828f08ea2a0a542d163130a426a541c179012a426428e85b90e8a486c53dd1d5023e03b204ac493012a2c92353c6a714f52a060058a5894f71874238847314f64192353c6a714f641942d4900e94f705e42dc85dd08e2261480846a7886210540bc800b000e11cc2ee85a70b7242fc6e785bf051e430c32782fb24ca1a9c504820b0166422c0418653010e1ea475e862f0756042c10e46a780161bc43534a67964a1cf43f74a5985f64994121820b02c201fc05e47d7882a1ea2353c00b0d4d189652c87d70c49271e2b483ef07e60e0c3df87c1104a202c53346258aea43ac86d901b08e643b430e842b0bf616e42f98a7b16c243c4427817b129a433431282bb138d29ee5c38ab912b2210c4044a6b8c9e0bec93284e91411299e2f58c370ba9298606991f713a3298405e47d794b215d44e890df20e643846f3849314ce1f3c90b846916ba132c8738a970bf617cc3eb817b12b2432c45c84a294cf41cc249800b0b920e3c1db84151d86499c8fb80d3017a298e2968a61869205824e8c9d108e6400c80f8a2b89260ec42e48a2b0f920fcc61149d18b4e18744e8907894bf11cc30e4a5994b243bc2bd901b08ea37ac00590ed21b616e432a817b0d4e433252cc57b14b241cc2498de721c2002c3eb817b0d4e432a52cc5a50b4e1694005907b20fa36cc80185b90caa05ec83886a78482050a03ec6a714b205e403e8fcf144e3f4a52ecb0318b51a9e52c807d0d4d296e1fc8a51993e1f0245cca5124c91ed626b88190ff2118a353c3510aea05e43da86a71fbe3e443de8fda8f6b22e42398f888d4f05e452d84930f6a2dfc23986a694b73f9c7ca87bd1fe1296603e8fb51f6e3e7c52bc49314ab135c20d923a94a30aec2b482fb047e0a1410584e9006d29362398a4b8762290e1c08a3da5f617224cdc3b123fa47644008181188a16662e8859891530ec40e386c70ed21c2a2e4c493071901f603e85750b9205e44548fcd1f423f4c4c2c4930fad22a64548f9108e63f7c0bc8a16915322a41d8898508e63e242498a2b071a0fcc3e491d9188926160bc85dd0b4e16e47d448a99f2a22747d3469f8d3e499239dd23b071e132c3e483ef23b20fcc62245c98e763eca03ec99b00fa09d4105407d93360d447d98179000e22a41b0878700fa023443484811f9a3f547c78fa11fa6261423a828f09262f442e48b8691531f2c454499b86a23ecc10789859f9a3f547c78fa109262ce2454c351000e0a8c454878700fa023443484811f663f347ea8f8f1f423f4c0bc849308ea0a3c5c38b530b922f42454c2a306a2358c110856911520114432c99b0509020e95b808310c922a617a8044913b11cc2d3407da56e01f4432c50707dd202625b847c8f97089c587479f8a8a153c24f4787810a022428892b68e773e2c23989848d8b0114957865b8ab6127a096c12d06a2196c2b3802516ce1d5c151465b86a2196c09646b38c5e023c21483ec8cbf15ac3c3465b8b56196c14686c50d6605e43cf85cb1fd2197c74d81c50e75197e2bd85670e12121c14686c50b9620247f4465b90ca1f2c44e865b0cbe22a4433489d88e23a723e5c65f0af60a343ab82a306b20da416e82e1113a1f1c3bb8185041e1f2a432c65f0af615ac2b38013003e1c2400884870b5628f43f784648cbf3ec432f8864947f121c3844a3987f22b6a511c451081522761c1838107e60eac44e83ec9363) (q (ReplayFast.packedGroup 6 0xfcc2ba8385006610942498b150762150e4b585c8884b21ec0bc83b1084a247c806442587620eb41d983af02f2124c3bd847308de36646ca810980ba052c8e59243084a1d342a180f901fa1d6c084488b8016491c3a5888a925b03e407e8109858a0422494c00312471f4c3fc87ba923f11cc02e9232911702a4435cb4701f9206e24992390b91205607f80ea8fcf109c33647a9884e0e2a224c5b908911c9e378870b8ace09044ab84ef0fce211a36fc57520b91b261d88ec88d2f0fcc72046198b7216fc88545d988e611c4832459988e21a5a1c4c565237a2fb43e2880b23fa1d9c1bf408387da0fbc29486df000e0224043832101050dce2398928822f0a3c23a83888193002c003891e80fb034c00383ef0bb21572019c07d0192043c08b83730aea18640bc86c90e1600cc81c9049209601841dd88148067135c03080332126428c2cc90a4806705e400381010a361c0c3ba87270f5207445a48033041e03143e587868f53451c64891768e173b647548ee90db7135c03085bd07f229445a846c9a08e3b9c8509145125645b230cd0e920363b1486d90eb21da135c030859988e61b241cc43e383a2146c43543738192045c1b9438981d626d495f43738ace12041f1817906e61664826838920711666030817914ce452c648917e87c743a42d2901b20ea3b140808aa502f62234866810d05c613ba1b9d0471dce42848b8914502020a3c23a8a8101d61d143a3877310721b6c8b7411781920f8c553410f80fa03241b98aa7022e15d41e6810f0c321c2c40d87a902f2425c84c806103a20edc2de87130dc61dd440e859916911ea60bc841b0f51206e0bc8ea31d6e1ef475e470b8aea194c30cc6191d72402c8569095215e07441db847313361c2c3f7820f167616dc85a461990361864829903b20aa07441db899b0f92172230cc2e90c32454240dceab1dde293476d410f9036043c75a907920e641ec26b806110a61b262de8a5a821f043c752901f203240841db8a3d10a5043e249892d02020ba486f83b70d92222c0878922925b3b0c66b8eca9037407483b8ec705d2437208bcaa902f2045c329881b00c2000c80785bd102d206e08b881b02f2018438191d914ce426c1d988e588e60e0240dc17914ce3afa329c179088f124c40d4117822e3ae4858900b051e11d484a85670766194c2239087038613ba08bc1171d56415c81d83b30c4b11c45214117822e24b417491548c330edc4728e890b910ba61d984731485045e24981791de6342c14784750c4a2c9407f87f10fde1fe43a5874323fa200c00180ed257e29b430c81170386083c33880fd04160824152827505d20ac2554caa9155a295c83e900308ea2a9420d8a64821f12f40874aada03a41dc87c8493020211d423287f10fde1fe43a5874301f203a40a4811714022dac8674aa99d6a3b1c2498b890fe247045ea4aa794c215142a48aa18816157210ec0d30016001c10e453b80c214ea549c3b307151c7610785b785f6082a1f1c0c914450e262388aa486e70dcc0bc841501920e242ba8a2307c616dc3d49097212a0edc0308afc8b6f1c742db905520a640ec0e8873b13361f2238ec49315421c742db91508e3b0ecc2398aa887c71c7475e8eb71d463ae45a883f909ae01843e087df07c51c7654985b71dde3b6c1d8871c87130dcc20a80c914460e22552c4d700c21c3a224c4490e752a864728e890e752a4e75585b789262a921c4c1790b6e0e243d4909b212a401c533c4d700c211d438747a987661c748058a25201d1c7623987a8871305e424983890e3a24b481d8aa1207d24b608086248e3b458c8aa85bd00c2306a312c475051e2c9438e80ea8713124c1d98aa9071211c423987d31032415a2dbc62502f2001c75e8eb71d7e3a8c75c85bd0b6d18960bc84930c4a3b6c7708ea708ea1ed2312c49302f218947578eab08e21ed2312c49302f211cc3da8ef314ce3bc21b9c41501920dcc2ba8a23152624b4839900308e61892496c493125a4374552c4d7247524b631283b308e60e24810901d0f920fe48ec892c95273b0c7528ec91d8e11cc1d884d70d2d0dce549841501920dca550c5bd16310dce86e8b8d21c5087610e8373009d2a4e06485a5082a189420a8a23171e3b1a511ca9314461572549c5450aa210d2540c28f08ee03ac434cb23070519960bc86648d4f002c5404665a3a629b2312c3b30f51176628380868167001c2b4864f05f6499410580b30106021c1f588690d69032631286a70cca03242ec4a8181a6298429680bc8bb345240bc800b0bb2499c1f68a810812453c27285bb0a5a280405e911301a6219c76c45d98aea451c8a485690ace10542ec914f0b7e17cc5ca91ff0aa6209490b822f0bd62d7410686d70db2121c13d866f2299032633286a70c4a03245494a9b84c20112549c3ed0812499c2658179001615a42b38a9315022384272852d0a5602f4069807f04160bac13d866f1536297c3c7904e953742ac828892b1dd92a061f68a8124cd2a4e2ba8a5f2091032631286650d4e15d420a80c90b7e05e454985dd23fe11cc90b9009153312545ae4a9382f22a4c2df81790ad2159c2ee8b9523fe11cc41292172096413c9558b5d0be608bc24385eb041a1b5c13d866e952741242398a8989b216fc90d4a838576255a064c66501921a9a4e3c5f3138d) (ReplayFast.packedGroup 6 0x168c843496b876201d42b28bed24b248fc2e48fa520ee168c4cd81c7210d245e82b90b1149a4632445c49320f91a9623886a490d743e42ba90f49057288c55347d7a4b2296a397d0570aea414a388c9d1017d1c2e0998477114111265b5870a80ef1cbc03b441f8a6e0582041d0730af2426a03ac08300ea107c2248f3120e6401c2bc88590266016484c909b090211d445083f68893107c03a80831e62016484c817907ed107e03a8083083e15dc2ba84491e7e406424085a5164a016409987f900062164450444982f2107c2ba80750106222c3eb8f611ebe26f478e441f8892245c0418075130a222c41584930e22107c3eb848110d505063cf814090d705ec249885910d604cc23a88a090d7159c005903d20522b240a5886b12d52ae60c585b68e23112448b808300ea2614249915d0fae05ec55c91632236410442c84f1026617f43884ab982f6408c86a8859162a04cc2d1814b114618c444c4985810601d47b08493070a15a42b3800b15723d7c2408f1d1a6a261423a817b128e3d2c25182bb15a30e540ee4ab981063c647a28475012a26140bd842715e92ab623a8152922f05e43eb8916947b09ec1054917911611242498083155a05e40418a5b122e3d4451e8afc922f05e448b49bd90721dd44de4aad90721dd47918f7f137a3df23ebc4931139112603a85790fae438486f8aad02f6112459c4aad8af201d44c290e08faf1f5c2498179113b016449447d78af201d40418f3f1ebe05e44c2462188e611c480845cb88e22c9203ac0830c42162c2bb85750902172c03a87d708e60164099889d02a641ec42c8403114248ca0a9c05902f20a3c0a9489da0fa42fc0bc840324651f5e5b8901108e22d948074075913a172c2d3800b000e11c45a185d902f2100c10a854307560ecc02c8eaf0e061cb48fe80748b97020c57787d71e2e3cec79685cb1e711f5e0418ad08c432ab455c862108e6020c3eb8b7d09022ddc42c813311412df62bc8b7702f241e25bbd0b716cb100c91a4621a01a0ec45b285790c4240425b2cb6516e305e48014b658e162d5e02c800295732274515805916ae15e480f8ab920b92d5e1d785a69573100c005800702f208542a1870307560ecc39691fd1d5a01d603a8ab903012ab60418aad1e2e11cc79b87d787621f5a556c083155a15e4568caef0b4d2ab644e80831e463c640bc85a9155a296c5684b4f8b9248dc5924b4388e616942ba901e90b304fc18bc31710b118961d88624967f08bc2a94b3da02e168c7c54b39a196168c7d94b2d8806016460e43af88e60eba58acfbd0b464352588c05916d52bf62d18f1095eb3c142d18f3c95e315e47a24aef88e611c479347d78fae297a576d23300062bae1f987f919160fba472d09911ca42da574c475164923961d888e495a33c0c2d18f1a90e711c44394acd80b21c4a565cf0308063e5a564cf8f0b4640a2562cf990b4640ca353c6a724cd16a61d892590f8a16a2561c22f082a02d2560c23501692afe45f8b9312752af623b85cb851e172a55dd26304112ae60e180c5009d2abe0e18d4a955b0ec402e8b6d183a1f4c01ec3f3007a0e2a385c3b10fa61f1c2d4c38b008e3112090c12101d9168e00587268107020c2d185790b522c1417582fb0e16426484d909f0b7211d435d84d913411c2e00382250e1a020c4458ab5155a3f4c8b2870b0b7e473488c4aad8f020894104822f06be2c142bc856704f6260c4ab8aaf15592ad6582822506be08242b380911307001c112870d001609ec177878703ba260a557c4810b7615940bd911b05de11d435d86cf12a12ab6003911f034a070c13a81969553222c2b245a38b52020c1c285a320e642640198179150f16e44dacb6d102d168e1c280330926020c4da844921c205e451e4449911620ac2b3800b0b46109c22485b9255605ec11790cb150e08324dac0831552168c4da87f12382109c39d4aa9a1be15d421385a50129296e0e387750f02290e0c08769258928f65b6892293ab08bc5dc49bd88ea2be24dacb2508ea1a5e8ad857522c516a604185a9200e020c4458f8f1b1a247c2b2870b02f640a22d4c5a90d2e020c803888b1056020c1128209045e25ae81f891f084e4aaa2d4c083200e0e142d48032923f16e481f45a9810616a2445c49324b21fdc3db873a8d2f020c4458697070a00ca34bc0830d2e222e2bb903c8d2f020c80385a9a07e40642d1c1790893109c22444258296222a20fc74d0e961f3c3f887ba810710942398a5f082a1eb448f8697084a297c20a8473010615dc2b3800b216e168c2d48491076642ec75d85b90caa05ec84482bb083d247e2128a5f082a11cc3d686970106201e2bc857721711dee2dc884e8e1f48cc3fc83f3100e279a34bc89d084919460698084884b109404185790aee403480883b10c4311c432845a987161f3c5cb921713a910965158424886f17243e7921709261edc40d84cb0d2e0fba212c0830af215dc2d4905e875f11c482f410980ba1c3a041c385006602440418385006602441f98425021216941d783830f86485c52f8b2513ce10dc26c862121010ebe2d289bd200504260bc891f02f20424808805d08e248ca084c1790926150c3bd83af07660eb4238846f1b4e368c084475b89b216ec90d442587e60e140198575084a1d6c83c900310f70ec423986508eb7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf060bc89b4871304242dc8075203605e41c484031e3e205c5b68032871301d480d8179078240ac0e38a750ed20e221e0c075203605e44da8626821304242de83f90dc605e43df41438006272a084c109104615ec5508109104615ec1e084030ace050c23889cb17222db4574842f203a2e342dc8867170e28fc7554ae9825a3c0a1e0c109104615ec1e08aa18ace002c0bc86e1014e29dc5bb43c18212208c2bd85670016050c238838315662e443e18487242e1c241d3846707560f042658a23154210bc7558b8d0b72219c80e4aa19aa23e4c4258b2d1e05288e02e8c1c8287159c0058da520ae29dc2178415144602d41178235028640ca411c5750ace002c80f8d9720a605e453b842f082a3e5405a822f046a13cc817410980ea2a84826847110460fcc20180752036411c78f817907de00cc2658108904716e403a8569150a411c1c18a0f0f86208c90b84671676132c82885b705f62ba2550c07515412ba635a8ac9841e2dea561c761025d2af6117823290ab2cbc24383a707520eac20a8854954f14fc3ed83ab18452a862ba9048944f10540544a239f3215d47ca49d18ace002c02f8ada9397159c4b5c00b11c9212e933884b07dd126e24d83c3074d020e4c88082926310bc4c88a7692430fb42aa855f02e605dc5058412922f29dc56184f291cb1fe43e3882a90e711cc2b3800b10d71f143fb882b98ee0e02406c495170d1756933817f07d90dee23589e1103e20048fe85f30226165c0c1837b0ce20a342ea86b90c691ffe53b84f30f83105459f463b824a11a2313c0750b4600cc78585b908bb100c10a8d6887bf43ac2ba90ee82ff0fac31d81450961043e2b3800b10862cdc23e4083965610bc31d8627096101d61ef817f213201d41ef810f02fe425426b900702fa16f404191b082ff0f7c08785790aee01d42e4845d0f8242fc0bf88e48f83117403a810f0af20f7c36d85c88b970fe45a887c10fbe054a22ec075021e15e41ef8621090215dc85790ad21620ec443991d90be627844a6845d12411726805900f202210e62de842487d3153c2ab8aa087bf043c2bc807507be0fa48b191530b9240fa1f4c3df021e15e4240849300ea0e141f487ff08ea10e42de8b87128e1e7c26b8b5f129110e63ff85cb09260f7c1f48475012a10545a783b700ea3b6c21c805900ba3d6c5538fce887301d41ef810f0ffe124c1f48ae90ff211d42bc84810aee2dac21c91148fff0f7c087857900ea45542de83df021e15e403a91550ca7135c0308625883625aa2e5c49307be0fa408785790aee01d48ae91510b9311d420d809487d301d481d806109ae16f4585883702f62b221efc493021e15e42bb817d00ea0fa42e48a4d14462adc3ff83df2431172682e862520c90fa6249810f0af215dc0be807507d2293417485c90e5e0fe42018eef1ee620ac1128b051fce16dc175805d02962a8c8c845c98926335c48b43e987d2172c3f987df0c4a2ddc03084d70b7a47a21f4d05f20ae0ec403084d70b7a0fe42e4415380c2272a087c3e902a6043c83d43e982a6043c03a90e1204229345118ab70b960f7e3f891c115e9054e08781532132043c0a9900f02f201d485783df11ca162c53389d087bf1f0c90b880c82a7194c087807502a64154526915282a701d40878179070a266c82a847515d2054c3fc8bad1ee9043e03a838507be043c801907709ae16f4030808307d20f9c20e83f907fa00cc79840838fb61f848ec921716a2020c0a0c47508cd043e03a83df021e21ac1c285bd09ae124c03088370066124c2de8385081a289c66b8f3f07fa04cc37189310282227a513c4d7162a4062435c10f00c2124c1ef87bf19ae135c2de838521be15d42d284630fe62c643ef841d07ce00cc1fe8f3e8f7f16f480f85752046109480c410f80ea0f7c80e810f149a43721a8c4271f6d043e1ef8075092640741c2886b0c1e2ba486e87f10ff22c1c2018f41021e01745b58351219d17261f391dd0b9110961fc84248d4b034c00591f70176083429b833f02c10f7e03a83df0d4a289c84a46a58f7e2af40bc86a4957b1efc03a8abd20152eb65b6810e8f7f1efc5d4c17914491efe0bc8075201642c42398575215a0ec43df8380944f05e4513472f8926073a1efc3df0e5d25ae5d8873a906f10745d8883687bf16f40bc849307bd1cbe2dc81790aca1fdc4b585cb0e5d25ae0bc856500ea0e148ea923f00b200cc7ad472f82f215943fb8075164a25ac239872e87bf159492c87f70e7611a41ef91d4974f43842bb915a887301d48a883850b4621bc21c8fcf0be6109c6464b978b722e1a3ffc4d723151fa63f487fe9727002c10680c305d649425c7c49310792e3681685a31f2521be43785fc9713107458c4b85a1ee15e48c94807900e41e42ba907c96fb41dc2bb90ac90d721ac2bb857923192dde80e857720a52d0e1d885c89673135c58ac3b110352bd62498bd4956f2bd455b49d193a242da57ed1370aea44ea57ac5770af2467a55bd1070aea43fa511d18b0aee43da0bfd22302fd27462ba90be8dbf1b7c83249bda25e168c7f44985a39217223dfc7bf238217243e28075130a296c83b499ba31615d48c9442580c2135c55b817f88e205fa1a8c3850ace168c1a88427084921a62018869240120ae03a83851055261603a87bf0f8e47045b685c91f4a) (ReplayFast.packedGroup 6 0x5f402a807522de2e14238859b139626f40bd8737000616fc8cb85b7044a01647ba459b825a05f40538055170a11c403a916f0ace2e442bc84810f7d015602a84250af2029c08785d91396166c7fb8f9710463c4442c85dc8b3701542bc80a70bb224d430e40b38af2029c2ec4055814e01d42bc917f0b3611c482584810e3a3f7c2b485a3224a05ec32a85bf230602cc2db82fb24ca3dac0ca822f00b20154142471d8ed21f02096ca25014e2a8409690f7144a2a8409680a720aa21cc3ba8179137a296c437899b0b7e29b438e919694872e1c3e292249173071c521412d814e10940968fba8bbb1c2c5ab42f789b2486a096caad084a029c4e587491f2e0bdc7fb828f240204b478842f79ae6283c3ba81790ad215d47f885dd107e16dc17d9265041e09740c08185038e0a347e382f7050a22e453e4aad814e11cc2128f968f7f1da43df4aa19542029c87b8a25155a05e43df4aad9542029c2399054954328945508aad014e159c0058df314ee24d6087876912692ab6053847320412a86550847308e205e451280a70ace002c36f8d9d00ba29dc389841514b602d4818822f09e510fe2df843e944b2894053803300ea3f7c82590ed1ed6168c0bc8059224a2ab4389917f14b615d48bb4abf88e6412a55dca0f14b52896053807522de029c512847300ea43b4550c1791269289605380752095029e2dc80a68f7b0164786473782f621ba084c5b7021249922e5c5b724ca3f9c084c20f045e4ae2053c737014e042423987bd0b9605ec2b38a2517222a842bb857912e212044a68abb0be644b255dc5770b4617cc7f34aa182f628940bc8aa10b463eda512c0751fb6168c89047bd82121ef45124ab582022a02512c10910de0424053873708e601d4512875b23aa45d402c85b7044a3d9a512c075006643a47b389d1842a28fa39bc9d1021211cc2b38b910e6e15e4240876914491cde084847313a2159c5c8841513961cdc0538a2502f600040bc86e1154213cc117929495431d9c8674a25944a274603a8109014e2aec2bc8481156a11cc20689d1125e0fe42018f6693a311cc4e88aa11ecd2aee03a8109014e11cc4da817921d210845324aa180be3242053c5b9014d29f61598c5b0d9a011251fc05900ed260e240876880ef100c099807707050f7e3fc87c724660e041f983ab07de0e9c26591ac814f042423983df021e1094053860f0b3610b44c1815f117e26542bb89711046253442c814b0be61c2c787499582f22652053c3df084a042408784730ace029c2bc8a3f1722208c42c88a10ed204cc7894a3f8af215dc212810f0ace002c4118859126a35dc7f98f1314ee17cc099897114f9029e1ef84250212043c2398567130605e45c88429014e1da42fd92f51f712896437810893a3100c02b9232930704241ef886f90e615921efc10908e601d41ef860f0b3612044c1857712e221bc0bd894d0ed227442d185f3224527462f98fdc8ed302440a58769117d271e0a588be930704241ef859b082a183c240847300ea15a44c1817910962afc2d1814b1f69260e08483df10df11cc32a43df821211cc03a856700160f7c2bb857922f2120472585f310de082c2db827b05de461c0ee912702f61d6a437c21f044a17f442c8f6d026629f21efc10908e601d44c18179109643bc1ef861d0b4615d42f98fb510de052c3b488c69307042423980751306162c2ee83de93070424239861d082a01d44c1875b0bba486c87984cb138d260e03a85dd21d524d602e814b248648cc3b083f307de0fb42658415025e00e405a484b82f605e486647c188e61aca3dfcb6d13951d9e2b3800b07f2135c0a987db0fc2476490b846386fa319c23144258ace0ff60058930821316e408487670af215dc0be856700161f0421283fd109611c421c8b8d02f62e1c3ad848720b61efc1d4484b87fa04242bc87c120ae2b141fc806109ae47ea1fec1090af21d9c2408567012201740a583fd13064752212cb77084a417a1fec7c102121d9c0488823081a01742bc857708e20ebc577905710960ff42f9886f126a2742425c5790ace002c82b903307f205ec56d47c182121d9c2bc84810aee159c005893110461f045658f950b5635441c18a770be61f144b8894d0ac91f0608485770af21d9c02e814b0f82002c2b389310902212c4c1c8bf0ed22e42425c1090aee1d9c2bc805d02961f043594627846a189a411c567044a2c14104835f13051f062b3800b08e20ebc6d28a77082a189c117823509e640ca3b3c5b900ea04242bc904d0872411c2bb904908e21d9c7c885a3205605ec90d875b0996414493387bf8f8249923b3c1090af2120403a904d0872411c238809102961d9c45f859b0ed314dc0af476780ea04242bc904d0872411c23886b380ba2db45759232821304242de83f90d66054c3f0876123da1f7426b8767239a2cf23b3d24700c2052c09782eb041a08bc21080a88d731ae45d54735a3b20dfc40f91fd0ecd0fa61f4821c8d6705e451281088c4f16e439a45ef9096137c26e86b287130fcc90b85ef07dd04261c481090ace002c313901d1b0a24c453b8f8b169a10542dc805d0ed21cd639a92aa8ed33614117823509e6405a313c5b9071204240bc86270dc7071c53a8817045e1ddc55d462782f2189c4da8b8c8c4f05e42b3800b12620f047c68d510ffd)) (q (ReplayFast.packedGroup 6 0x2c02a85cd03c612e4216850b801e48ac28544b98972157c2ea450b8f162af4140862888c711cc4b5443992de3cba0a1c113028616b421c8463000e002c02a85cd001e078c915900b1d7242d485684730732488c59d446380aa40b4239897100ef0154003805900ed10e629d850b00aa002c003853f0b9a078c1fc85bd00aa001c26b8439158a1f6c3f091d9103e485c231846b15923abc42983ae8a7f0fe42de80550016001c0308439158a215481987db08d6207c564453b8a160154007800b000e14fc27885dd08e2078c915905b20ae414c0ed860109b21de42f9895f0a751776003800b00aa1734278800f03c648ac82d8eab03b6414c30084d90be6257c4e689e08b9b1bec51f453fa05a142e239800b0b7214fc2ee805503c616e4239800f001648ac27886010a16464439585f30c1e208c240894c8a17003c02a922b03b616e4239800b09b22cec3f791d907060e041d583a7104625244af88090b9a142c4b2472b80aa078c00580071cd246448cd8a3f0ef23bdc0e1872a8bbb09e4704847300aa003c005922b226a2cec3f787f923b20e0c1c0840307563d3c1d383df166a3f14404876916d916b61fc85bd00162a9c562453f87f22d443e288550002274a0a1c1430b72002c2d6901d1f160fe4562853f084247b41d58a0313a516b60a185b902260154005901d202e0fe403084390a7e13bc4ab8855204609cc15d82b308d607342d68a8c828716e42398a1508e6050c306860721fa076c87c848109b225240ec427988e62e4203bc86915f601da089c5dd022601542dc80070f1609e4140819d188e0832231c00b08c52b4e14680ea8227044c2ee4ac9853e13ac564819e8247048c0014abf892a2b4a089c17b0b722afc8eb87df158a2b6c2dc85650fee0154005800720b61d6c5ae846b08e2121c82b83a70ef20a7c0e683ab038616b4089905295b70154568c00f24552b2e112819e94cf23841d44a2380ba052c51145dd82f6177455f800b14ce0fda2eecabf02f6002c80e85bd0bb92b161fc8152957f05ec521c5b9104711cc0058a430ac9078e005800703c6208a55ec57b0f150c4631b83110c651b2e31b86330d9611f2556c14b15431b644664a7d86ea16ca533c05d12623e2a51fc9611776078496081bf033a09741a18a1796ce01124e5cca503c60674584819a93432d9c01b499592de3cd24b8ce0912de3d3a440c5870296168a29dc5870386078408983ab07760e9475584150a7521be1a086ee9047067413981be8fff25bc112870c8ecf002c378c6f1048213ca2cdc17b136915ee005827f02ca088c0ee44018dc22b421efc007044a22040cf827505362824102414380aa003c2b9412b89d2138415c8044821f17f410f82630411015603a8055021e4024087805500ea42940958075021e015483a817908e6285450b90a0825701d402a810f0af2429c239812b04162c141078a3f1e6504ae17582fb2156136435d85bb134101f61f9807c814f01842de83f9014d043e02a812b021e40342ba86210b9210941ef8f88821f04ac02a8143201610947c4805d201e04ac02a8d83021e10947c48483200a05e43ff4143825601540a1900e87bf01741ef412b8256100402a806100ba15ec02a90ae825711cc1ef8401025515ee2128fa88257043c0bc8055001604ac85743df821e05e42b3800b00060f7a241c179038e166a200c10f02f215ea0a1c483021f0154087900f00aa043c80185790aee1724240900d084a3e2402e85f300aa043c80185790c4215dc2b38b91085217ec4a68142821f043c02a856708e62e4420a8767080242ba3b3c055021e21bc53384730af212042128fa900ba208c3b38f3890df0154087907a8ecf216438581428af716e4437410f80aa159c08788070c1e11dc3b3848116fa2e444e584250af615dc23b805510463cdc42c8a7c8af701547cf899516d9043e2c58767021e183c2bd848112e129f63858b6492e311cc2b38b910b1625c42398aa0821f015453e858b08e6159c5c884290bf6043c550c5b90be625344374a7da16215e483b4a67a17e15e483d4a5188e62e4420a848e8ecf16f423987668fff159c00587fe939711cc4e54a3982f648ca512c05907ed288e11a80a8937b16e411a92aa926b0eec60e487380ea21cc81545958b2a17ac33886d7254121ce7c68425205920ce2dc92aa8f830f1410e47bf820203aa39bd1fd13c11c767f885751fed195606987868bbb018451c45a3801606fc0de82a51579166e8e392408907018400585bd07f205e42b38ada8257135c2b385c10bb902ce3e287f70905029e528838280ab029c02a80b30b35029e03a80a702563f7c05980550b464494096c17b154902ce059812c8bbb274c3fb8c9523dd123e26b83ff24de279a096c055025a123c2cdc56717221054200c4d708ce170420087f2891f01540538473204205e451b43f582f24752095c055014e166c095857900be159c2ec83f48257166c02a805f0ace04ac1facb911396105453280028257166c02a805f014e159c005847308da11bc8108d9f09ae052c0bc800323c21fe43af883d025e04ac243848f06060e9c1d58a2307f60fd4419459b80aa029c03a812d0af245fc23880912096120453384d7029625244d388be825b029c03a90ed02f201540538075157e2a9202ac12d014e015482a80a7025a) (q (ReplayFast.packedGroup 6 0xc02c8f108867430c7d4908b0b7e166a13cc05502a6003c91589cd03b626d4007805524560124231843304f23fa48ca919702962db424a84d9118618c44aa427984f21054231847314a229942d1443384f2105423980490866208c3738a5110d2465c26c86d912d220324dac00f00aa48ac02490af2186170c4da4153939a054a3efc17b02f2405a200d057106241aa0a9c00f00aa48ac024800b20d2403c83384d9092a11a43f887f30ff21d2c3ef8153204205e45b68f97126220c482a4153892a01246ce800b02a63e5c0a58b6d17b203f481882a50af610020a9c0491b3a003c02a922b001624c41ef882320aa3c941fd8152940716fc92449cd80aa003c61e49b58092294485749a7857213821ffc4d707fd26563f891b310761d3a4c1d217136506a640b82eb0eee06a23a7c983177118ee24a874f0fee18ea4c1c5e70c9925ce24a84b892e316fc67144b98b7e12e24b5d2832441245e239842f1656499c1f984cb122d25362a6855b09422bfa490c63102be10b41d44233829608ca48bca5313cd20f608080fa82a315943fb883d09ae01840a84869891e465242ac5bf227d214e2df90fc9057052c09748238b8216fc8cb480f89ae30040a948099d66170c75547e188e220aa0a8c48702a20ea23dcc4712435166626c85988ecf135c89a4755a06e170c816473d88e22cea34fc5bf2029050e2df85c12169044e2c1800f24f90126024811302f208dc0a145ada49e1ddc45c455d93aa499222ec473109d050e22e811302f2050c2dc8817249e15fc2c180490f7211cc3ad880d0b5a467434f918e88bb044c0bc85b90a3a485c4da8143022605e42b287c517da15fc02487b908e61d6c39e8467216242b47d28159070242d426583bb08ba0fcc17d8b171d72157479a45ad8286160c2c38049022605e43dc84730bb9168e5b6869c87fb14c4376437b88e627d211bc4730ef5050e024811302f2290a024c5b900aa044c0bc82370b460ff42bf8049102e15944278b6d02863e342d5837b1f290ff6007857324560ff430582810c6e083420a822f016a3e7421f8f9a82871fdc3e2800b0285168e11b87b90092044c0bc8055001e40b42dc88170aca493c3fb85a30b0615fc82c880f20a5168e2b9922b0c16416c54c9058846f1ee4024811302f20154802900b0b72213c310837b046e15fc8064237801e08da024c76700aa0b3408981790f7216b43aa80490c16181c7cd85ab0b722032024c58702f201740a591e10e0e1c0c2d1875f23fa070c0c0820f0412082c11782eb00911d563b38055059a161c08981791f2601740a587070e06168c8fe81c30302083c140820a8b5b1ee48058055059a161c08981790b721f8480991bd109e2ef431086050c6e405421684d90b5a1b64373878f0aaa05cc0b882eb09ca1d523f0c5b90f72402c02a82cd022605e43018621109d18ee31d8bd88c5301740a5862924851ee65d481128e57071c93141a98352060231bc00b14cd16b62ea84f3082a25ca024c0b5009204ba1bdc179038e0dea29dc05d02962b0c921422b8cf604e42d9826d1811044e2d68473142a14ec08985830c6e05ec11585b9109e2e1c24a90768c6f16b42398a150a76044c2bf85830b0e435c86890cf0c6e17cc8388495160e0fcc1f6839b085217ec4ac46378ef6433a2d6c53b0226160c2c39003204a12542dc901702f647fc3a692170c6d14fe70c872a8a77044c2c180550a7611cc03b8a150b7216b429f817b136a213c4068fed1cca0f7c7bc453f88e6160c2c380550bba1b844b8872b092a2c1c1f983ef07da2cac4d3839b1182052c29f472b92de3d522eec84f101a44ca2d6c5b90a7611cc50a80770226161c02a85ad02f6213c6e389948b5b0154843884f08731b8421c453b822615fc2c185870ada14ec2d6817b0b7201542ee880d16ca36ac4b78f288bbb16e40bd91ff242e1d348eb880b08d611c42ee84950c6f2f64234812507ed177602a80071b5641ac4b78ac908063ca22d6c5b9022615b42c385830afe14ec8eb87df158a402c0bd85ad2436132c933842f082a40342a982351f1116b6310846b0b72044c2b685870b0615fc29d91d7101601540038ac91b06100c4b78f168a7716e402a9005206a125429d8b870dc22acc201896f1e3514ee8029035092a11ac23885b900aa001c6c4902f206625bc2f9810f053e1de478d819f0c6e100c10782e50a9625646b44143885e2cac93383f30996050c1bf422b8ef643ea0f1c46f08da1ee20a1c46907563262089c0550016044c0a181e30456378429d84730f1624c453b8fb10b5a181c4c190708b5b290c29dc1130456078c80b422b82860154007800b0f1624c429d847304f210b42d686e109e648ac14086071b361204093c8bf1226049c08c8949045622822d6ca430a77002c0a1893100aa1e2c0f1853b0dc22dc453b86071f1612042d287688a77050c005893103c616e429d85dd15b63e2c2d69025092a3142314c74d01f917760a180550c161e2a2d6c14303c6002c6fe89168a77078c80144b9a3fe0e7c40841e38286044c02a800b03c614ec23980770f1624c425c853f14861b844b7860713063cba29fcd5d12de3c1a29dc1430226078c02a800f00161e2c49884b9085a48ac305860702be40147c69037206a1b9c240903302961b642388ae28973248453b41e3800e) (ReplayFast.packedGroup 6 0x135c82d4463892a118c418905a891b402480581430922106c58c444188361dba214c4730082076c02a80fb0092128c0078429092211943f887ef238247645b183810762110456e81a9082a12244a3895509021364303927b2321122623287f9170e2db400180590b7e3bdc7f78f7b048247da220c143170e25540d484d9216910a62398049085212542208955035213648ba4441892a2e1c2df883122e910a62398049080b428450a90a48083010407d80490946015420284950852110424481790dc212348138abd09e2160483485fd20c617cc4ac448d892a136434d8955082a0fb428184e50a56221a244c47100aa18c483686070f16160451590628883125402484a320a213642df92490db225544ae8a91142510a607d8041080a125423287f10fde47048ec842915ba105435783ec8853119490b80490946414426c89b3128e2554421861f08f910160248055201240542488b5d0fe2470420286210c0e1e2c2c08ba32019101680a8b5d242e360c02a842916e22acc4b7900f08063c5a020ca5f082a11cc1ea8049094610142488b0708ca0fcc3f8921707de4704294804109ca0eb427688430a0a141c220440589ba297c23983d50092128c02a90ab1b8636fc59d87ef23b20e0c1c083f3088a0fbc29484e509da210c28285070b8e2cec90b8441080a123424487e88b8f37040bc88a120ea04cc2cfc96f1e65101659d87f30ebe485c26c875b23fe101409992210d2a29fa220c947195a29e48ff81330881137652f84730092128c24a8b0707e60fbc29484e509da210c2828507195a29e423980490946251c58384650fde47641c0844507e60fbc1ea813308ba11062e384050fd6218c263868d0d2a32bc2208c24886741bc82c839b8926167a0a9c49116b903ee0a9804909460e6c219817b01f6413c809906f20b2124c26e40fb82f6012407d9009202a402c24884dc81f71254155817b03b6012402a85dd01f611ac238850b0f0221045dc864b045e19c4106827b04ea2ff40e684d920d903ee0bd800b000e11945c38b4f0fe20eac1d9874b2366202407d8aaf034d1776828904709bb2d742e1921e8867076c251902b200a1d5481690350922135c5c78955243d0e6e0a98049073605ec219904f202641bc249846393062d72219c17b00920f74804901509222d7490b84298d3e47fa1eec495055605ec31d439b82a60124251902b206e40d4248869b082a499c1f6850309ca14ac443892082a711cc02484a302a60e6c0bd842907ba2a9485943dd82f611cc024843309262c1c5c383dd233a1d6c8ca4433954a45ca214c17b03b611cc0248429086612440a18b86886742ac33b90a0885305ec23982ab092a11943f887f90e9646cc0018bd9177208bc106827b024a2ff21cdc15303b611cc02484a30736423c8949133092606a21cdc15303b611cc02484a30736125423981a9226a13642df89550bb90e6e0ed9091210e421426a85c30922255490d41a989ae2554552415394be1054239804902a605ec22e81a9072602542df90c8872716fc8c441a988e601240d485bf022a42aa0d4c473055612544ca846482a7297c20a84730092128c39183f307de132c29484e513ce1b9c421921702a606a484890850b7e1b64248895d23fd06a624a866d128e2e1c2df912a82a7423c33691288093054c02485b724ca097417d81a908e615b42c385830866118c52f891707260e6c2168429151609144e286b70d620d5c1ae87010996137414289e7011e0a3415187ef0c4618b43a18815099101260a9856d0b0e160c0d4843308c6012448b88590dc51c8e2398b0707061f0c90b8723092a2cec84847239676450a231c04914be245c216815f08c61b9c371817b227e44f48458aad1f8d1b8e239845d0d6620fa231c0070b6e0bec932821f0b462a2c122831f10c906a60a9858708c61f7c2c1857f0e9e24840d488690e464184371906e90d3409443490268353404c8019015201a1a7c26c81a89243401481b863120691b8e2df86e290d30aac4b941a9838e06a43c7474f82a6118c2c3857f009216dc932820f045e408482e92b920611c8e15584950c77142c3c088410e9e159231bc7810a1718ec38944638b0e160c024900f0a16118c834863120cd142e0bd903088c7403c2db926520ce40c4112822f0c6e3c92219c1530a16161c2c1846308e60124434882310b21c8c21948699046203c219d195215e10cc897480f80aa135c407921b07f605ec370896f1ea118c626c8a028a17054c2bf85830b0e012428584730c6216dc932820f045e2164552918b225e4ae487b485982f605e4869463188e6001c2db82fb24ca089411788590b461204318817b114204cc7a846318c624654857912f1eea18de5dc8059238d18c62398aa48b47138414a87788a17054c2c1858708c70124807906720aa40c42e084d702f64922219c17b101909e623987f90f8e205c4f383d90705054e02a800f00162734915815308e610cc13c878b126218dc490842d0c0e0a0420a848104160834107822f024e002c23187771262142c53685a3016a3ff421f8ffe8b47431421f90c68a1724c428580b51f7e10fc7e0450ba0fe10fc840443382a6003c02a922b0092002c13c878b126218dc21686070502142c240820d160a08bc2198049082a11cc23185a302f61da47e345a3816a)))) (q (q (ReplayFast.packedGroup 6 0x141c30685730b023dcc87a8e5b12dd141e075804100aa003c201860d0ae616048c544bf8b6e0bec93284bf0446089469f8f7f0fc613a45048f0e897f37bc8808f4314d61f8c7dc411d9b2e407c4b78f2281d701f4091849300920a5408e84a301d605ec4a384810082001c17d92650b46434c50a90ce823b0a5403e8b250fe247045a181230082015400785f9023a158c0bd912d0bba434208ec07d164a1fe42498b570f6a2db408e445d8b7244da14ac5a700f9048e091817900fa124c3da804100aa2c943f887f923822db45a185a7001e0a541f4c58124550a5624e8fe6843b1f5c5a1412382f203ae03e84930f6a010459287f10fde1fe48d991d916da2d5c1c083ab076603ac2d3855d1f8a3b541f48f4e81d7047459287ef23b20e041d983ab012a169c20a8fed1dea03ac7bc411d964a1fbc8ec838107660eac3f891c11686010402a800f0bf202542d384151fce3dcc77780eb843a298203ec07d052a0474075812300820124003847308e2406c8268b7505f6364457b4123852a047422e849500fa03ac02484a30082015400784650ff2183417d92652456211c11f81b502ba0a140918463890218b45198cd48247309456f8947024511760248055209e393c8c090f108e625bc23140eb8092015489480eb224a12542018c92823b012414a84a300820154007811d08ba125425f847308e24134959858120920bec9328847047608fc7c8815d209617f40a585f315cd13b612086a4897f117424a811d02f2012402084650ff2485c5b6851d05f6211c7ef449d8482499222ec11d02f20a540208049209e11cc17d88471fc61acc276411d82f20a5403e8049225220c408e902a852b01f4020804900aa003c593902b08e60a5407590cd00ee449214ac049001e01540208b2700fa40ac2398179154a0476890849d08b903ae8668e0512de3d3203ec07d08e211cc0d080410092015400780eb0b16047402e8059209a4acc2c48d911e3e29ac7c8411d82f61b8c8ea40eb80aa0124020807d08e611c414a805900ba06840bd800f209a03ac302811d0c6e1d5214ac17b001e1c4c3c086e70ea9047600780eb22f6393c7f18f6f230a16dc17d92650c9e282414c8681050a1b2c0e682950aae12fc66485b481d717e47218fdd1ed229ac8bc407d8e1e0164030804100920154283807d1c7a3d9c4b7810921d101f6387805900ba283c03e80410c12283c3c0817b0a0e213c387804905f6499411791af034a0a94142828d0dc603ac1f98b0707062c8c39140eb8b1601041f683ef0c92132c26f84671b8a1fbc3a191d90702164407580ed01de047456346e38b72412a283c70f00c201040248055001e141c8b685f922e61b8c15587810e9349a48d745078e1e016402e874f0dc601f63c080410092015403e9265045e2ee428346e380921f143fb838307e61b8a03ec0410092283c34687750f021d2430685b724ca1d54107822f0e462f5c5dc8ab31dd63f8c03e8f6e8eab49944ea904e8e9f05ec020804900aa003c2fc884f0b7245da391c2fb24ca08bc8d782a501e62b4c142470f82f6000c3fc8a3907e60124552846709960fbc1fb916e8dcf17e482446e382f62a942328467092a132c1f791728d5f0ec40e387d481d305ac0b680e8814f135405346a18a3201122d9c5b304da17fa34fc47316d61c3a34ac5b910451a363e387f913e918ee24889f28c6306e493b82088a7f14fc86b46258b02272a2cfcdc10b3e41d2283d0f11c9e25bc7b744dd8b761a82244c4d70c4910ce87b8e5f1fd20f7c7ba43738c1615f43c5421d8a8e087217bc54708f901061b982f7008210cc24485850afa141c8059005028605ec4ad4489801e015461e804086e70bdc0248041139a16142be848885ef010400780550c1615cc26e8473008210cc2c2857d05ee05ec1b98a4d012a106c89643738866010426e85850afa0bdc0bd908708360dca17bc473154a0bdc2498a4d170e16fc8c842f782860bdc85a462389b2135c8ba440588e6101226ec00f00aa010430584330ae61614239804909ba158c0bd884b2242177650a880e89bb2a94544917488670104305804900aa1e2c2c2857d0866122426e85078926171c2ee817b205e141c81b45dda3fe2dfc90b8b5d20c5171e2df85b920d1141e26c8b1489bb401434f900d02f615941d89259071610541f683f31c45122602a90512056364482485bf02f615945ca8817159a46cc3bb8f1f12de22e480d443394be1054239804100aa182c3c5857d0b0a10cc04a837388e6122426c85bf243605ec1b9908889131eb485e443388e6010402a860b0f161614024843302f61b84425896f224a01dc7a6443388e6012442784298b7e03ee2dc918280830124020842909ba03ec219904e81f703ec020842909ba076c02484a308e613b424982e9012a06a420a919d091213644aa44ed88e601248b98a152301137602490a9202642cc0a1841b091d12362398aec8853010407d80490852413c809906f092613642df8b5d24761fcc90b8415084e1d7c8ff8f9b000209045c9442994be1054239804108520254239804900aa393c1c9845d02f243c44b7918108c701dc7b7442994be1054239804100aa03ec02490a92192375c59d85bf0fe211748e08179071641fc1d88abd0b0242ea020c0410092128c21481db091a1254231895509b2) (q (ReplayFast.packedGroup 6 0x297c43d8415022a42ea11bc60d20060bec1d79264825704b411b812b0262003c02a804103522c9c03e8007202612443ff83e882570e2403e8131001e015402081a9164e04b48099003092209e431092b30b02403428e85b9025504c602081a900fa012402a800f026205e4370860d24560bec93283af20e904c60968049026106a6096807d00aa001c14a840508e62854843817b16ca06a43ff8f34835306a414a807d025a10142398a15210e05ec0208055001e41dc21985f9216610e62488b96880b0a54096807d2016401403084d707f216f48fd4295825a01f402a829508e6111c03b840502f610e2223c07d080a10de0bd817920e1101614a8389846e04b214ac1a9025a01f4802829500aa001c1c487ff1e2d0e260bd8a24852b0154020807d025a400c2dc817b001e47fc2b28bed172a485c92c91fd23661eec45c838884f31dec09641a980fa01248048405009201f48048473025a01540d4817d00ee167a0d4c04900fa04b4804884b046d04c603e8237201104b60988041025a01f402a800f0c1a0bec932922b1b9e0eba098c07d0262403c845847302f62a94857412d826206a414a800f00aa010491585b7041e499417d860d00fa04b45938847036a0a14146827920ee41fc7cf806109ae12442e0883684f301f40bc81850eea1ddc91f82791f4904b60d4847300fa10dc83b812d211510de0d4847302f22a9403e90ae8867421c45490ac835301f45b881a8875b01f40d4ca37201504c602a804100fa04c4007860d24560bec932900f1b9e06a402c83af075a422a1d7caf7036a0a5c14243ad82f61a7a098c2950082012402a800f075e2c9c1d684730c1a48ac17d92650946211c11f81b502ba0a141468433092211943f7874301da04c423183de886701f486044018ff21f1c1bd43e9913a3c5a1d7c04124ca08bc1d783ad08e601f4845907b0d8e42da1d7c04100aa003c2fc83ae87bf309453c811915bd0ebe1d6847300fa297c20a811521810eb603e900e8713124480685f920250a56024807d214908c62dc90f6835f1b5c33441a99e72373c4b7412b8712388a091c7f90f8e11c44fa411d92c21bec0f092c1043e1a82075c5b922dd01f6020807d01d611c409581af023a048c23981a90462158c00086e1052a1224003901d054f2dd417d8af6852b122482b42318926111c8298b7f043b16e482a41a980fa11cc0d4817b205a2ce481741a988e211cc2498007088e407482c902d20a6415c15583b103521de20d7c11d0256048c075847108e611ac03e804100aa0874007860d0ae606bc2b1817b0002122481641af800e111c20082a72039047609180eb08e601f4249804100aa003c00382311456407c08e83af10be24a40bd877924ca06bc817411d80b20472118c0eb08e211cc235804100aa003c003823102f648ac2c087df054e40ca118c12301d611cc235807d0926010402a800f000e24a402e8059155208c45f28295054f1de414f859d03990a562dc9020846311c423980550b4a3c9c6d283df0b5504ae118804101d611cc238800f00aa2c9c09585f9024601f42498447205a414c3f183b116fe26142dc8059086508c602080eb08e611c40078055164e08c4095c17b0dc21f7c81985b705f6087c111812a846301540078041164e17e409180eb08e211cc03e84931252017402c823109960fbc93383f3082a1cec3e491c123b22e5462284bf08b908c602a800f008217e421b41a983862632091c0eb08e601f4249804100aa002c0bc844703520874091905307622d0c4c2881b0f921f3c02e812523fa1d347c980fd04820a94318412380aa010403e821d052a048c03e849302f224a402c805d08da11bc2388473075a132c269812507de499c1f984150a861cec7268230852b01f42498179001e01540208b27043a24a402c805d08e613b426583ef24ce0fcc20a85431c9a0ecc14a421d801e0fa20d4c07d02f2111c07584730926087415381a9205a414c82c82ab0d5d06a603e847302f2124c494805d00b206a421bc81b07660eb20d4c07d092605e42398929088e11c4265812507de499c1f984151c9a17dc0d482ab205d06a6020804900aa003c0d486050b1215ca1d6c81b076210da153c07d01d611cc10e8179088e124c153902d20b2142c15587811082159432685e7235d0a9e03e812300fa124c0bc80eb08e60874494858b08da11bc23885070aba132c269812507de499c1f984150a861cec118c5f7075a1f3c153874d073e2e0c496925f046221343f686790de6191a2aec0eb043a01f4283858b02f211b42378471092648f4234881b0fe2485c1d6874b107647fc5c184230bca193432382a70dee2f32283c07d092605e4494846d08de11cc27684cb09a604941f7926707e610542a1873b075a1f3c3a68b83125a08c46d687ec89db124c23492170a3a419a10ec07d02f2111c07584730082015400785f909da40b410e905289db01f4091807d145601f4249817900aa003c020892900b201742fc846d08de11cc21b84cb09a604941f7926707e610542a1873b075a1f3c3a68b83125a08c46cc87ec886f19b420a8f231d5a1a9c7ca42959df63fd42768f8083534684515919882470ecc21b40eb80fa292c024800f00aa01040758b270946124c559829502462a940d489470a020bdc271412381d6048c0208055001e) (ReplayFast.packedGroup 6 0xafc198817902f60b7c17082dd1122258c46980ef0dee074c0ea80d10052163c43f83cf12bd033606382551186242405c804300de1b840bc81e10016095c02280cd037e15b42c38585050a128c170895512c603d4321907e84af242412b896905a20c763ab828485a3182c30686e884af0bf4461833102d205ec379825711f60b0405787a502960ab212bc91504ae230a0f0c91512121b8414582830ada182c30686e912d207840228257863a04644524255817205720f0c17905be0b845b3889112c600743208ecf20fe040481241d78a261b4205cc08502f205ec1a4823f11863ec40a5907080870214037817902f6010c43f825b12be02e40eb8349047e230c7d8809b181224fa0ebc04310fe095c469808504a6237c10180b9019a245403786e1008a0c84452815d02bf046446140cd82f20d641b082e305ba224447d815d11862d5407080e5114a252428692b681730214021887f04ae234c03780b906b2077c12240b9808621fc12988df04ae234c0c38223010a080c48a825b12be01bc370817b008a163457b834906960a144618dbb181225a43068551127e1b4c04d89451f95010e042806f0dc205ec066895f04aa096446f88d30172088c0c3822511f6036c06c85510a92010c0f981e11122057c022814711860d0c452890901c203bc80240b9810a080c03786e102f2031c0d5823f017223ec142860702ba230c5aa81d7008607a4448804501c20c8445241d781b2037403d85510aae229423f80e71291031e0bc817b1f620214838814b11860d240ae408591d60214127824d12be033443f408591d6075c03786e102f205ec063887f05a2230c04c82390f2e1e243d2808505de0bd402282bf02de242416b82d911a6224401581d282df0afc0bd82ad055e03d4077863d12aa224417389630c8225a4298886e810b23ac0bd81d7018e21fc16888c3013208e41da816f00de499437089150232229410383d112ca1bd418287af057e021402242078642081a042c8eb03ae0b44461817b018e21fc04c8239122a046445283b502de49940428909122a0f444b286f5060a1ebc16382c50897258c1ba8890810b245447580c710fe0b44461809924ca05ec1a382b712d23f2c08c808512890b46938820c83af0cdc19a896911ce230a066c06f0199031e037926511d6031c4af80cd88c217fa063c5e10bc625a449f8a9110b902161e888a480df01bc43f826f12be0214475835b0bc2178c4b4893f24ca2172037c08511d60d8c123817b03ae234c132826d11be257c06388c301320cd411c879b0e7e0334031806b00de22944e0893283af0d6c0eb816311ce167c4b441d786d2056c0e1808511d6091c0bc817b1186026419a82390f361e5c39f87890b4e3ec474880cf03ae074c72c844b0b160b442c28925151a258a0adc02b02b622422d3c08511d605ec12388c301320cd411c83b502de0d8c10f88df09e2357c2e489090586169c3d745c991be0214475817b048e230c04c833504720ed40b78d5f0b9209c447d83070b9b0b243d745c9810a0812063c08511d60d6c473816312d214dc2f4893e810b0d6c12e8085018e25a42db86ec8a4b435c36c90d8860304fc45240c786b6021412e826110fe097c469826312be1be40b188c30672237c0638525112203bc2698909060e0c042e488fa8a4b0974130887f04be234c131895f0df205bc46f836906c6091c2d3815b098a0b441ba8962898b05e40bd87b282b700a401784c51249031e292833910fe05bc46f8363048e05e40bd85a70b9a23ec16487af0e2e1dac38a879102b6074c06382168b9b0d8c46f824710fe0ce406888910b4e0da42e688a5256e04fc2a78787002649ca2e6c33902de05e40358217252e1ec416181191212172613889148b4f0c3c18682cf92ca2c3445240d182f205ec01582cf09a6074c18383010f0a23ec48a92d104e20ab448440858a8e1514130887f04c6257c226825f11a6097411d836906c6034495b887f02f205ec50580850026169c76040d18a8e151446f88d306d20d8c1238179028e2294035830d042e1e4c39f80d10052169e01592731121167e29b893f0bd223ac13185df12bd1646447890701de2302291c00b000a181c14f82870a460a222c6c34304c6011225bc4b70be915ee16a82db0c65157626c853a8a87070c0cc453d8afe160c88141b7866216320d8c1b7036104c62ba8130823b007408e45078ada15ea276c17b0fc5062627c818889a7095c29e44bf86f249f224dc01d0b99122600e898e88230da4208446f8b16291a236c583093511ae2bf870888c7004c069801b009d117641c8af8888f0de48f34213a4ee084a21cc379002110ce80d80151d5110162c28a8287d3071c3b843af802e1ffa1d6c0210e4d0e26239902c808f011c1bf42a78b72464a14ac5770c4909e601286f0846f16040f68a1084571d2c0fbc7f108d106a60fb8015033904c62be84ab078a08aa08ac42f11c20452096c47308e2415a095c37923f10456217881280ef008c4984049a4b200f2020c12d00fa01540038115009205e40208473142a41dc3ff80771e69010602486e1022a06a403e8041000e2dc415385c8809304540d4812d00fa01040248055025611cc50a90a1001e10e459390b282570eb408ac1a900fa010402a800f164e04c409581790dc248ac2c0823708e6))) (q (ReplayFast.packedGroup 6 0x9c447d82fb008602440bd823901a20ed44b287af07a20c24452408580d60b6c4b182d9112212d416b88d3057e09c447d82fb05de01bc10188df06ce065c0cc80170af2043c09f86cf12be22944b2813b0b1e184c414406f80d6010c370817902f601bc04282f505f602e415881d7056a435a05cc06b010a09c447d82f505de010c04886e101720ad402280cf041104ee2e785d112ca23b449940cf848e1b840bc817b0e4a099c13488d310fe257c164815b089a074c067873f0f1902e604282fb05ea01bc0bc817b03ae435a042c06f00d605e40bd80b906860d1c15c9265010902e6037817902f602e409d815f051104ee09d806b0dc20b540b7c037041504ee48a804302f205ec0378de31bbe01ac04886e111d64994102832903ae435c15a816f11a6092c11c879b076a1cfc0ea88fb06360114133826910fe257c0ad813a83ab0bfc2e6416f80d601bc0bd817924ca075c86b82b5040a1b841328045202e081c11388a502663cf2037c0430482083403582b705661b8417780450086101412092650dd225a447585e90bc224fc4af826f083e1bf2035c0430dc205e4484806b03aa4994037840511de02bc106820905ea1c9425186e905c625544b488910c8a03cc83f406f83aa4994035817902f601bc305820d21ae0bd40eb406f80d601bc0ea9265050a0bd40b781d78c7a05ec0bc90d90dd21ff20b7c06f00d605e40bd90d70c1605ba0eac06f00d6010c0bc817b0482090c05c816f850e057e02090ca817305e40bd860b0c1a0b44042d0d70ffa4362037c06b1212010c0bc817b017209046ef8de300de2454193815f05ba0214469415f8172010c37080b18eae2822042c17902f6010c1208de3051a0b7c14c889121aa405c23a84ad08ce0c143f784d30e8621fc07680b102bd01be02186e105de0bec04282b104060afc16f829905ba237c44888d300de094496887af061e0c344b281d7114905ae17a820c817301ac02180b905ba1b8410682f50e6502e648488eb065e02440bc817b11a6092c16182390f2e1e243d281d3055a02bc0b582df017105ae014817902f6043405cd01702022242057c021037101ae484804301221b840bc817b00d60a6c14b829f141223ac932832f015e08e43cb87890f4a02e446982c303a6075415682af0052162c31e810d0d0622444b180ef04a9051e12688c28173010c370829b052e28240c38208815f092c12488d3030e237a035c90900860244370814700d60bd404280b9112205ac3cb80af11d6282410182e302c902be370817b047202bc123804482d702e4448890900d6021417d88fb058205ec3d282af0c7a05ac173816f12c609564618641049b129c4b4416b80d602e444882f5028e1b84022821f02ca07bc08640b9921201ac04282f511f60b040a3804301221b840bd816d0172282402288eb048e087c11c88df02ca0ed4183826d0f5e1be44af40b9921201ac04288fb0582010c048817900de1e9c3d18799251a02bc475820311be059418382e505220a4c4b180e10c26229450d8964815f0da40bd82390496093c12688d312be21fc0fa84612559021617d82f506660cc44b488c30a721bb2037c2f502f605bc15688c301e60584299895480d7051c47d890900861b840bd8285050603342b4860b000e0834582819d1412090c09f82e305ca0b44452889112c625a407086412069010e05780b900860a6c0a34043817224240578043010a01bc370817b00d62454193816b052e01141a4834b118625a40b486f304ae224416280ef04aa0ab212bc6f302d2242448a832702f60dd44b182c70c820abc12ad2d10f5e046418282ce842f182c145416b817224240358915064e02bc270804302f223ec14282c10c1a2c14367813f12ca229437a816b25120344070844a80d702e4057808500de1b8417a8203008a0a5c0b281df05c6224403786e105ea011405780b9010a080c14b816505ca258c0f988fb11be0bec0bd82170a3e036443f813f114a01ac0708f1a842f23ec0bd85690af20a1c36781e180aa2594309911a82cb06640cb8569018f001c14340b9815e021403786e102f60d0c0a6804505660a5c16d82d905ae23ec4b1889111a602e448a82fb040606640cb8579002e005436780d912ca21fc309802b1dad02e6037808506861b84057814d008a0b6c4b186f70172230c19580c6829b0bbc4a0414785de088c1ca81650505033637082850a0e0a0a063c8c302d202141a180af008601bc3708045057e0a5c16d82d711f6258c0688965018e0bec10181990af21b3a063c8c3122a2c1408c88a50a26051a05cc34302b902be12a8179018e3e7c06381791186356c0bd8fb11aae02e4021808500de1b840a680cd008a0afc159890901de224417382df05c6258c47d88d3015e0bfc18389150406237a057c17902f61c5c3d880af0e2a4a343d281d5052619cc15740d182f20c2c309879d0f61033646182ef122a046418b88a4818f02e403786e1018e033415980450eae01bc05c86e1018e03341598045010a06ac46982bb008623ec164815d05de245417e8179118605a419580d10f621eac08c82ed114a1a2c19286e9128a25a2068c14b1b69033605c8043010a01bc3708179121209544618331019a0bbc101804511be0afc0b787a70f461c543c8928d01a223ec18382170522018c099830081a3) (q (ReplayFast.packedGroup 6 0x15a413b89ed033a080c0ef873281731b8417781dd00160bd41438297021d02c602185270a5602c405c81478c160aec2c2866e8173010c05885290dc201bc17d81db0baa010c2968529140205e405c8fbf20fe1f9c87840b98086149c294852b02f202e45b080c1927a25742f488e88173010c293852d0a5601bc17a82ef0dc205e4101823b008a0afc1598b6108d223044ae88dd120e1fc40b486f3067219048e0890d05c20b9417388f911a2223c1838251098a03bc018838d20e902c603782fb0086076c296852b0a520bac370817902f6436405c80b10562051c06090d6828f05ec0bc85270a56182c15a866f0cd2160c33e884b21aa41c480b849303a611d44a340c182f205ec1b6907081630fb406180c10162250a05cc06f008614a41f6852d0a56152417a82eb02f205ec7d880b90142082403f8a40817305e40bd8fb1045e0914131907102962b6446685df118d02c6104801b00fe110a03ec475024d01be05c868b008608340a3806f016205e40bd807d1f6241c40a5820b04ba09141ab834b117a07da05cc043041a051c03780b102f205ec03e80b921b1046601b85b6817305ec021820d028e01bc058807d02f2183405c834302be0a2a05cc20d00de01f405c40fd82f225e4487889512ea03bc115407d841a08fc11d86e101fa011415982550086051c03780b102f20934145860d05a2074c03e816703ee2d5412b80d917320462126c20d047e08ec37080fd008a0acc12a8043028e01bc05881790016093434581d302ce09645b388570b0a284c0fb8b5504ae046406cc47501b10966159825502f20a142b682d1037e07dc17282e316aa095c1038901112a03944a842579f7a052c83e42558c0e265a126c00b041a08fc11d86e101fa01141598043028e01bc058807d0c1a0a145b3858514260c7a115c64120fd075e45b88cd113222bc4448875065a1bcc18184d281fb083411f8043028e01bc05880fd070e075c03e860d063901f60bc8fc1221e42040e9807d204d075e1c38757050a182c16881d681fb1d5c07e4119823222aa0fbc7f5116d03f6106823f00860aec50980fd05e206ae1918b0e81fb083411f80430576284c152814700de02c40bc81ab0512181c0eb8fc1222242040a58495045603f20ebc1d702f207dc35d8fbd20fa2ab488641f782f241ec8848b8b1541075e1058321064622ac46581198232246a0d5c20d047e010c15d8a13036a06ac11d814700de02c4007827f03b61e2c105807500aa0c8c0fb80cd02f2293c87081d721bd07de0bc80011f82444484090f3110212540fb424b82f2232c4558951120209260738b54840f03640eac6170c2223fa0e9c5010c3e11fa06cc9130d22254a066c17921ce120487190e10b4a1aec4a840b18dc202c411f823b016e053402240b7852e0acc06640b181620364003800f128222f405b8607053e15e427085a30c6619642b940b782f604544a08b0516b6120405b40d981621b840bd81d305060a244a083430ad2181c582820b02ce087c022882105b226ac06c8481022a23dc45f88cf1226254443e888d05fe0cac37a84d283a70a6c14f8b0516b605be0bd8481016e045608a911b08ea40a208ac473199902de45f88a10232244a058c6e10c1a02c42ed828b052e0d0c0b740b18c1a1b844a085b7043e02c414b829f063e0d2c02240b1800e1834370817b050a0d0c02281d505ae067402a84811f86446c841902900fb11d44e3406f828e083402186e1048201bc05880b700fa250450481150c1a056e0e98284822b250436b800702f6076c5828b5b03c2067416b82e5050a15b43058115094618fc0ad41e180ea0154212911280fb010c106814700de090403e41d78bfa17cc48c40b78162010c106814700de09040bc817b016e1834142815f03a71834003824304821b844a08a0903aa0ad452e40b7808608340a3806f0486090403e8941160a2d6c05b88cd03a624720eac4e90b4501f60bc817b086e01f486540b182f608340f0824102f2010c0a3815f00df0904370806f03c2081c0eb81d50c160a2c16a80b0840f090c370860d0b6e272414541d7848602dc0eb41e18dc2250414b8a0883af233412086e102f205ec3ab8a0905aa0b7c488889701de41c20e9c119115901be121828905a2181c2b492a30bb60a0c120817902f6208415e8361057e0b6c16c816700de23344bc891d1206235c4bb889702d20cac37a830501a2184c269825921aa45044428919160a26ac221406f8512181c2b4856d2546176c0ea8b0516b61204037811503a507560bc817b0a49074e251817b02b61b648489037228212540b6c47507bd056e251817902f614fc8479035225204cc24988a2828f08345318042827f176c037813b89ca140c1f640b9848a0974105407b84ce01ec11640858db223cc49388cc80df176c0ed406ba23e1aec88c4043810a0834021806f010a250403586e102f609041218a09052e0ad416d82d711f6258c10580b9054206742b482891606078205cc8fb122a05ec00392070bb6181c16886cf12d225944a2861322810216037806b008602e4042410f89e2011205cc2f505de1b8415a80b8819f02ec20f80be810b0bd4177806f00861b8404280b994121bfc022408585f6021447580b9066e0cd40a340b980d60b5c469808511d6092c16c889102da0b6c4b186f7057e) (ReplayFast.packedGroup 6 0x426592670a5e01c430586eb0c0e15b437083ef00d62a5c1bc804302f2083410588470476209c1f88163087a128401284bb097a004404080db13420a0c41081d70496095c0ea8126811b0bd43a040718002132c933852f00da026404682e105aa01c442e91a9094102360368099011a1b8400084cb24ce14bc022823b09e608341388071093d026604686e1050e0acc15d84a3008a08ec279408d85de1d5c144407189761b8400084cb24ce01b4143828b0eae0bd442e91a9094613cc2c380250476285a037c8b511921904466406d808600040bc817b09b24362021c043052e01bc036860723860b9416d80c7054101b6038804301360234036806f052e00041058a1d09020262038c0430136023400084cb02f601c41128699151e103204dc0b9016d0236046806c813305ec08a8951114223dc309894f05ce223407084d9206d023600084cb02f602341f788430812144426c8f57223e1c2c81b406f80860d843678043052e0d8430386d301322dd415980c680871b84021806f05de0bd402284f10da6026600084cb02f6143c038c3ef00e101be021809b12821b3a021c06f00861b8457b404380de010c04c85490a8a0004265817b00e20fbc34c820a80df0004370817b05de0bd402284f100e2010c17a86e105de0114278806d043e01ba021c6e101360bbc17a8042813708342bc829f0c0e1b8404d80a1051225040038045043e067a050c09b0dc20bbc101804504be043a04dc2f50686138204cc00109961b840bd8099043e088c02282f502d628246cd823f00e20fbc413816e8133053404c86e109e2011417a8758813300040bd806d00de01c2046c00102f601c626c876680df000426586e102f60fbc54b820b04120bd4022826104c604ec20985111086136489f8f57223e21dc4b684710e42173c46d406d800205ec26c914080d7210c25b4043808a087c4ff810e800301bc17d82ef008622f4050804300de0bec04d80cd00d60004046817f02f6139428084eb1ea644ec88d8403022a24ba035c0a1017201ba000c06f05f60bbc021860f02ce02345ad809b019a05fc0bd8001033201ac03686bb013201bc17d817b0806447a036c8ab127201c4471406b808601bc17d81db014201bc17a82ef0dc2087c02282970002066402182fb013603340bf860f02ce02345ad817b06f20f5403588ab00da115c5b78355092e26ac048813310e501ae0bd86bb00d6100c04cc89f026640da036c8ab127201b444140018142010c03782fb019a0bbc3078167011a2d6c17a82eb0dc200040bd85631a5e34cc7ab8f5109ba1aec42d885111561d8c40f812f03ba083c101821f0bae23c40228335049e0afc14b890106121c5c3cc8239012202641aa888283bb010c03782fb013603340bf88d9041211546dd408d808601bc17d809b019a05fc05082ef044a005c5cc808c833301bc177804300c62d6c0bd82fb0136139428091190e1640c20bfc50307d6139a09dc0170f0d043e14f85790331028604d806f05f6010c05880a102f205ec838806f05d60bec04d80a10276105417a816302f205ec7d890d90002158c0a58ad9025e1d8c42d86a302fe1154087417f80de0bac17d809b014204ec17a816302f205ec7d8814b21b2158c000812f0ec6216c20a8ad90d461d7492380a5045e08242f08cc910f104ee066841500de028417d804302f205ec0ed842f109619b483840cd808601bc04d82fb016304ec0ed40a180de010c2d880b100de0bd417786e10142090437e80cd056606c4022826b09dd033605880a10dfa0eb4120809b00de0bec17a82ef00861b84057895704d615b402282dd050e139445e85010c72010406640b180de040c02140a1813601bc17d82f505de0bac02186e102f2028411782030476011415980b1138a00940df81eb0c02076c27285d502fe141420a88d91f762b6483d40b180de026c17d8043016213920e9c14b0db241fa0b4c8bf116221d445d88891132038c259416582f23f047cf8fbf1d223e2c36c8101112d02c62a88503087a0fb40ed40a18dc213cc05880a10136127a058c09b0aae10f405882088143026c03782fb05d61b840bc814701421054060845508ae114c23c80d1010a3efc83f8ad902962334087c5e1118d03464ae88e90bc22562042c17901a23e7c042908081a305e424c90f3155a3ed2060c4f3087902860a38179096203044a1882f01423ed450c8f9e816333244a1409b808614ac294854900de0bec0ed83ed0162026c1b48297021e07d40688203255a250a068c0b10136010c294806f05f6076c1f68297021e07cc1b481d3017215242a282ef02f603441438007082626e495b81e10ce903462a380b10a8a1b8403782fb0086076c23e809b0a520fb414b810f05ca07cc15f80b90a5a14ac2a482ef02f615a4303896f02ce145c08a88db117e254447b895310fa253c0b486f50672094c068409b80de0bec02181db0a520fb405881d3017214b42a385150a8a0bd417786e102f60114123821f041227fc23e826102ca0a7c95b811502ce044446d88bf11422544446887d120a24ec18686f5013606da0e9c2f505de1b84138810f05ae1c944ff410f8a92151434c8413002e065a05cc2f505de1b84278804505660bd417786e109e201140ef82970172159c2b68287000e067205cc2f505de1b840ee80050172))))) (q (q (q (ReplayFast.packedGroup 6 0x155434c836506de0204116410580024912040c11b020a0fac1bc855f0aaa1a6410783f30102004409c8025004600041b7836b03f60194265813f02de35646d9817b02960bac60e91e1041a49ac11780a3005a00bc93a416f800205dc0b88175183a1c0c8fe8bd7030235746dc802f0062052c4bd413f80020194265854d19fe33cc67c817b05d604fa09cc00100ca083c2a6817702e205bc37e81a3040604e409f8cfe8273000409c817f0002105a0bfca2d1bd505be00084cb02de33cc6838cf902f60bac2138c5d041905be0008065099605bc10682eb145a359c6e0817b800214ea0b7c00100ca083c2a6822f040605bc09fd1d1051a04fa0b7c0011bd635643ca8db2827338141d981628237157c2aa840a820b157c2aa8699041e0fcc2a6837924ce05bc0408011020a046c679843d000210540128d01158233e208dc00107e60de4008810524ce105405582eb0236009417d813902f6354c5438dce82f700040bd8d591ae61cdc5eb417b80022b0209ccd5d1b72059c70e411b8a9a157c21e4105a4ce10541bc80ab0ab60dac0bb81710abe0dbc1ae89910dfa0f2c0fd8139023605a4082871b057a05ec1d98deb1b82393c0e282ab0ee105ee35e8b791b660aac6fc416991663812082c105116637aa082c0010d7a0ecc7238e4b020a0bec72a41398002157c1b785ff0ab60f2c689816902f204e468b810505f6347a0bccd071a0233e42ad854d06d60d7415e84a50dde346c1558499105a281c2f08c0282df157c2aa869906ca0dbc116411b86de0dac0fd855f0ab60f2c0b88173028e05bc0b68a95146a046c58e416f9bde1af4706416d83a2072c6f041699a1e39346834167800215720b2c5831879058e0008c1c82c30004389415b800248ca0a3cb691a1e0ecc721413b886a02f209ac4cb05d602aa097c5770351049e3058286823309940ff40fd8c0e325a066c1df052e03340ce85670ad206fc005828681bb14bc25040db853e15e40e640d98b0a06ea068c1bf04be0702066c005000e06fc2b68286818f09ac06f40c186862a6a05cc225040902de10f81ef0335028616a8a2081370b542db871f24c9026623a92bf14da4804076861b04a20c3c10c8861098d0216303828880e315fc2b9406b80ba20aa021c4d709b24562000c6e10002010c30682fb00e201ac423926514120264042829702b6176a04cc0710dc201ac02192651412183400084cb05f61ad435b926707de2a2c28784e90da901ae03880430002132c17d860d0d6e1b840358099050a0d1c1058b2904190266021926500d6010c00084cb05f6183435b86e106960462035c06b00860d641b48a44810b05e40bd84d7219d01ae03880430c1a000426582fb0d6a1b84035823f0476011404d82b304aa0a2c142800f108a2c9c58140718086183400084cb05f606ac35a406ba4ca010e0008179008601ac036c4d9251d01ae03680010996499c1f78a97011a01ac120843110e2082403881610df901c6370807f04ce2dbc022806f856623d2035c0010996499c036808d00de21742c385850b0201ac54b8043087a151c29b807101421a1c1738179010a1364840408582f216445b0929080e301ac03680010996499c0378587152e10f429b85810bf6023442e8585008605e415981b503620344042929120fd01be036807d00e201ba03ec379108e0eb42f8407180da023400084cb10ba499a037c06d011a1b8400084cb24ce2a5c037809900e20114159806b028e0584021843d004a02e40df40718dc201b400084cb24ce2a5c037809900d6051c046816107de010c1778757041601c441383f1044e104c284807d0495026611d80c080df026400084cb00d601b454b83ef24ce010c37085450a8e14dc29a843100de0bbc05b86ad082502de0a382b301420b8417382870c0e04d405b801d08fe05e495b81650496031c3479081221e409c23a8768818f05e4466895312060924456406f80d601b400084cb24ce14d40a384310a6e151c2a28099011a2a5c1f780430dc205e4106820b0476209c1f880c7036600740d6828b05060374303803705c20b7c03781d708fe2d5412b80d901f9031e00084cb07de082c2a28099152e0de439c801081330004265806d152e499c370800b018e211c04c884305ee2e7c21e40c780160004265806b00da023493380430dc20bbc13d81c112ae06fc42e823b02ba051c02280b985ca028204cc00b0002132c035806d011a0fbc93380430dc205e4106820b108e08ec41383f11342057442e824b028e026431a80b900fa44448879027085a2d840b6409986f201c42a380990d0a315405bc2e5037d02663038a4f1b9a0a12038ca9706f210f423c84c30c5e08b41b08687149e1a12035c06d011a000426583ef24ce010c370852f00d601c40058161016e0264106820b108e209c1f889a110ba092c03e84bb0942182c15d828480fb05e431a80b9221e01f481340b98c6a05e40fb820704ad02de2c285870945026600084cb24ce01b40468071001609ec42e828105de14bc0b080070dc201ac54b83ef008607044ab81bf0476080c21e804507220afc17282e303d246a406e816500de1e1c4e0816902f2074c54e40718002132c933852f00da0234038856d013209f44ab81630c161bac02184a10976028626c806f82f244448408fc1029601ba04cc06d011a) (q (ReplayFast.packedGroup 6 0x8b4693870d02da004c6d98cf9051e4afc01589ea845b06646a980570005086e0b98175179229bc07089fa833336f40cc821b1b060164167421b9b7a066410bc4031b9d08066de84771b0506666938d8302da36cc147819883ff021c0dbc0810e1906966938dbd00260aa467c41998062183c6c1855b0aaa12140b9836502ea376c368839d0d76373a0c7c9911b8d05b60b981771415053e0bb817302ea26944c480e112fd04ee6a9805f1b8d027e018836f06ba49943be926500620dbc1ae824506ee48ac17d860d06ca1554012814f013e04ec15d82ec82770a2c1428729031e211204fc02506ee48ac04f82fb015601942db813b0756156c0bb83650abe0dbc0ba8579045a0f4c18680130102012c7148e2d03862fec0b0881c829f49941bb922b013e0bec05585b7027600c42ad854d06ca157c1b784b108760fac0a78579045a0c341e9414f8c1a156c2a6836b06ca1554344898b099e1b54358409fa4ca0bec306813b06ee00c41b285550afe0dc452786d5029e009404f81be829f0dbc1ae8244827700c41b7835d027611e4522413b82760ddc2bf814e82ab358c0bd8dbc829f2f942aa836502da15a436a85770062156c2a6836f06ba0bec93286b10942198c122828b108a0a1209dc55b0a9a0d941b7813b004a11e42c385b709420aec0df814f045a161c01286fb02a905b62ad854d077905561b5836f04022ae41bb927d1299053e1b5817702e60dbc50589cf040104ee018814e815b0dac0bb836f02ea07fc0fe801f002a0132018c0ad0062006c0bb81710dfa156c1b5855f06de05d40aa899f03fa00541e4804c815b00c400d836506de055409d80ad0c122bcc0b68013045a16da056c155027606641b5835d006205dc0b886fd057a18345f2817702ea15cc064857701590666018801b02aa04ec0bb81710dfa0dac1ae856d0afa05b415e8007063502b61b58365015905b60bb8175009a0dc40254031806205564c880f385f60b2a033c16114b500c610b817702e21bf41b583650abe0dbc1ae81a5064a00c46dc806703fe351c1db81cb255a055458f406782ee05c437e80311b7233a409d8199064a069410b809106d60d942af855506de05d41938af30e3636f410d81fb1ba61b541d98dcf1332277c54a8b0116421b0c19485ff065a2c7c290825b036d00c609d8199034a085c0bb81710dfa0dac1b78067076600c47008af303f6379c0e280f282770de4006813a81e70dac1b2836f06ba1b140794031842e0694033817702e21bf42ad854d06d60dbc0ff8031093e03ce249817702ea267401689e28063156c2a6802f0062127c0bb817509262602033c1990c120c940d2821702ee05c437e836b06ca15541b7832b03fe0ca407982fb0b6e02ac18e832d00ce05b490387790daa1ac43308c3d00ea06542ed406782e205d4033432d82ee05d44db89f900562c6a195c325064e03cc194c54d0cb50c9e0cc8609064a05dc0b886fd06d60d942af855506de0bec055831d15e61c6c0fd86d50bfe1ac432b85b4864b156c2af83ca833306944f2817702e21bf41b5835d057a183417d80ab0516019400580bd082a066218fc60d06370bec14541a5842e37040bb81710dfa381417d9265015608bc032831d02c21e040d28bb9039607147278e4315e637aa09dc54d02ee05c42af813a842f0c6c2a6855509c60bec67c89911a0e124c0bb81710dfa340403284cb041a08bc0cc8415017a002c8fa8cf9054a0aac10b8d1a863b15342aa837909c5053e17d814e86370bec055403b80c6156c2af803a862f09643e987a8861f07140c1430d82ee05cc009808686171084184c5c107fd0c1e23989d082db0c1c0b68e0c860f07140e58dee860b48043a181dc860705843c04301a42e06ea17fd1c103510aa62ad855f070a0aa217ec0f508d10bde910875f03ad0aa61e582a885db1b5462d42e7884e0662171d1b503bd0b4623380f580061fe2079c17102ea03cc4f789d701ea27e2079c0f317ce03c455840f381e603bc56742cb8a9a155427180aa827f0e2c00187d28103010408d83790abe155434c820f07e6020409f80ab24ce080c175817702e20b440028013017627a416589e906d60d941b7835d1ab236cc6c28d2b029604cc0bf42d18a9a157c00891cf003e10f2167c47702b504fe040820f07e6019409f82cb82ee05d40b181dd075647f45a280528003000492542c98002226a163c00115d90b16000848c858700045ab42c1800212e215cc0010a150abe0008acc855b0004360415180020542150c0010ced0a6e000895a8527000449a429180022032140c0010f7109fe000924884fb0004314427780020fda138c00116c909be00089d284db0004711426980024742131c001247d09660008b6c84af00044c2425380021ed2128c0011549093e0008818849b00045bf41d980020762125c00123a909260008a68848f000490d423980022782115c0010aa5089e00091ee843300043e8420780022e1a0fbc001087d07ce00091e283d700044dd41e180021e3a0efc0010e0d0776000870283af00048f041d58002490a0e9c001102d06ee00091fe836700045f641b1800246f20d5c0010ac906a60008b948007000400140b5800202d20ccc001239505fe00087d882df000490e413f82360fac2af85550d32297c6c241398556126416540818abe) (ReplayFast.packedGroup 6 0x2f2038c37700e102b619d819f033a0b5c05640f581ea119210dc2fb02db0a240b6828a842301740a58493154505b616a820d02da082a0fdc56b041608240cf89b904be05ea01ace890069011e92c87c5008e0e2a0f9c2d7008907a603080591e41079603081b789b6170c11341a3867602b20ccc315031f0be4022408b88b6022a0bdc313067a01120bcc2ff1975031e22b80c682ef0e5c0dd41759d8a1b24761417385fe0e2a0b8c5d922c611d481f410d85be04320b6c343006d05a6294821082c701d42b9415b8a720d3420286ee82ab16fc90841378be604dc0d4414f83ca07a4022414785160a1c50f83130089051602e824a805700ac29140c18056030204dc02b0135028601580a0827b00ac283413b80560a5209ac02b0bdd04a6015862e824b00ac535411b80560ac2079c02b045103c60158af681cf00ac50440e18056051205ec02b0e6502b60158724814b00ac53b409f805613ca01bc02b006d023e015808e808b00ac022409d97b2353c5dc408b80fe2dba040c38300cb47640d9403b80c20b3a018c2ff0e7500be2c28c3c805b0164125402b806203842aa855f0116104c0408065132200ec1f981630756077c3a581d724d6056c386800500560274149809f1b2e35442bf814b074a00bc20a802d0149027e0158101005e052c04f402f875600ac0bb817102ea03e44bd8487005e0e9c23c92750afe02b204fc0e1132204f204ec08b07e600ec018855f0aaa104c0a7809c80cb00ec045803101020fcc2af85550826018c0a7870d00ca0aa404ec15b08e633da032c03101160fcc0db8d90807701940708379011600c404083f30056016402e809d013e053c386816d059600ec679846f24ce082408082a91ade10541178a811ace15fc6bb8be50e36096a01dc03100b20174070809f029e022c040870d02da0b2c04e83f30056156c1b5817702e2157c1b7835d02ea264409d83cb007610540a385ff0dfa07ec2da80e70cf60af40bc80bd020205a415581c513b9039e018808b07e600ac0738d070e5e345a073c03101160fcc015810105522a0472540bd8062346c1548e4e813f15542af84130115027602e805901c2022c01880811a4a35440a7870d132233dc1548d90806302f404f84cb02e205cc1b2855500ba049408f8d63013a28c401886d31c721a3c51740e18236022a05ec1611c5a02ae2dc81aa813f027c2aa855f2516022a04fc55f0aaa022c2058d35013e02ac0b98171145205d44ed855b0aaa363423e80e315c102ae0558d63029600aa055c09f01560de4015855b0a9a05dc0b8855f02ea2644710849f0926270c5028ae501de2ff413d89a31a060f2c0168c4e813f05dc0b98a0b01160fac1bc817702e2027c6b1834f0346268c05e813b045e0084107897c813f00ac0328de7013e052c0bd82eb0416083c134855b02e215540ba8d8d08fa038407389d8813f00ac0ea876101e5022e04580f10a9a157c1f68031013e10f2079c14b025204d411640f181e6022e2a6817702e205cc2aa821b02aa03c40c784e701560c1404581990406001405d81f305da35ac26d8d7e83e700ac0bd8d6b1ae61a7403083f903e50c16015817702e2353469d84db02f6348c12787e5194e105405e8023083634e2078c059031e05540b8854d0aaa139c0158175060a0c3426b80f0861b05540c7854d0aaa139c1828e69005605c40ba84d901e30bf456a80f113f90c161fd84031cbd0bb6015817b02ce135c73441559c72055469a80590209055671c821b0a9a05dc0b881730aaa022c043800505da389427384db0156055410180ba85db05dc0b9830d0116083c505817107de132c0aa86fd034608bc4be42cf892a0bf2165cd5919fe26441548dea84b735fc0fb8d7a84370bac10d422d82962e040eb421b815615342aa84e4842f170c46a4201882a089a049c49305f900ae0158dc70126086c6de41a5851a1e0a0c7c54d0aaa30b2015c02b1a4e024c10b8dbc831b0ec45d0402b831e024c1f9802b1ba605dc0b98063010e0634186808b1b6633e410781a51b82146c3ba8b491b9615d42bf86070f15063e04983f302ee05cc1008063010e06946e0805d00c2063c6a9420180ca024c1f98d2700b60fbc6e340938126349c02c8d83036e36f2049c0931b8e018c6de8199034a360c6e089911aa607fe02e81b788e6056a0ccc17702e607fa0a7c013036e0c3209dc17702e202f4002870c812717040498d53029e370420e92cf0fca0f5409d8002829f053c26584d501560bec6ed414f86ee0f54049813b1aa6373c2e0802b1ba60dac1b2836f06ba0f9c3ee87db104a06640a7860525660b34210857f1b7226f46a341999b9e17041ea802b1ba60dac0bb817306ca157c2aa836f06ba15d42bc8d471b6636f42058735041e08540458d26829f376c6a983d50056374c2a6855f06ba10ec37681990842053c6eb419986ee180c2c18572829f05dc0b886d9137e1a4a049c0311bb613540bb81710dfa36e42e0806123f500ae1b5817702e60d94307802b0126349c50582a2812700ac1468d8308ea01641828d82805736f40158093042e349a049c02b07e606646a982010c1e156c0bb817102e615540458d83090a05b4107814f1b660a3c5368aab0eea024c0b0421b87f2373a015c2011b7a183c2ad855502ea360c242814f04360e0c04087c70eee))) (q (ReplayFast.packedGroup 6 0x16e409b407589b2050202ac17b041500ce04880c90146045c03a803301f2015405480a301c6425407084150455038e210830b147620ca051c0a9006603e402e80a300e902a60488075045e027a048c091015200cc07c823501c601d208bc0552131038e02e805501464262054c03301f216e42cd409180aa446401980f900ba09da03ac03301f2015403a805d04ee4522019c0e30122015403a80a902fa045c8a4803306363d62054c0e300aa01d400580a90796452208bc11701c502a605480e30b7a015403a85670016059c2bc815121b5059e07184d703b2015403a8567001605448a540e3812201542b3800b0316109484a80a9075a44540de80e322a615e42bb85b922aa059c8eb81ab035211d40ec85f3177a1fdc40284650522010c2439157074e0ea41d584150b2906f602a818b084a454c0c5842500aa42541d691150b7209dc0e981ab00b21ddc92782b91eb61db48ab88b91db6059c1a787c08317015403a8569228a062c86d85790aee452c8a49147015216e42f981d90362132c26c8bbd07de499c8a783f3082a0cc461b85ea831705f402a8075012200cc0548f5900b2062c0b385752292452c10a8664831701d402a83ad00ce444a09dc5b922a503fe2dc914881f301d402a8fcd015203fc07c8fb30af23f547e9813b1f9e038420a822b0b7208bc0ec926509b23f6209dc0551fa601d47e685bd072103e602a80751f9a159c00580f91f9e0e747e940ff80aa02a403a8fcd02ce15dc2ba8fb31faa03e423a82511f9d03e607c80c900aa1094070809f045e10541158fd281f301542128fd300aa02a407c81670aea29ec7ea40f98b72047c7e140e380aa0ed2051c14b015201542b3800b000e000c0b081d503be02d43fc87750e9a491c20a80a307520384062848716ba03e407f810101c63b6c8ac804b0b6e070c107818b03024372071c4d704a6038c116412188ea081a08fc5ad03a5045e2e0839081ef058413740c982ce15dc02a80c920e603dc06481670aea015484d8575090209cc054805500ea424c04f8117041e28f208bc475051e29b40f78b530eea080c3a38121178503de0648569001e059c0058567037e0dc407b81c30aea02a402a909b00aa4afc8fe8239213103de0b385750aee015403a8ba721b616e423c85a5090e081a064c1670aea15dc0d0805500ea159c00580c9174e436c2dc85a505220944872813b0576038421281c1082a0e1c7d940c982ce15d4054805500ea159c00580c9045e06f40e1811f013e452a064c1670aea02a402a85670016032407b81bf046e070c1d68116823f0a3c95f877501db1d1c3fb8475028203b408f8160822f3a4c7ea8101022d03de0b380c90aea02a402a83ad1fa63f542dc82bb1fae11d414840c98152015403a85670016052c02e80b5082a077c0ee92470e9647f405180c5074a06fc152823301ee03fc08080c91db10e962ba805500ea15a42b3800f0016070c1b892bf074a452a054c05500ea40e41de9043200e0f3c81d80e1084a10547c7814b00ba02a481482bb070e23ba054c235015249ac81f85b923ad0f3e02a800b00ea40e41e5c5c10ace05421dec055123e0ef402a900700ea40e42b485670016054413f903b099613641f7904505f60a1435a862b17390ef602a9007092a15a4152827b0582411448f81a9037620ec90b8834876b3ecc21290dc873b16f40a843978016034c197833f867e02ea119c00b00ba08ca0b3c39700aa3f440b382eb041a08bc1058075228e15a42b3800b212e01741ce8285054a08ce11981de873b083c146819504d2437a1cbc05500ea451c2b3800b084a45441cac5c102a1059e02a816722a2170403a91470723159c005815082cf015403a9147084a3f440708415212e059c05a926922c10e1e11780b481c3159c00583a50ace002c1d4926701c20fb21c1d267140216c44234375839649021b7c5b30b5d07b60f68a7d09110dae31986390982373217bc2f70515098612e82610f0d0d96106864f01cd02b614480ad024d0d7628286d4845b017411642a980be0aa20f7c47503dd099616e826482c7003c0b140b7802a02da1aac0150935068e16b81a2864b0c64192425b8a06096a1a7c01f08d90d363ba845c806b0edc0e5803517350936249824c8693007c00a84388277002c003911521ba04ec8a8434784c229c21a0c6b50a561ac219ec4df24cd099613292a886730ca476e81c71da50cde1bb8164866b135c124429d85320a74022423380ba08ca199c7c50fee1f82198c5b9047217cc382426d89b225ac59d41ef889e29b2024c3b104da01240d540f3808a03cc0f781968593420c1bc908706620b241bc90870b7a422a198d08308e64012197c01b01a6033a15ec2a505790cb6804849120250cae195832d09ee13e4539432d865629bc27f8c74865713d427d84fd14fd0ca676190df0396432a193d0cb21a20ec486643258d5222f218ecc4525f62e8a18dc05b04ed040e0818668861b03f46e680da860b19ac333834107f90bde06881c116ce05ea044c475051e12b2043c0870ab202220abc4af02ad0bb621583ec81bb0e9c06e83a4859715fc52742bd851a15020b9c3b102e5033615980cc85630a5c01b42a98b821cc214ac05905ed086e306821a852716fc0d5415b82b6239a050c3130141096e2948451011d08a612f836906b6) (q (ReplayFast.packedGroup 6 0x109c3134121813a058a085c10b07da499c26f8128821710c407c812910d9023e03f810a810f105409b40198032023c0b3831b010e0e140d083970212162484b903d22b6049424985b902424572043c31b039e0e5c2db92650afa083c11780870cba3b8a043c2fb06ca086c00383970afa1834069813703f210c423189f7078e096c04341cf86360754248839705f64994117837f200e493c3bb82fb0b6e49941b2820f045e29b48d7909b054a09520b3c01902ce0c6c0e781fd021213b47e841fd872e49942be822f1fae109c05a41cf83aa0aac927874882cf059c18d8fa10722425a0b3c31b1f4209640ea909d0afa0e5a09bc3790d4e268a05fc0bf026b00cc17884be817f16241cb408f8c1a0e5c1788136809b05843c091af054a09a4142401986460cf400c804d009f008c595842f14b10136026831b011e013c7e983a51d25023e191857f072d013600c8323026a068400f80130316073c1e1808f009a010405f410b868e082205fc5b700fe0fb420a9265045e04247e880b5212d023e1e185570afe09dc235401986460684047810b00ee008c595842f0eca15fc265801902ce07f422c845b074602fc11784870e3107f6115841316550066191810b011e010400c408f86460cf400f810b165610bc11581fd011e116c38841fd965608ac1a9410b83420e72027c05d07220584055915a809b0134027810b045207f2191c3a7072d0bc62b682fb0b6e08b43ab832305e20ea63308284873b0bec2db926504ba0e72134c28d04d10e9e10d82fb24ca010411790930212451c2be914d092a0dfa1d2c5b910cd0e7e2c1856d026d0e7612283570459006600c8446867b10b419e413785f616dc93281371325062e00f818a873307141819240872f08cc916439180ba019a1c6c56d036a08fc14e828486ff0aac5dc877f0ada485c5d9437d85fe2a4a06cc32905c20bd405ec0e1017a03620d1c957048213bc42381a304110c6e020821a836f06dc0d584150fee0c6c258437188e60e621b7c4d504910866146821883cf079c06c435b85760c7a1a7c86b03550ce68d988b88653182c182828a8427084c231409b81360c7a165c2a505950c963c08bb8846f183411b40c983a61ddc0e281bf01910c76235831b890e479204dcad10c1a0bec04d82888633124452a430f85560f9217bc1c707c903260e283e4805f032401742d38c160aec09c42bd892600d20d3c3b3077d04060e281a9036646cc8fe81a7057a0c3a01ac10100690b2e8e091b3071a26bc0d3427789760dba139c57500e1041e0838427084245b2137c31905a503e621580f884d70fbc192820c84cb008c1d1425788b20f22129c08d008908de2b982338066086a116c3b9041908ae59585030ec908662548d2883a31254147847509522fa20d2c0ab084e49e20b3c3390652059c0e8911683130a2c1898286830701941bf4167838a0ca20abc471214d053e30286cd0c6504fe7b285bf03563d947988033001e1fdc5ae8493092a3d640b28f6281cb039415a811a81cb00cc2b4828905160b5401b405582ae06240728a48806f08f4121803700a9035602280e70036035406740e184760bbc0224095812a3d7a065c5bf1f0d0306019856b002a30ba04ac0c11f0611c404a82511ee9025604a8f6b01823e0c2b380770246096478840959e7203047c184710e5e124c04a8001082a0f5c30e8f7481833ce430780c11d16059c578892b1e4903061158f2515e203047a8860f02ce032c55d8f7481972bc40608f510c1e059c0e380330ad20a847c381a50306032c3ba91fd0fee06cc1ec89e681833ce410c8f6b01923e14792847301822afc3ba40c18c1e059c57882191ed63ce40648f85003e04fc15982b7054a15d401985690ace08b424a8d2916621fc41d5883b074e192c3d0854b0b26060c14682890c6a0c64070814f0182014a116cf391f0a08647b5801f0ace08b41d583810f86485c694422d966e0372115c4731e49086630781671e720ec412b849310360c741f984cb07b60fbc7ba41ef892207b60d587f716b907562488922839f00cc32f41678dbe059c4cd8697038311cc12841bf854a4a9c0c141bd8eea1e043b6416782ce1a5c20086de8317004c21c4167956e1ddc92781bd15fa059c3b6818a82cf096438e80330ad6268c1618166837b09641d6871c83173bfc2ba8ef882cf3e0c2ba8f7c807b49643e2803d06f9051e24a81ce827f00cc2b4856702730bdc143413786460ee2051c35b014503860a78e5881a3099414340c98ace0aec01280d1006615a40a38b67050d0276064856d0082436c86f80e10afa439424889230ea2493c04e813716223cfa04ec00b082a109c7d9809d20e504de248869b071e439c3e79217073e41cc80c813905562ee47d98835107a08bc1cb8ec2822f109c09f40f98862023a070d0df0b02432a064c041001e032487182cb21bd032606480e116b203e40208033245a41cc87385bf052103e6020803301f20dcc87240f996b203240708033220612fc87f91050b72038e26c824681c315fc29e858721a243fc2dc8219073e41e424a82ab0522185432540c9808203242bf90de81932d6402090df008200cc003922d20e640648738b3b0fe21fbc92387430f7e3b0c1e284ab03da105421790cb14463eca054c06101ed028e13580ce81131aec26c80888123) (ReplayFast.packedGroup 6 0x1be80e81d721b9013e011842f0eca05a4058403da44249b44b840318b7e05d2000c1910082086c0008191060600c40368281007a19b414d9076807b0e1420d835120ee43e42028493007a433c234857d0aea19ec16587f080630cc41b2806d04fd0006000821b0c320512000c1910062086c7e085bf06f200047df84d905023ef438d8fb9049a0ec40d2400184363f042df849100023ef4303816d05d6136431d4031870a0f54037803d0b16086c1bc8191009e0dcc38d861903561fdc03c84150062420439e880680f3499c2658281111611a2027c19100f2105410d861904360de412581cf2222136402c8323009d01e6037821b03220fb493383f30996037c3038a9f00f1037e10d837902da0bac06f881b076604ac4d181af06da0722095ced10c763b3a06fd0810c7641fa03cd07d221a443c09a90d480df0234010812b04820e0c1048871019e10ac133807901be01bc02242318b8208c21c0c0b124cd0646839849314aa43741c08fb3084e1cec3e687cf24d6485c0c88b5d045e4994873438183da439c17d8019108e432a0adc415198e056c50041ed8926072e2df81ec826b0aac09a884103950d5e1ab8363048a21c21bacad70cd10d4620d835086cb44441cd90fa868f01741734331a0fe4204220907683cb106c0f242cb85960ca200ec01d029d0c8e7a389a31f7d0a5614e854083d70ecc1bf404f9d9e40940278a9283c7124c5c441cb892220420e4d027052a3d220d7d025052a3d1a0d2d07b034a3e7a01ec1af046200f20d7c03d031a16e4869418d803218620bac1bb242e11cc4f381738b8a020209bc4d903b102ae0d587f709261edc0184091856a0c8a023c2b5024d00f601e90dd0082086c0368347048d00f6023803d21d6006488284d921be010414091010c0e05b4175838120f2124c3368211124610547dc82c3026e3d0a01ec047007a006487984d906f2024476290db00820a048eb824721de1d7c2398607086605b48e782eb20ea01ac7da4091a1da072c00c90f309b217cc055823923ae29d41f287f71002496c11782a516ba165c10684870ce2190c17590f1035e1a8a01ec047007a02440d585a90fee2d742499072812300641bc90e7008202444d183651e9102467e0842700ba063201ec01906ea00f402490e6807b06ac92c87c502e610541f683f3007a43844d48eca807b06ac92c8173082a0fb41f984190846074c92781eb0662083c37a86bf0412082c117811b07c229d404882bf1d8633f40ba81c90dba078c01e417382e60e2c1db8ec286eb06ac0e99259249e0e1c1ba8b4b1d850e1e2d48fb28703437c76483b300ca11cc80f437f88e601921b2c05908910c9e1d88064808f433c86683272196011c0d543018602283201dc4d700750d76073820c854311cc150426d88e609b21a9c4d903c10d362df915884ab11c412a434788e64072192c75f24410c8e14c8286864327c401983ae8617005c56543098b72170489743038b82214a178c5b910a9031e06180c701750b4e2f980910d72175a167c695028909de2dc8f74846b08d42df8a74847b161c002823d0149098604f80a5045e10540fb42438b7e0fd211ec09f082a0e1a0aac2ab02a908ee13e8b47016904660ce8119033d01960328380845b16f42e1916483fb0a4c88f41fb84760e32051c25f014505f61b18260815b182c05640e1847e03820b4c52702d10476060811c829f16141694009801207ea03dc32100f5049601989b0809b05f4026410980c2041207bc04d01ee006402090dc81ef01340848041009a135c030824f059e1f9487281fd01ed0426020907281ef01c486d409985e23c8a033cefb13463e02026c04d0212086c019800f04ee019c00c868b20a642b49159265045e07e48c7807122da124c07b8099231903de932823d048616dc17d860d024a0a7411682850cb2053a02dc05b01ed0bc64d18eac84ef09dc026c60d05f649942db822f041e0184026422789ae01841134099851e11d45f487ef0fee1d0c8fe8803069a026213bc21b0082003c0198019212a49942fc822f03f2455a134c0591eb5096e2dc8ef084ab000c472422b8922124c84e41d788e6091a02fc05f00ae3d6a089c303177101c6019811280cf006410d807103ae08ac030804100ce3f42115c019043601c419a81d78b960174241804122a101c610d801900e2075c114c06100061f940fec41b0611075e0eb8033001e3e9493481f90bf23fb20fcc2b90649075e02e80030fca0c2c02084ed212901c610d860d03ae010401980711f99075e10d8019066a01047e7805d0732010402e81d724d6017476d9145212a12ac0a58235144d077e1ae86b081bb153c06e412984420112090c0d70f0d042e030805d0f79013e91b89e6806b160c03b40198636013c09480190216183410d8121203241cc932849321c208bc01a85f30b723b0c043840e839f06ac09ac7f724b212443dd410b809e077c30683850342086c09a8162817f0ecc023404f82520c6c00c81f9017e042c2a3804f21b502fe0e781a1017e086a09ac1350b1107e600c816721b5073e1cf807682cf15fc03b41298032073c0b3831b0c1a017400c821b024241cc870814b0251077e00c858b0c1a048410d41678032059c0e7c31b1f65059e02e801903be1d2c10d8033008248b486d90730b06052c5ec90e48253)))) (q (q (ReplayFast.packedGroup 6 0x3ce07981ab013a05820a1c21f02d60112024c049209a412475483bb166501260d58049017e3ab20a0cee11db22e94771413b9e4e3c7478f8e87034e3ca209cc54f09821b4c2754137852e26aa09ac577052e07d40ce412b9ef63ddc09b8f20811b3dec7bb8f2109b20232083cf5d18763d8a082c21f03e2043a07fc297008903ee23b861a81eb16e42df90c281e708b41a640e38b7216fc8b240e183a6042c00140dd843e066c12f820481b30c2c11287cb0ad215dc0cb835f04120a1c16b80f31681034693383ef152e1a642a2843c8187017402c8f08817b06641ae40a78c120be4372809f83be1ada036c5c10275006e00d806c8123180c048401d88220072018c031003902365b587f9028100ee0b98246803b007401f402f8a92104a00ec02f013e00ec04680c3017a0c647d785c30082029c00e8e8f08360df2061c08d14ae00ea046c09f011a3e9401d809f005e010404680c31fda007474b82e91f25030e04f808d017a030c017403b813e036401d802f011a03447d28fe505423e4206cc08d013e00ec7d28061011a027c068869d00763e940db8fae81a300ec04f81351f4500ee04f802f00820234068803b0b0a182c15d801d029e049c1458189004a0a3474a831f05ea0ca434e82e100c2089c070804507c6079c083403b8076034404f802f01b24004053cf9b08e6029c7fc40d9811a027c01d869d01a2027c017814b04fe13547ce403b813e00ec09a8fe2807700ec068c09f005e01040468fdb004a053c7f6813501871a740a58f92813f0cd404f802f00820234068801d0186036475c814302bd0366017808d013e034406180410576182c145801d05d608440ab831681a3034404680bd233a16fc1e040d181f6027e0468181011a04d4167408d817a027c068808d020a3eb40b18fae81a302f404f808d00ba027c05e80d105ce124412190c881a3124c1a3409f805e027c02082bb0c160a2c093858501b2030e020835a813f038c04f802f1fc60c6c7f280d10272030a04fc02f063603d480080250b0e010404f80a50c0e10b426c8ffd153e03742cc40f5805e0c6c07a80250b0e09847d740f5808204ac24a80250b0e0294130842d1ffe11c40a38b3101bb0fcc1d580dd1859038e01780bd01c603d485480bd01ea00bc07180ff0273181c02090ab02da0bac1a940ff817a03d401780e3018742ac03c80c281eb00bc05e80e301ea010409580250b0e43141998293219103d60178041025600bc05e80e3004a161c01780ff004a161c13090c681c703d4071918902d211cc827412b8c0e027e2c3802502720acc04f80e102d903d624a805d05fa03d426c847320a2161c012823b082a029205ec31b005f02f4017812b1f9e295c7d0412b817a00bc02e82290256425205ec02f028a054405e8fd682a305447ec81638b7e07ba0a8c39702ea16047c78fd51f4207447e84145805e051405ec151011b0aec3058585011a058c194812705160b8405e41518b0a0e5a0a2c02f02a2051402e817082a300bc30682fb072e16dc106822b041e06d449182850eee2122082c83f015503ee2488346816b20fc02b80ca805f02d40178fcc81a316fc26c827e805f02d401781351fb23f5c2df80250b0e09840a88fce816b02d4068805d020a03ec12540b5816a034434a83c0816b034401780250b0e027c052822f082a02d484e80250b0e098484f40d181a204d48a284210b82089c8a24181815e0512068c0d1028905d61cb82fb03f64992068c3970436161c06840cb8b72032a0b8c00303aa16fc2dc91a282bf0bfc2138a9282b716e405541579dee0ecc8ac412b89260b9a07fc05d04a903ae020914a81a3010407f4031893a00c2057c5c101d501f62e0825a80f3055c849403184f201bc020803103b6010c20284a300fa453c8a29093229a018403c407d80de10140208031008608ac0e59159213e01840494079892a1b64095403180de00cc0108031048201f4046820d0412033c2b6887104f609d41078267008a02bc47a80790386022c1f7826b099618cc0c0877523fa1fdc0d984670b7205c204ec06104d101e617282db015d01be1208021034615b42c08847041221c417a80cf04ce011415988f501a206e2036c0d30026012a01fc03f01ee00fc036809d026a01bc2e090ce80df027401f806f026a432c7d8901700f2108424741358c1a08cc166407980da0274867802f02b501be17d821b108e057a036c03f013a0e5c10d80190b0e057a01fc03f00de01b41818227084201e2036c06d00df00fc03785bf204e3f04873847300ba0b1a037c03f049601747e08f8b026a3eca036c30300da01ba0b4c2590bd900be1bb802e81c70094020823d0871030e2df80e2807f027401f830300da0a6c037408385561254160403f8046013c21780830eca00d44708265016214b44c380c3007e08bc21c804120e607e4872415ba03a437487d9077029711cc148409d800200c404e90cd01ef03dc10d409d80020274874803105f6211c83a8fb509ae052c93482a8813b00c4306800120360064866839705f6086c2c2907524ca027487881fb036a43bc1428475043104d623980e28063000487985bf2036436c2398031060243a2018c0012036436c01890f28257056c10b403d89b200f2041c42f0106432c52f901681bf406c36d90ec80f33edc7d981c11f15) (q (ReplayFast.packedGroup 6 0x15ac03f807b06221b3c240832b000a12041bc81db00e6010c47e889312ce252c0b7805480e712041bc81db06ee01cc3118a85129501ce00283790536019201bc0730089006e00280c1003600fc1e0803a803700dc00d83630442034c00987868037003c2b880c5050e025c16c82d70035025e19d8013012e011418a8650818b034c0068313017605ec19f804481770b7c16e801a806f02ec26b80c1006e092401d4037800a15c4007828b09ae018414482d5006e08048fb40bb801e15c4144828b01820de41bb912105aa0a9400682c9092609f401d80d3018a0d0c1a280ba818b00dc19740c18ad615bc1aa8030817f00140c140b7800a06a201dcfc300763f147e386db1f1900ee01d8fc2805b001401640b5800a06ca059c005035500ee7c68473000a00ea057c0050ea50206002886680e70884090406d808a15ec14a4047800a000c01f80c90366011c74c4025800a3f540d587c50fee01cc0128fc9002a3ffc7ea82a11f3100960028fd500da3f8401285870b560d3a036c06d1f5501ce7f5837b1f3101b600281ab0926194c3fd8fea80af00141254021822a0b42002c019000a02040104005800a006601884f1029a0334129400585e201b4002802100ae06f400180190052058402e883f009e10a2036c0050042015c0de80bf00060064071405780060634010c5c1016602d41848057114e0eb40108241108e0ebc10482eb04ee083c039821c80af01b402e8057022e02ba036c057015e00141d9806c80af02d418485c101661a541bb8279004a161c453832110be09dc153805704aa01b2059c0b3016b1a54001804d046100760968b3a800b02d402e801d000a02da05ac0b5000a20fa05bc0e3058a171a039c13300b207740bf872d029201cc06280ba816b02d400285c6816b00741bc80b7016a11cc34685b90b7e001478089a301b102f6104811b041502de02080b5800a038a00ec695000b00140188005019a13c400e4005800a0206050821b00820202050c003003101f63b285610d6d001605a8005016d007605080f0800b02d4002801d00f90286179818e803b030408e83af0039001605a80bd09e20eb412088470412001403e88f5014226aa05ec0b5016f000c18440b581ee02ce0188308815b000c00040a7838e071477e40a38afe0ddc527409f8006436c026914e81370fbc58983ec812b16841f74093a5860992046cf4b00ae3f0a040c5b922310196026859b03a61ddc0d587f7011604b4040806516760fcc1d5815704263fba045d03b008607648aa4047a3fa011a024c1c716e5011e0e381bf05ed00560268007800600fa002c2230179000e00182fb029a00142bc829f010a13849328007068603740f98778800b000c306814d05f6027c00a80050dde2c0c1a0400580060014015856b046d00ae3068573001e026a00ac34b24c9001617d860d029a16dc932809f014e0ac41d440038342000c303857900561e2c0a6829f0af2181c002808b000e1de40cf859d0621001614f8607002a001400380fd010a012432c80db04de470a002c29f0af2181c3bc8005033d00ae001829f008e04bc0828579061600ac0458007029a1de409a81c3008a0bd427082a5068a0d0c17180c70215022e082829f0af2181c07e808505ea0bbc022857b0d0209bc06d404780060a7c2bc830b0056011c02080fd010a0a9417a82ef00920244022821f021e070c051810b05c5012614f808501fa15e4303836b04de1b4c2a7830c802b0a7c3038579002a02dc09b819f04460c44022813905ea269c343404780060a7c2bc830b01e5001608c82e50621000e002804701fe022c02480d701c20b0c001809500ba16ec78a40498aee00cc2b58567092e01dc02480cb00b22dac0594049836606ac8ec87f706f60122023c005015a02dc09b83af011a050c0a6822f008a039c17a87011522082c02380410692034426580cf01ea02d408980930725033e125824700b22bba046c005011a02b409b80b7029a0114073816a815b001407f808b015a033c06b40e18ff21f1c346812306f617642dd906c81b30b0c06540d78b3616ac01d40ad811603fc002804f015a033e0658059000602ce34685b90bb102b60d981ab23b21fdc1bd804906e60abc09d408d81c2042c34e80ad025a02341388169232d02b62de85d904a1022e00280ff0d2a06ac125802d15de02cc0954005800a0054045856b0066473c0928033002a08943e58b0501b21e1c104829701ae05ea045c005026e050c0a683af028d011e1058143029a039c00a860b02da0a14005818708be11ec088400581fe049407f80f3000a15dc0198569029a041c02380e701ca0a5c1434047806608240a18195008d001607f80f3028a02b40038005024a053407181a92366022c11780e7235e0a5c0fa82a50506080c1b3408b8412083417a80cf0a2e022c1764145815a03fc0798145000e0534305816d01c6092c061814b045e039c1018a75052e150a0a5c0070412050c0c98046815b03fc0a680ad026a050c0a3c0e70249050e0a68143041105060a08ea6815b03fc07980ad028b041c092c0c301c6092a083c04f01c606a412591c12366201402c8106815b0534071824b018602b411780e714ea0a5c1d040ad829a0824106821f05ea011414b80ad00b204fa07fc017044a05341d78033024a082406c817d01fd) (ReplayFast.packedGroup 6 0x6c02e804680570024050843d070100762a884070129005e01982e1001202842a2879f06e900460048065242e02d48ec800f003601641bd80551e61003e00480a90022000c01f804d20b6019490b800f20a600c4755903b002e4164805801d03da04c48234017a076019490b8163208e0ddc2bf8a4f003900460078009000600fc0268011002e418c83080b500c2019405b91fd24b6485c8d9876d1d5a13640a98971005641241758415003e02942b68020802f0024001803f002202d405b91fd23661db400b8065242e00dc0b38b5d065a020c0f6904e806f00dc7468eb102aa3a8a01bc065242e2d74243846b065a020c0628f9a802f002402680b320de0ae480a40118c1600841758379001e0024001803f009a004483184d900e601e401b875f201a01ac161801680230024305802105de0bd41bc8003007e013438d8065016e00dc90b91b300820a8c01982a5241e01bc0b380d500223aa2037c0251f3a1cf47c740418afa0ad433f804080870024001803f00630204004401780863e52008c0551d45003e070800980ae02140188085001e00241d680ff0215002604284f1010e04740378225002e4ba4185800900fa004435581ad008a0bd405c406f810a003c037810a810f0334042c00f016100a65388208800b0014014406d800a01b2023c005008d01be002806e80fb00148fc4077800a0a52038c0050121019e00280668087001404c4041800a0ca201dc005031500e600280ce806f00140644033800a049a017c005135900660028084801b00140064011800a0042007c019001e02cc01b8033005d00de05a91d9001e02cc3fb837b20560154802400f801e036201ac04d014d00ce21787651656132c1f980bf00ca0eac90b8092801f02c400780050436136488f400f800a003c0c580150166013c017c26300750056002821a801f005403b800e805707dc01c81e0802b3d2c2b6902900420bac910876300290086002816c802b001410d81fc801f023402b400b885e00bc3b240058066002c00a800f009a010401090072126427c26c82290182425484d8607000a1e2c84b857d02c64272010c00b001e00cc19b8015009a0104803909d213e1b6426c80c12136181c13980b5019647f4175820b0e56425a00ac03f0006003e00580dd0082420a005c0210b6e499412e82fb001e08dc00a800b0c0e010406e802b01b201c419e911d00fa132c063402b802a037401b80210082036a010c01501ba02c4010801501ba0104019800f00aa444c26c8165018e4472010c01501ba010488f401580420104001803f002a002c041860700560014139915e805707b48a64021800600fc00a8041009a0f748b540158082000c0078033007e0134005871b02ca005404f9161208a124c15e822914b60e44772915924b20abc7ec838f010e04fa00ac0b503da02dc8fe8339228d002e0208021001600541ee9166802b010401080030016438c026916900f207b4062824f01d6009401a808a80170084001800b007e02cc14780ec801700ac02080210006002c81e9019002a071c82281ed01a208d481c90431f1e160c03b8395207500ae02080210056005482284d90086031c8214043808200ac0108015208a00cc00583730afa40ec1cd8395207100ae0208021000600cc23a80e506e615f401f802b051e010c12884ad22a61aec8ac40e58006028c0328495242e439459d804d22d5008606e8021008240a408a80c10146136424a8493223e4474038911281c7031401240e1800a001a06ec00b006213c4066813d029a011417a82b7047e146414281870409036e06d911d09ae031c84140dba106086c0388a572225036688980d9016302a401b402f87da02c4281802e8187030c02b40d980aa420a055c4730155035e8e080b681a7011411080bc800b001408f408b800a022a068c005061d033e00281008193001406440cb800a05da063c00504fd0316002859a818300140ec40bb800a0562055c005048d028e002820680e700148eb4065800a06ea030c00503610086032803709ae01840104065800a0de40329127227601cc8a0860d046e0bec2db92650afe083c11781b12272202c1694073a27640cc11c829323b21fdc1bd911a80cb44ec0ad908c8027004c104820b06be05f417786550489015600280aa809700140e74037a22a01cc8678389006e44c4816828f210e015476a87bf156a1d143a387731072061407d85d3225d00de05d80a3000a092c890804b0082019400680368177001489681ab0f8a40b4239837101763b54890801f069e160c8438291226502ee0028327225901fe002837e80e703fc039404b80963b5203cc00503a501560208073001a0152039c03700ad019602e803a80ab00ec028c05d00ad003600689a2809700140f5902c806f01647a7402980260044006c56b075e003200dc0050559003600d800d00520a9403f820d10e2082419d8128805300342b8800f0516062400982f5006d003600d800d06ee0de40098359005202ec14c82df05c20b7416a801502ba120402881db0756012c31188c51126242c4a580ef00f1012e0078571002a0a2c2b78305000a005401f837900e605e40328fd703c64272014c01b001a003c2b8801300520a1c15282d905ae0b6c0258055012f082403fc22f00f7001460b4055802a00fc15f83610ae2))) (q (ReplayFast.packedGroup 5 0xb47bd4025821200a40168f208043005403c8259015200767f781ed1f49005e00080b30fee005400789e709b2135c77b400b8102002a009c009000202cc00b80210026009402687f70e8e003c0e0807f08e6279c07491751c7e42847ed80bb01461334268848b046a11140244013803a0034004801700020084026802500263b9a012c009002e000401880218006037c874401d802e00b478f802d002a3dc405987f7016a4764150837b1ecd005e00080a92289004e77682a11d51002e0568008800f001c00440018012000c01f800f0012000400580130076031400480b5016602048ec87f706f63a4a009c0010016004c0078051002e181c05980250fee01d200bc00b0012008417580b30f8a1fdc015837b1e11004e004800f000202840058013007603147ec8ffb060e3c52009c009014203140408ea080170024050804f001a002a008c2eb0079000600780010012000c01f80110026005c305802105d6009c00e802b89b20c94039401d801214740598081242e1f1400e800d06f63d62013c0090142453c23980ae802f002405080170a3a02cc90b87c506f6453a00bc017004e00347ac802989b202aa013c0090a3a02cc04092170f8a00761bd8ed8802f022426c801705d6008430380ab2295005e0f0826d2299004e05987c50fee0dec8a440118012003c00080c5016a019490b91d906f63f32000c011001e00240018001070a02840d08017004e0d5c014860700420bd400e802b013615142a383f3126e11f401780330026088403b829d008a0b6c31a403380963a7c0ff8ee2805f00e400440298022009c00b800f0012000c0008385034202d405b91fd23661db40148013041e29b4071402980ca485c05a91d90051009e00b80110012000c0008385001e003401380b500ca02dc8fe91d9242e46cc3b6802986f60502013c01100120284303802105ea0bbc0148369053201dc16d80270aea01b413781cc804f0044303802100520bd41b48077054a005c00680630012000c000837900f608bc104820f07d21dc40e2803500ce020c75d4017802200dc1c280090142068400e80170136023c01340178c1600840068029056a005a014c2ef05ea034a00bc4810c160084177800900060e1405080330546043402082e1002e0f34014841501f2132424380d7071d00a600480a124ce238408140278012028400e860b00420bbc0018385013600ac2a3802900660a8c013804104ad00a6305802105de0bd400482a5056a01141108096804f0de4004800303420a8c16e836905be00a40298027005d00de305802105de0bd4008800906f2068438d8071008a088405e80130012) (q (ReplayFast.packedGroup 3 0x1c05491530152001c005800d0046002400190dd002a45640188edb000a3d6c00780790eee0224034821522aa071c0c29151051a04c400c801122ad0036021800b000e00347e78edb003e001402f8056801b010c0058015000e003400f800501850036749836f1dc9002e005800100260144006801500390036114801280170034004800b0025003600b800900020034003809d0035005e0098001002a001c77281e51db5001e02180070002005c0108013004a016c0e080b300f21fdc3bb924f002a007c00280091e560c7445c8f22804b007c002801500ae01640f480291ef5008600080170042003400a80250152) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40642 : (runProg 6 (evenMask 217) (s40642,get4 s40642 0) p40642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h41 h50 h51 h55 h57 h69 h74 h75 h77 h85 h89 h98 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s40642 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7172,(R u1 Z13 1)⟩,⟨Z1041,Z5036,Z1041,Z1041⟩,⟨Z1941,Z5695,Z1941,Z1941⟩,⟨(R Z2892 u118 118),(R Z6410 u98 98),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z292,Z4033,(R Z7319 u75 75),Z292⟩,⟨(R u89 Z1299 89),Z5183,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z5811,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3093,Z6708,Z3093,Z3093⟩⟩,⟨⟨Z567,Z4461,Z7554,Z567⟩,⟨(R u32 Z1521 32),Z5353,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),Z5978,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6877 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4745,(R Z7789 u118 118),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5541,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2605 113),Z6168,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,Z7025,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7210 u74 74) u118 118),(R u65 Z126 65)⟩,⟨(R u85 Z1124 85),Z5063,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1993 55),Z5730,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2984,(R Z6534 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z320,Z4161,(R Z7362 u75 75),Z320⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨(R (R Z2238 u75 75) u105 105),Z5832,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R Z3130 u57 57),Z6747,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u13 Z628 13),Z4561,Z7597,(R u13 Z628 13)⟩,⟨(R u96 Z1559 96),Z5380,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),Z6028,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z6909 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z936,Z4819,Z7840,Z936⟩,⟨Z1812,Z5564,Z1812,Z1812⟩,⟨Z2668,(R (R Z6216 u74 74) u118 118),Z2668,Z2668⟩,⟨Z3572,(R (R Z7058 u75 75) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z183,Z3856,(R (R Z7254 u74 74) u98 98),Z183⟩,⟨(R u85 Z1186 85),Z5101,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2038 48),Z5759,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3006,Z6572,Z3006,Z3006⟩⟩,⟨⟨(R Z350 u69 69),Z4229,(R (R Z7390 u75 75) u118 118),(R Z350 u69 69)⟩,⟨(R u32 Z1414 32),Z5261,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),Z5853,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,Z6793,Z3175,Z3175⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4632,Z7631,(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1602 96),Z5408,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),Z6080,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,Z6951,Z3399,Z3399⟩⟩,⟨⟨(R Z988 u81 81),Z4888,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,Z5597,Z1852,Z1852⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z6258 u75 75),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3635,Z7094,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3877,(R Z7281 u74 74),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u96 Z1235 96),Z5145,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z5784,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3043,(R Z6612 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z471,Z4353,(R (R Z7526 u98 98) u118 118),Z471⟩,⟨(R u96 Z1452 96),Z5293,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2342 u105 105),Z5871,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u55 Z3229 55),(R Z6845 u98 98),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4696,(R Z7758 u98 98),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1648 96),Z5480,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),Z6120,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,(R Z6998 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z1018,Z4945,Z1018,Z1018⟩,⟨(R Z1892 u33 33),Z5649,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u55 Z2796 55),Z6350,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3666,Z7142,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z7179 u74 74) u75 75),(R u65 Z23 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5046,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z5700,Z1959,Z1959⟩,⟨(R u113 Z2930 113),Z6418,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z296 u69 69),Z4053,(R Z7326 u75 75),(R Z296 u69 69)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5189,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u41 Z2192 41),Z5815,(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3104,(R Z6721 u98 98),Z3104,Z3104⟩⟩,⟨⟨Z591,Z4493,(R Z7559 u118 118),Z591⟩,⟨(R u32 Z1531 32),Z5359,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),Z5996,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,(R Z6891 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z921,Z4761,Z7796,Z921⟩,⟨(R (R Z1787 u3 3) u33 33),Z5550,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2626 u119 119),(R Z6182 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3510,(R (R Z7037 u74 74) u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R (R Z7217 u74 74) u98 98),Z141⟩,⟨Z1133,Z5068,Z1133,Z1133⟩,⟨Z2004,Z5738,Z2004,Z2004⟩,⟨Z2989,(R Z6546 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R Z326 u3 3),Z4173,(R Z7368 u75 75),(R Z326 u3 3)⟩,⟨Z1377,Z5237,Z1377,Z1377⟩,⟨(R u48 Z2248 48),Z5837,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,(R Z6755 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4573,Z7603,(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1574 32),Z5389,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),(R Z6040 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3352,(R Z6915 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4843,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1817,Z5571,Z1817,Z1817⟩,⟨Z2672,(R Z6224 u74 74),Z2672,Z2672⟩,⟨Z3589,(R (R Z7063 u75 75) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z187,Z3861,(R Z7259 u74 74),Z187⟩,⟨(R u32 Z1203 32),Z5122,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),Z5767,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6584 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z374,Z4241,(R Z7397 u75 75),Z374⟩,⟨(R u32 Z1424 32),Z5265,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2292,Z5857,Z2292,Z2292⟩,⟨Z3184,Z6800,Z3184,Z3184⟩⟩,⟨⟨Z724,Z4653,(R (R Z7736 u98 98) u118 118),Z724⟩,⟨(R u96 Z1606 96),Z5412,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),Z6094,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3420,Z6958,Z3420,Z3420⟩⟩,⟨⟨Z996,Z4903,Z996,Z996⟩,⟨(R Z1865 u98 98),Z5618,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2743,(R Z6264 u75 75),Z2743,Z2743⟩,⟨Z3642,Z7104,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z256,Z3881,(R (R Z7286 u74 74) u118 118),Z256⟩,⟨(R u96 Z1242 96),Z5150,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z5789,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3048,Z6626,Z3048,Z3048⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4397,Z7531,(R (R Z481 u2 2) u9 9)⟩,⟨Z1463,Z5302,Z1463,Z1463⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z5891 u75 75),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨(R Z3259 u119 119),(R Z6851 u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4705,(R Z7767 u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5490,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z7003,Z3456,Z3456⟩⟩,⟨⟨Z1023,Z4981,Z1023,Z1023⟩,⟨(R Z1897 u33 33),Z5668,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u55 Z2807 55),(R Z6364 u98 98),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3675,(R Z7147 u118 118),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3769,(R (R Z7185 u74 74) u75 75),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1112,Z5055,Z1112,Z1112⟩,⟨(R (R Z1975 u98 98) u118 118),Z5707,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2958,(R Z6430 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z300,Z4101,(R Z7331 u75 75),Z300⟩,⟨(R Z1328 u25 25),Z5196,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u41 Z2203 41),Z5823,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3109,Z6734,Z3109,Z3109⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4509,Z7566,(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1535 32),Z5368,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),Z6008,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z6896 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z925,Z4774,Z7807,Z925⟩,⟨Z1796,Z5556,Z1796,Z1796⟩,⟨Z2647,(R Z6198 u74 74),Z2647,Z2647⟩,⟨Z3531,(R Z7044 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3828,(R (R Z7222 u74 74) u118 118),Z161⟩,⟨(R u55 Z1155 55),Z5072,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2018,Z5743,Z2018,Z2018⟩,⟨Z2993,(R Z6558 u98 98),Z2993,Z2993⟩⟩,⟨⟨Z334,Z4193,(R Z7374 u75 75),Z334⟩,⟨Z1385,Z5248,Z1385,Z1385⟩,⟨(R u48 Z2259 48),Z5843,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u117 117),(R Z6762 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z671,Z4597,Z7609,Z671⟩,⟨(R u32 Z1578 32),Z5399,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),Z6050,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R (R Z6922 u75 75) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z971,Z4854,Z971,Z971⟩,⟨Z1821,Z5576,Z1821,Z1821⟩,⟨Z2676,(R Z6232 u74 74),Z2676,Z2676⟩,⟨Z3615,Z7082,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z191,Z3865,(R Z7264 u74 74),Z191⟩,⟨(R u32 Z1212 32),Z5133,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z5775,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3028,Z6596,Z3028,Z3028⟩⟩,⟨⟨Z379,Z4289,Z7495,Z379⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u41 Z2307 41),Z5863,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3207,Z6805,Z3207,Z3207⟩⟩,⟨⟨(R u13 Z738 13),Z4665,(R Z7742 u98 98),(R u13 Z738 13)⟩,⟨(R u32 Z1628 32),Z5417,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R Z6102 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3430,(R Z6966 u118 118),Z3430,Z3430⟩⟩,⟨⟨Z1005,Z4916,Z1005,Z1005⟩,⟨Z1869,Z5636,Z1869,Z1869⟩,⟨Z2750,(R (R Z6276 u75 75) u118 118),Z2750,Z2750⟩,⟨Z3649,(R Z7131 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z267,Z3906,(R Z7307 u75 75),Z267⟩,⟨(R u89 Z1281 89),Z5160,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u41 Z2144 41),Z5797,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3052,Z6668,Z3052,Z3052⟩⟩,⟨⟨Z519,Z4413,Z7537,Z519⟩,⟨(R u89 Z1499 89),Z5306,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2351 48),Z5954,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,(R Z6858 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4717,Z7773,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5503,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2518 113),Z6148,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7008,Z3489,Z3489⟩⟩,⟨⟨Z1028,Z5001,Z1028,Z1028⟩,⟨(R (R Z1923 u69 69) u117 117),Z5681,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6380,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,⟨Z3699,(R Z7158 u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3793,(R (R Z7205 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1119 u21 21),Z5059,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u55 Z1983 55),Z5720,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6442,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4121,(R (R (R Z7357 u75 75) u98 98) u118 118),Z308⟩,⟨(R u89 Z1337 89),Z5202,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2209,Z5827,Z2209,Z2209⟩,⟨Z3119,Z6742,Z3119,Z3119⟩⟩,⟨⟨(R u13 Z621 13),Z4537,(R (R Z7592 u98 98) u118 118),(R u13 Z621 13)⟩,⟨(R u96 Z1549 96),Z5375,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2403 48),Z6020,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,(R Z6903 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z931 u81 81),Z4789,Z7815,(R Z931 u81 81)⟩,⟨Z1800,Z5560,Z1800,Z1800⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6211 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3540,(R Z7050 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,Z3848,(R (R Z7248 u74 74) u98 98),Z174⟩,⟨(R Z1169 u21 21),Z5083,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2026 u119 119),Z5747,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2997,(R Z6566 u98 98),Z2997,Z2997⟩⟩,⟨⟨Z346,Z4212,(R Z7385 u75 75),Z346⟩,⟨(R u89 Z1399 89),Z5257,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2273 112),Z5848,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R Z6771 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z679 13),Z4613,Z7620,(R u13 Z679 13)⟩,⟨(R u32 Z1582 32),Z5404,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2437 112),Z6066,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z6927 u75 75) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z983 u81 81),Z4865,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1833,Z5583,Z1833,Z1833⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6242 u75 75),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3870,(R Z7270 u74 74),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u32 Z1219 32),Z5141,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z5779,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3034,Z6600,Z3034,Z3034⟩⟩,⟨⟨Z400,Z4333,Z7500,Z400⟩,⟨(R u96 Z1445 96),Z5284,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u41 (R u13 Z2314 13) 41),Z5867,(R u41 (R u13 Z2314 13) 41),(R u41 (R u13 Z2314 13) 41)⟩,⟨(R u55 Z3222 55),(R Z6839 u98 98),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z743,Z4677,(R Z7747 u98 98),Z743⟩,⟨(R u96 Z1644 96),Z5473,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),Z6114,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R Z6992 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z1014,Z4930,Z1014,Z1014⟩,⟨Z1879,Z5644,Z1879,Z1879⟩,⟨(R Z2757 u50 50),(R Z6288 u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3660,(R Z7136 u98 98),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z285,Z3993,(R Z7314 u75 75),Z285⟩,⟨(R u89 Z1290 89),Z5172,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2162,Z5803,Z2162,Z2162⟩,⟨Z3078,(R Z6684 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4445,Z7543,(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1507 85),Z5333,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2361 48),(R Z5966 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6869 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4729,Z7784,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6160,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z7014,Z3498,Z3498⟩⟩,⟨⟨Z1035,Z5015,Z1035,Z1035⟩,⟨Z1930,Z5687,Z1930,Z1930⟩,⟨Z2866,Z6394,Z2866,Z2866⟩,⟨Z3706,(R Z7165 u118 118),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3760,(R (R Z7174 u74 74) u75 75),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1070 85),Z5041,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1943,Z5697,Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R Z6412 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z293,Z4041,(R (R Z7322 u75 75) u98 98),Z293⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5184,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),Z5812,(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3100,Z6710,Z3100,Z3100⟩⟩,⟨⟨Z573,Z4465,Z7555,Z573⟩,⟨(R u32 Z1522 32),Z5355,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R Z5990 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R Z6884 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4751,(R Z7790 u118 118),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5543,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2615 113),(R (R Z6170 u74 74) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R Z7028 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7212 u74 74),(R u65 Z127 65)⟩,⟨(R u85 Z1126 85),Z5065,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1994 55),Z5731,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2985,(R Z6536 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R Z321 u3 3),Z4165,(R Z7364 u75 75),(R Z321 u3 3)⟩,⟨(R Z1359 u74 74),Z5228,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2239 u75 75) u105 105),Z5833,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R Z3131 u57 57),(R (R Z6748 u74 74) u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u13 Z632 13),Z4565,Z7599,(R u13 Z632 13)⟩,⟨(R u96 Z1560 96),Z5381,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),Z6030,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z6911 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z958 u51 51),Z4828,(R Z7848 u118 118),(R Z958 u51 51)⟩,⟨Z1813,Z5565,Z1813,Z1813⟩,⟨Z2669,(R Z6221 u74 74),Z2669,Z2669⟩,⟨Z3574,(R Z7059 u75 75),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z184,Z3858,(R (R Z7255 u74 74) u98 98),Z184⟩,⟨(R u85 Z1188 85),Z5104,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z5760,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,Z6578,Z3009,Z3009⟩⟩,⟨⟨(R Z352 u69 69),Z4233,(R (R Z7391 u75 75) u118 118),(R Z352 u69 69)⟩,⟨(R u32 Z1418 32),Z5262,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2285 112),Z5854,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3176,(R Z6796 u98 98),Z3176,Z3176⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4633,Z7632,(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1603 96),Z5409,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R Z6084 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3412,Z6953,Z3412,Z3412⟩⟩,⟨⟨Z989,Z4889,Z989,Z989⟩,⟨Z1853,Z5601,Z1853,Z1853⟩,⟨(R u49 Z2698 49),(R Z6259 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3637,(R Z7097 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z247,Z3878,(R Z7282 u74 74),Z247⟩,⟨(R u96 Z1236 96),Z5146,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z5785,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3044,Z6620,Z3044,Z3044⟩⟩,⟨⟨Z472,Z4361,(R Z7528 u98 98),Z472⟩,⟨(R u96 Z1456 96),Z5297,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2343 u77 77) u105 105),Z5872,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3234,(R Z6846 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R Z774 u77 77),Z4697,(R (R Z7760 u98 98) u118 118),(R Z774 u77 77)⟩,⟨(R u96 Z1649 96),Z5482,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2501 49),(R Z6130 u98 98),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3447,(R Z6999 u98 98),Z3447,Z3447⟩⟩,⟨⟨Z1019,Z4946,Z1019,Z1019⟩,⟨(R Z1893 u33 33),Z5658,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u55 Z2797 55),Z6351,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3668,Z7143,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z7180 u74 74) u75 75),(R u65 Z25 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5047,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5702,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6420,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z297 u69 69),Z4081,(R (R Z7327 u75 75) u118 118),(R Z297 u69 69)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5191,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u41 Z2193 41),Z5816,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3105,(R Z6726 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z611,Z4496,(R Z7560 u118 118),Z611⟩,⟨(R u32 Z1532 32),Z5360,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),Z5998,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨Z922,Z4763,(R Z7803 u118 118),Z922⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5551,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R Z6184 u74 74),Z2628,Z2628⟩,⟨Z3512,(R Z7039 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3824,(R Z7218 u74 74),Z158⟩,⟨Z1138,Z5069,Z1138,Z1138⟩,⟨Z2007,Z5739,Z2007,Z2007⟩,⟨Z2990,(R Z6548 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z331,Z4181,(R Z7369 u75 75),Z331⟩,⟨Z1380,Z5240,Z1380,Z1380⟩,⟨(R u48 Z2249 48),Z5839,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3144,(R Z6756 u74 74),Z3144,Z3144⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4577,Z7604,(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1575 32),Z5391,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),Z6046,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,(R Z6916 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z967,Z4846,Z967,Z967⟩,⟨Z1818,Z5572,Z1818,Z1818⟩,⟨Z2673,(R Z6226 u74 74),Z2673,Z2673⟩,⟨Z3591,(R Z7065 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z188,Z3862,(R (R Z7260 u74 74) u118 118),Z188⟩,⟨(R u32 Z1206 32),Z5125,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),Z5770,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6590,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z375,Z4245,(R Z7491 u98 98),Z375⟩,⟨(R u32 Z1425 32),Z5266,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨Z3190,(R Z6801 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u13 Z735 13),Z4656,(R Z7738 u98 98),(R u13 Z735 13)⟩,⟨(R u96 Z1607 96),Z5413,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),Z6096,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3424,(R Z6961 u98 98),Z3424,Z3424⟩⟩,⟨⟨Z999,Z4904,Z999,Z999⟩,⟨(R Z1866 u98 98),Z5621,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2744,(R Z6270 u75 75),Z2744,Z2744⟩,⟨Z3644,Z7106,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z261,Z3885,(R Z7290 u74 74),Z261⟩,⟨(R u96 Z1244 96),Z5152,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z5792,Z2136,Z2136⟩,⟨Z3049,Z6628,Z3049,Z3049⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4401,Z7533,(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R (R Z2347 u77 77) u105 105),Z5922,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3260,Z6854,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4708,(R Z7768 u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5493,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2509 113),Z6138,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7004 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1024,Z4984,Z1024,Z1024⟩,⟨Z1899,Z5669,Z1899,Z1899⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6366,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,⟨Z3677,Z7149,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3771,(R (R Z7186 u74 74) u75 75),(R u65 Z62 65)⟩,⟨Z1113,Z5056,Z1113,Z1113⟩,⟨(R (R Z1976 u98 98) u118 118),Z5712,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2959,(R Z6432 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z302,Z4104,(R (R Z7353 u75 75) u98 98),Z302⟩,⟨(R Z1329 u25 25),Z5197,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u41 Z2204 41),Z5824,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3113,(R Z6738 u98 98),Z3113,Z3113⟩⟩,⟨⟨(R Z616 u75 75),Z4525,(R Z7588 u98 98),(R Z616 u75 75)⟩,⟨(R u96 Z1546 96),Z5369,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z6010 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4778,(R Z7809 u118 118),Z926⟩,⟨Z1797,Z5557,Z1797,Z1797⟩,⟨Z2648,(R Z6204 u74 74),Z2648,Z2648⟩,⟨Z3533,(R Z7045 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3830,(R Z7224 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨(R u55 Z1166 55),Z5077,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2021,Z5744,Z2021,Z2021⟩,⟨Z2994,(R Z6560 u98 98),Z2994,Z2994⟩⟩,⟨⟨Z336,Z4197,(R Z7375 u75 75),Z336⟩,⟨(R u89 Z1388 89),Z5252,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2260 48),Z5845,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),(R Z6763 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u13 Z676 13),Z4601,Z7610,(R u13 Z676 13)⟩,⟨(R u32 Z1579 32),Z5400,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),Z6051,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R Z6923 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z979,Z4859,Z979,Z979⟩,⟨Z1822,Z5580,Z1822,Z1822⟩,⟨Z2678,(R Z6238 u75 75),Z2678,Z2678⟩,⟨Z3616,(R Z7085 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z192,Z3866,(R Z7266 u74 74),Z192⟩,⟨(R u32 Z1215 32),Z5137,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z5776,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3030,Z6597,Z3030,Z3030⟩⟩,⟨⟨Z380,Z4293,(R Z7496 u118 118),Z380⟩,⟨(R u32 Z1432 32),Z5274,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u41 (R u13 Z2308 13) 41),Z5864,(R u41 (R u13 Z2308 13) 41),(R u41 (R u13 Z2308 13) 41)⟩,⟨(R Z3208 u118 118),(R Z6808 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 Z739 13),Z4669,(R (R Z7743 u98 98) u118 118),(R u13 Z739 13)⟩,⟨(R u32 Z1629 32),Z5436,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),(R Z6106 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,Z6968,Z3433,Z3433⟩⟩,⟨⟨Z1010,Z4921,Z1010,Z1010⟩,⟨(R Z1870 u98 98),Z5637,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2754,(R Z6282 u75 75),Z2754,Z2754⟩,⟨Z3651,(R (R Z7132 u98 98) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3977,(R (R Z7310 u75 75) u98 98),(R Z268 u2 2)⟩,⟨(R u89 Z1283 89),Z5163,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u41 Z2145 41),Z5798,(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨Z3054,Z6670,Z3054,Z3054⟩⟩,⟨⟨Z522,Z4417,Z7538,Z522⟩,⟨(R u85 Z1501 85),Z5309,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2352 48),Z5958,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6860,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4720,Z7774,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6150 u118 118),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3493,Z7010,Z3493,Z3493⟩⟩,⟨⟨Z1029,Z5002,Z1029,Z1029⟩,⟨Z1924,Z5683,Z1924,Z1924⟩,⟨(R u55 Z2841 55),(R Z6382 u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3701,Z7160,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3794,(R Z7206 u74 74),(R u65 Z115 65)⟩,⟨(R Z1120 u21 21),Z5060,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u55 Z1989 55),Z5723,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6444,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z309,Z4124,(R (R Z7359 u75 75) u98 98),Z309⟩,⟨(R u89 Z1338 89),Z5203,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2223,Z5828,Z2223,Z2223⟩,⟨Z3120,(R Z6743 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u13 Z622 13),Z4545,(R Z7594 u98 98),(R u13 Z622 13)⟩,⟨(R u96 Z1556 96),Z5376,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),Z6022,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,(R Z6904 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z932 u81 81),Z4792,Z7816,(R Z932 u81 81)⟩,⟨Z1808,Z5561,Z1808,Z1808⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6212 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3542,(R Z7051 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z177,Z3852,(R (R Z7249 u74 74) u98 98),Z177⟩,⟨(R u85 Z1175 85),Z5087,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2027 u119 119),Z5749,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2998,(R Z6568 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z347 u69 69),Z4213,(R Z7386 u75 75),(R Z347 u69 69)⟩,⟨(R u89 Z1401 89),Z5258,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2274 112),Z5849,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,(R Z6773 u75 75),Z3163,Z3163⟩⟩,⟨⟨(R u13 Z680 13),Z4621,(R Z7624 u118 118),(R u13 Z680 13)⟩,⟨(R u96 Z1599 96),Z5405,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),Z6070,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,(R Z6929 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R Z984 u81 81),Z4874,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1834,Z5585,Z1834,Z1834⟩,⟨(R u49 Z2686 49),(R Z6244 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,(R Z7090 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3871,(R Z7271 u74 74),(R u1 Z201 1)⟩,⟨(R u32 Z1221 32),Z5142,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z5780,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,Z6606,Z3035,Z3035⟩⟩,⟨⟨Z403,Z4341,(R Z7522 u98 98),Z403⟩,⟨(R u96 Z1446 96),Z5286,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u13 Z2315 13),Z5868,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u55 Z3225 55),(R Z6840 u98 98),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z749,Z4681,(R (R Z7754 u98 98) u118 118),Z749⟩,⟨(R u96 Z1645 96),Z5476,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),Z6115,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R Z6993 u98 98),Z3439,Z3439⟩⟩,⟨⟨Z1015,Z4932,Z1015,Z1015⟩,⟨Z1880,Z5645,Z1880,Z1880⟩,⟨(R Z2759 u50 50),(R Z6290 u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3661,Z7137,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z287,Z4017,(R (R Z7315 u75 75) u118 118),Z287⟩,⟨(R u89 Z1292 89),Z5173,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2183 u98 98) u105 105),Z5805,(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3080,(R Z6686 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4449,Z7544,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5334,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2362 48),(R Z5968 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6872,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4734,Z7785,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5529,Z1723,Z1723⟩,⟨(R (R Z2574 u98 98) u118 118),Z6162,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3500,Z7015,Z3500,Z3500⟩⟩,⟨⟨Z1036,Z5022,Z1036,Z1036⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨(R (R Z2887 u118 118) u119 119),Z6396,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3708,(R Z7166 u118 118),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R (R Z7175 u74 74) u75 75),(R u65 Z19 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5042,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨(R u113 Z2924 113),Z6414,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z294 u69 69),Z4045,(R Z7323 u75 75),(R Z294 u69 69)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5185,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5813,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3101,Z6712,Z3101,Z3101⟩⟩,⟨⟨Z588,Z4485,Z7556,Z588⟩,⟨(R u32 Z1523 32),Z5357,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R Z5992 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4757,Z7794,(R (R Z908 u2 2) u50 50)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z6178 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3508,(R Z7029 u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R Z7213 u74 74),(R u65 Z130 65)⟩,⟨(R u85 Z1127 85),Z5066,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1995,Z5732,Z1995,Z1995⟩,⟨Z2986,(R Z6538 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R Z322 u3 3),Z4169,(R (R Z7365 u75 75) u118 118),(R Z322 u3 3)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨(R Z2240 u75 75),Z5834,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3135,(R Z6750 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R u13 Z633 13),Z4569,(R Z7600 u118 118),(R u13 Z633 13)⟩,⟨(R u96 Z1561 96),Z5386,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),(R Z6034 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3341,(R (R Z6912 u74 74) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4831,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1814,Z5568,Z1814,Z1814⟩,⟨Z2670,(R Z6222 u74 74),Z2670,Z2670⟩,⟨Z3575,(R Z7060 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z185,Z3859,(R (R Z7256 u74 74) u98 98),Z185⟩,⟨(R Z1199 u119 119),Z5105,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2041 48),Z5764,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4236,(R Z7395 u75 75),Z353⟩,⟨(R u32 Z1419 32),Z5263,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),Z5855,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,Z6797,Z3181,Z3181⟩⟩,⟨⟨(R Z721 u77 77),Z4645,(R Z7733 u98 98),(R Z721 u77 77)⟩,⟨(R u96 Z1604 96),Z5410,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),Z6090,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3417,(R Z6954 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z992,Z4900,Z992,Z992⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨Z2736,(R Z6260 u75 75),Z2736,Z2736⟩,⟨Z3639,Z7099,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z249,Z3879,(R (R Z7284 u74 74) u118 118),Z249⟩,⟨(R u96 Z1238 96),Z5147,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z5787,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3046,Z6622,Z3046,Z3046⟩⟩,⟨⟨Z475,Z4385,(R Z7529 u98 98),Z475⟩,⟨(R u96 Z1457 96),Z5298,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2344 u77 77) u105 105),Z5875,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3250,(R Z6847 u98 98),Z3250,Z3250⟩⟩,⟨⟨(R Z775 u75 75),Z4701,(R (R Z7762 u98 98) u118 118),(R Z775 u75 75)⟩,⟨(R u96 Z1650 96),Z5487,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6132 u98 98),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3452,(R Z7000 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z1021,Z4969,Z1021,Z1021⟩,⟨(R Z1894 u33 33),Z5661,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u55 Z2801 55),Z6352,(R u55 Z2801 55),(R u55 Z2801 55)⟩,⟨Z3670,Z7144,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R (R Z7182 u74 74) u75 75),(R u65 Z27 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5049,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5704,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6426,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z7329 u75 75),(R Z298 u69 69)⟩,⟨Z1307,Z5192,Z1307,Z1307⟩,⟨(R u41 Z2201 41),Z5819,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3107,(R Z6731 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4501,Z7564,(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1533 32),Z5362,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),Z6000,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨Z923,Z4767,Z7805,Z923⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5554,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R (R Z6194 u74 74) u98 98),Z2645,Z2645⟩,⟨Z3514,(R Z7040 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z159,Z3825,(R Z7219 u74 74),Z159⟩,⟨(R Z1147 u118 118),Z5070,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,Z5741,Z2014,Z2014⟩,⟨Z2991,(R (R Z6550 u98 98) u118 118),Z2991,Z2991⟩⟩,⟨⟨Z332,Z4185,(R Z7371 u75 75),Z332⟩,⟨(R Z1381 u25 25),Z5242,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2254 48),Z5841,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R Z6758 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4581,Z7606,(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1576 32),Z5393,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),Z6048,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,(R Z6918 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z968,Z4848,Z968,Z968⟩,⟨Z1819,Z5573,Z1819,Z1819⟩,⟨Z2674,(R Z6227 u74 74),Z2674,Z2674⟩,⟨Z3613,(R Z7066 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,Z3863,(R Z7262 u74 74),Z189⟩,⟨(R u32 Z1209 32),Z5127,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z5771,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6592,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4249,Z7492,Z377⟩,⟨(R u32 Z1426 32),Z5267,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u41 Z2301 41),Z5860,(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3191,Z6803,Z3191,Z3191⟩⟩,⟨⟨(R u13 Z736 13),Z4657,(R Z7739 u98 98),(R u13 Z736 13)⟩,⟨(R u96 Z1608 96),Z5414,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),Z6098,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3427,Z6962,Z3427,Z3427⟩⟩,⟨⟨Z1001,Z4910,Z1001,Z1001⟩,⟨(R Z1867 u98 98),Z5624,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2748,(R Z6272 u75 75),Z2748,Z2748⟩,⟨Z3645,(R Z7128 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z262,Z3886,(R Z7291 u74 74),Z262⟩,⟨(R u96 Z1245 96),Z5156,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u41 Z2138 41),Z5793,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3050,(R Z6656 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4405,(R Z7534 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5304,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2348,Z5930,Z2348,Z2348⟩,⟨(R Z3261 u119 119),Z6855,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4709,Z7770,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5499,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2512 113),Z6140,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,Z7006,Z3465,Z3465⟩⟩,⟨⟨Z1025,Z4989,Z1025,Z1025⟩,⟨(R (R Z1920 u69 69) u117 117),Z5671,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6372,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,⟨Z3694,Z7150,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3773,(R (R Z7187 u74 74) u75 75),(R u65 Z64 65)⟩,⟨Z1114,Z5057,Z1114,Z1114⟩,⟨Z1977,Z5713,Z1977,Z1977⟩,⟨Z2962,Z6438,Z2962,Z2962⟩⟩,⟨⟨Z303,Z4113,(R (R Z7354 u75 75) u98 98),Z303⟩,⟨Z1333,Z5198,Z1333,Z1333⟩,⟨(R u41 Z2205 41),Z5825,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3114,Z6739,Z3114,Z3114⟩⟩,⟨⟨(R Z617 u74 74),Z4533,(R Z7589 u98 98),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z5370,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2401,(R Z6012 u118 118),Z2401,Z2401⟩,⟨Z3326,Z6900,Z3326,Z3326⟩⟩,⟨⟨Z927,Z4779,(R Z7810 u118 118),Z927⟩,⟨Z1798,Z5558,Z1798,Z1798⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6209 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3536,(R Z7047 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3842,(R Z7225 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R u55 Z1167 55),Z5078,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2024 u119 119),Z5745,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2995,(R Z6562 u98 98),Z2995,Z2995⟩⟩,⟨⟨Z344,Z4205,(R Z7376 u75 75),Z344⟩,⟨(R u89 Z1390 89),Z5253,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2261 48),Z5846,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u117 117),(R Z6765 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u13 Z677 13),Z4605,Z7611,(R u13 Z677 13)⟩,⟨(R u32 Z1580 32),Z5402,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R Z6062 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,(R Z6924 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z980,Z4861,Z980,Z980⟩,⟨Z1824,Z5581,Z1824,Z1824⟩,⟨Z2679,(R Z6239 u75 75),Z2679,Z2679⟩,⟨Z3617,Z7086,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z193,Z3868,(R (R Z7267 u74 74) u118 118),Z193⟩,⟨(R u32 Z1216 32),Z5138,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z5777,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,Z6598,Z3031,Z3031⟩⟩,⟨⟨Z385,Z4301,Z7498,Z385⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u41 Z2312 41),Z5865,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨(R Z3210 u118 118),Z6810,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u13 Z740 13),Z4673,(R Z7745 u98 98),(R u13 Z740 13)⟩,⟨(R u32 Z1642 32),Z5453,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),(R Z6108 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,Z6969,Z3434,Z3434⟩⟩,⟨⟨Z1011,Z4926,Z1011,Z1011⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,⟨(R Z2755 u50 50),(R Z6284 u75 75),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3656,(R Z7134 u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3981,(R Z7311 u75 75),(R Z270 u2 2)⟩,⟨(R u89 Z1286 89),Z5164,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u41 Z2146 41),Z5800,(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3075,Z6672,Z3075,Z3075⟩⟩,⟨⟨Z531,Z4429,Z7540,Z531⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5330,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2359 48),Z5960,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6861,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4721,Z7775,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5508,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2550 113),(R Z6152 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7011 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z1030,Z5007,Z1030,Z1030⟩,⟨Z1925,Z5684,Z1925,Z1925⟩,⟨(R u55 Z2843 55),(R Z6384 u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3703,Z7161,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3799,(R Z7207 u74 74),(R u65 Z117 65)⟩,⟨Z1121,Z5061,Z1121,Z1121⟩,⟨Z1990,Z5726,Z1990,Z1990⟩,⟨Z2978,Z6446,Z2978,Z2978⟩⟩,⟨⟨Z310,Z4148,(R (R Z7360 u75 75) u98 98),Z310⟩,⟨(R u89 Z1340 89),Z5211,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2236 u105 105),Z5830,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3121,Z6745,Z3121,Z3121⟩⟩,⟨⟨(R u13 Z626 13),Z4549,(R Z7595 u98 98),(R u13 Z626 13)⟩,⟨(R u96 Z1557 96),Z5377,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),Z6024,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,(R (R Z6907 u74 74) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R Z933 u81 81),Z4793,Z7817,(R Z933 u81 81)⟩,⟨Z1809,Z5562,Z1809,Z1809⟩,⟨Z2663,(R (R Z6214 u74 74) u118 118),Z2663,Z2663⟩,⟨Z3564,(R Z7052 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R (R Z7251 u74 74) u98 98),Z179⟩,⟨(R u85 Z1177 85),Z5091,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2028 u119 119),Z5752,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2999,Z6570,Z2999,Z2999⟩⟩,⟨⟨(R Z348 u69 69),Z4221,(R Z7387 u75 75),(R Z348 u69 69)⟩,⟨(R Z1411 u75 75),Z5259,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2275 112),Z5851,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3166,(R (R Z6774 u75 75) u118 118),Z3166,Z3166⟩⟩,⟨⟨Z697,Z4625,(R Z7625 u118 118),Z697⟩,⟨(R u96 Z1600 96),Z5406,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),Z6072,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,Z6946,Z3395,Z3395⟩⟩,⟨⟨(R Z985 u81 81),Z4875,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1839,Z5586,Z1839,Z1839⟩,⟨(R u49 Z2687 49),(R (R Z6254 u75 75) u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3632,Z7092,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3874,(R (R Z7278 u74 74) u118 118),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u96 Z1229 96),Z5143,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z5782,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3041,Z6608,Z3041,Z3041⟩⟩,⟨⟨Z404,Z4345,(R Z7523 u98 98),Z404⟩,⟨(R u96 Z1450 96),Z5291,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨(R u55 Z3226 55),(R Z6842 u98 98),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4689,(R Z7756 u98 98),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1646 96),Z5478,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),Z6118,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,(R Z6995 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z1016,Z4940,Z1016,Z1016⟩,⟨Z1881,Z5646,Z1881,Z1881⟩,⟨(R u55 Z2789 55),(R Z6292 u75 75),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3663,Z7139,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z288,Z4021,(R Z7317 u75 75),Z288⟩,⟨(R u89 Z1293 89),Z5174,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),Z5807,(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3082,(R Z6688 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4452,Z7545,(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,Z5336,Z1519,Z1519⟩,⟨(R u48 Z2363 48),Z5973,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6873,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z4741,Z7786,Z883⟩,⟨(R (R Z1734 u2 2) u33 33),Z5537,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2603 113),Z6164,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,(R Z7022 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z1037,Z5024,Z1037,Z1037⟩,⟨Z1934,Z5693,Z1934,Z1934⟩,⟨(R (R Z2888 u118 118) u119 119),Z6398,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3756,Z7170,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R (R (R Z7178 u74 74) u75 75) u98 98),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5043,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1954,Z5699,Z1954,Z1954⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6416,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z295 u69 69),Z4049,(R Z7324 u75 75),(R Z295 u69 69)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5186,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨Z3103,(R Z6714 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z590,Z4489,(R Z7558 u118 118),Z590⟩,⟨(R u32 Z1530 32),Z5358,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2378 112),Z5994,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z920,Z4758,Z7795,Z920⟩,⟨Z1770,Z5548,Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R Z6180 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3509,(R Z7030 u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3821,(R Z7214 u74 74),(R Z139 u75 75)⟩,⟨(R u85 Z1129 85),Z5067,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 Z1996 55),Z5733,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2988,(R Z6540 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R Z323 u3 3),Z4172,(R Z7367 u75 75),(R Z323 u3 3)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨(R (R Z2241 u75 75) u105 105),Z5836,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3138,(R (R Z6754 u74 74) u98 98),Z3138,Z3138⟩⟩,⟨⟨(R u13 Z634 13),Z4572,Z7602,(R u13 Z634 13)⟩,⟨(R u32 Z1573 32),Z5388,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),(R Z6038 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3351,(R Z6914 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4839,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1815,Z5570,Z1815,Z1815⟩,⟨Z2671,(R Z6223 u74 74),Z2671,Z2671⟩,⟨Z3577,(R Z7062 u75 75),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z186,Z3860,(R Z7257 u74 74),Z186⟩,⟨Z1201,Z5117,Z1201,Z1201⟩,⟨(R u48 Z2044 48),Z5765,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6582 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z4237,(R Z7396 u75 75),Z354⟩,⟨(R u32 Z1420 32),Z5264,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),Z5856,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,Z6798,Z3182,Z3182⟩⟩,⟨⟨(R Z723 u74 74),Z4649,(R Z7735 u98 98),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),Z5411,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),Z6092,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3418,Z6957,Z3418,Z3418⟩⟩,⟨⟨Z993,Z4902,Z993,Z993⟩,⟨Z1864,Z5610,Z1864,Z1864⟩,⟨Z2742,(R Z6262 u75 75),Z2742,Z2742⟩,⟨Z3641,(R Z7102 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z251,Z3880,(R (R Z7285 u74 74) u118 118),Z251⟩,⟨(R u96 Z1241 96),Z5148,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z5788,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3047,Z6624,Z3047,Z3047⟩⟩,⟨⟨Z478,Z4389,(R Z7530 u98 98),Z478⟩,⟨(R u96 Z1458 96),Z5299,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2345 u77 77),(R Z5887 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3258 u119 119),Z6848,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z777,Z4704,(R Z7766 u98 98),Z777⟩,⟨(R u96 Z1651 96),Z5489,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2506 113),Z6134,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7001,Z3454,Z3454⟩⟩,⟨⟨Z1022,Z4972,Z1022,Z1022⟩,⟨(R Z1896 u33 33),Z5666,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u55 Z2802 55),(R Z6362 u98 98),(R u55 Z2802 55),(R u55 Z2802 55)⟩,⟨Z3672,Z7146,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,(R (R (R Z7183 u74 74) u75 75) u118 118),(R u65 Z32 65)⟩,⟨Z1095,Z5053,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z5706,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2946,Z6428,Z2946,Z2946⟩⟩,⟨⟨Z299,Z4097,(R Z7330 u75 75),Z299⟩,⟨Z1327,Z5194,Z1327,Z1327⟩,⟨(R u41 Z2202 41),Z5820,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3108,(R Z6732 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4505,Z7565,(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1534 32),Z5363,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),Z6006,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z924,Z4773,Z7806,Z924⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5555,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R (R Z6196 u74 74) u98 98),Z2646,Z2646⟩,⟨Z3528,(R (R Z7043 u74 74) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3827,(R Z7221 u74 74),Z160⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨Z2016,Z5742,Z2016,Z2016⟩,⟨Z2992,(R (R Z6552 u98 98) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z333,Z4189,(R (R Z7372 u75 75) u118 118),Z333⟩,⟨(R Z1382 u25 25),Z5247,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2255 48),Z5842,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u117 117),(R Z6761 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4593,(R Z7607 u118 118),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1577 32),Z5394,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),Z6049,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,(R Z6919 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z969,Z4849,Z969,Z969⟩,⟨Z1820,Z5574,Z1820,Z1820⟩,⟨Z2675,(R Z6228 u74 74),Z2675,Z2675⟩,⟨Z3614,(R Z7067 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z190,Z3864,(R Z7263 u74 74),Z190⟩,⟨(R u32 Z1210 32),Z5128,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2053,Z5774,Z2053,Z2053⟩,⟨Z3026,Z6594,Z3026,Z3026⟩⟩,⟨⟨Z378,Z4285,Z7493,Z378⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2303,Z5861,Z2303,Z2303⟩,⟨(R Z3206 u118 118),Z6804,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u13 Z737 13),Z4661,(R Z7740 u98 98),(R u13 Z737 13)⟩,⟨(R u32 Z1627 32),Z5416,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2477 112),Z6100,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3428,Z6963,Z3428,Z3428⟩⟩,⟨⟨Z1002,Z4911,Z1002,Z1002⟩,⟨(R Z1868 u98 98),Z5634,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2749,(R (R Z6274 u75 75) u118 118),Z2749,Z2749⟩,⟨Z3647,(R Z7129 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z263,Z3902,(R Z7292 u74 74),Z263⟩,⟨(R u96 Z1247 96),Z5158,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u41 Z2141 41),Z5794,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3051,Z6664,Z3051,Z3051⟩⟩,⟨⟨Z518,Z4409,Z7536,Z518⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5305,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2349 48),Z5942,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),Z6857,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4713,(R Z7771 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5501,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7007,Z3488,Z3488⟩⟩,⟨⟨Z1027,Z4992,Z1027,Z1027⟩,⟨(R (R Z1922 u69 69) u117 117),Z5679,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6378,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,⟨Z3697,Z7151,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3774,(R Z7202 u74 74),(R u65 Z67 65)⟩,⟨(R Z1116 u21 21),Z5058,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u55 Z1980 55),Z5714,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2965,Z6440,Z2965,Z2965⟩⟩,⟨⟨Z304,Z4117,(R (R Z7356 u75 75) u98 98),Z304⟩,⟨(R u89 Z1335 89),Z5201,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2208,Z5826,Z2208,Z2208⟩,⟨Z3115,Z6740,Z3115,Z3115⟩⟩,⟨⟨(R u13 Z620 13),Z4536,(R Z7591 u98 98),(R u13 Z620 13)⟩,⟨(R u96 Z1548 96),Z5374,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),Z6018,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,(R (R Z6901 u74 74) u75 75),Z3327,Z3327⟩⟩,⟨⟨(R Z930 u81 81),Z4785,(R Z7811 u118 118),(R Z930 u81 81)⟩,⟨Z1799,Z5559,Z1799,Z1799⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6210 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3539,(R (R Z7048 u74 74) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z173,Z3847,(R Z7226 u74 74),Z173⟩,⟨(R u55 Z1168 55),Z5081,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2025,Z5746,Z2025,Z2025⟩,⟨Z2996,(R Z6564 u98 98),Z2996,Z2996⟩⟩,⟨⟨Z345,Z4209,(R (R Z7383 u75 75) u118 118),Z345⟩,⟨(R u89 Z1397 89),Z5255,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2269 112),Z5847,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u117 117),(R (R Z6769 u75 75) u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u13 Z678 13),Z4609,(R Z7618 u118 118),(R u13 Z678 13)⟩,⟨(R u32 Z1581 32),Z5403,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),(R Z6064 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3390,(R Z6926 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z982,Z4862,Z982,Z982⟩,⟨Z1828,Z5582,Z1828,Z1828⟩,⟨Z2680,(R Z6240 u75 75),Z2680,Z2680⟩,⟨Z3618,Z7087,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3869,(R Z7269 u74 74),(R u1 Z195 1)⟩,⟨(R u32 Z1218 32),Z5139,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z5778,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,Z6599,Z3032,Z3032⟩⟩,⟨⟨Z391,Z4309,Z7499,Z391⟩,⟨(R u96 Z1444 96),Z5283,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u41 (R u13 Z2313 13) 41),Z5866,(R u41 (R u13 Z2313 13) 41),(R u41 (R u13 Z2313 13) 41)⟩,⟨Z3211,Z6815,Z3211,Z3211⟩⟩,⟨⟨Z741,Z4676,(R Z7746 u98 98),Z741⟩,⟨(R u96 Z1643 96),Z5459,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),Z6113,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,Z6970,Z3436,Z3436⟩⟩,⟨⟨Z1012,Z4927,Z1012,Z1012⟩,⟨Z1874,Z5643,Z1874,Z1874⟩,⟨(R Z2756 u50 50),(R Z6286 u75 75),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3658,(R Z7135 u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3989,(R Z7312 u75 75),(R Z272 u2 2)⟩,⟨(R u89 Z1287 89),Z5171,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2156,Z5801,Z2156,Z2156⟩,⟨Z3077,(R Z6680 u118 118),Z3077,Z3077⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4441,(R Z7541 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5332,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2360 48),(R Z5962 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6862,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4725,(R Z7782 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5513,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6158,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7013,Z3496,Z3496⟩⟩,⟨⟨Z1031,Z5014,Z1031,Z1031⟩,⟨Z1927,Z5686,Z1927,Z1927⟩,⟨(R u55 Z2844 55),Z6392,(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3704,(R Z7164 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7209 u74 74),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),Z5062,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1991 55),Z5727,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2983,Z6448,Z2983,Z2983⟩⟩,⟨⟨Z314,Z4153,(R (R Z7361 u75 75) u98 98),Z314⟩,⟨(R u89 Z1342 89),Z5217,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2237 u75 75) u105 105),Z5831,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3125,Z6746,Z3125,Z3125⟩⟩,⟨⟨(R u13 Z627 13),Z4553,(R Z7596 u98 98),(R u13 Z627 13)⟩,⟨(R u96 Z1558 96),Z5378,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),Z6026,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z6908 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z934 u81 81),Z4816,(R Z7834 u118 118),(R Z934 u81 81)⟩,⟨Z1810,Z5563,Z1810,Z1810⟩,⟨Z2664,(R (R Z6215 u74 74) u118 118),Z2664,Z2664⟩,⟨Z3566,(R Z7054 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z180,Z3855,(R (R (R Z7252 u74 74) u98 98) u118 118),Z180⟩,⟨(R u85 Z1185 85),Z5097,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2029 u119 119),Z5757,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3005,Z6571,Z3005,Z3005⟩⟩,⟨⟨(R Z349 u69 69),Z4225,(R (R Z7389 u75 75) u118 118),(R Z349 u69 69)⟩,⟨Z1413,Z5260,Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z5852,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3167,(R Z6776 u75 75),Z3167,Z3167⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4629,(R Z7626 u118 118),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1601 96),Z5407,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2466 48),Z6078,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,(R Z6949 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R Z986 u81 81),Z4882,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1843,Z5591,Z1843,Z1843⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z6257 u75 75),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3633,Z7093,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3875,(R Z7280 u74 74),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z5144,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z5783,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3042,(R Z6610 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z405,Z4349,(R Z7525 u98 98),Z405⟩,⟨(R u96 Z1451 96),Z5292,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2335,Z5870,Z2335,Z2335⟩,⟨(R u55 Z3228 55),(R (R Z6843 u98 98) u118 118),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4693,(R Z7757 u98 98),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1647 96),Z5479,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),Z6119,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,(R (R Z6996 u98 98) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z1017,Z4942,Z1017,Z1017⟩,⟨Z1886,Z5648,Z1886,Z1886⟩,⟨(R u55 Z2795 55),Z6349,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3665,(R Z7140 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z289,Z4029,(R Z7318 u75 75),Z289⟩,⟨(R u89 Z1296 89),Z5176,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2185 u74 74) u105 105),Z5809,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3087,Z6704,Z3087,Z3087⟩⟩,⟨⟨Z565,Z4457,(R Z7552 u118 118),Z565⟩,⟨(R u32 Z1520 32),Z5337,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),Z5974,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6875 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z4744,(R Z7788 u118 118),Z894⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5540,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2604 113),Z6166,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3503,Z7024,Z3503,Z3503⟩⟩,⟨⟨Z1040,Z5028,Z1040,Z1040⟩,⟨Z1936,Z5694,Z1936,Z1936⟩,⟨(R (R Z2890 u118 118) u119 119),Z6400,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3758,Z7171,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40642 ok40642)
