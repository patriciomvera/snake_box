import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s42085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1071946881334280214) (lf 90117)) (node (lf 483339) (lf 1117012565295038554) (lf 483339) (lf 483339)) (node (lf 14631420042) (lf 9371756731943835041836) (lf 14631420042) (lf 14631420042)) (node (lf 136355549880520) (lf 6051162634893771505672) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 918828892453707914) (lf 3424633) (lf 1107970178647638042) (lf 918828892453707914)) (node (lf 16443154597) (lf 837756396002066456) (lf 16443154597) (lf 16443154597)) (node (lf 8855378520966094717072) (lf 8043744286519220420662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 1044909887320375304) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774806) (lf 837759151358033948) (lf 1108016361223667748) (lf 10330573028833030774806)) (node (lf 8389107765) (lf 7895963154052764991516) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 882794047046451212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598973) (lf 7748371178268217606156) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191075032088930599054) (lf 1116988376039227438) (lf 135255903092786) (lf 8191075032088930599054)) (node (lf 42336097181701) (lf 7379535385880762466334) (lf 42336097181701) (lf 42336097181701)) (node (lf 9298154428528259072156) (lf 1107975676205760545) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375385) (lf 738668407570071566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 1044917583901769750) (lf 22541666230281)) (node (lf 3154436111) (lf 927820693310210064) (lf 3154436111) (lf 3154436111)) (node (lf 1679501) (lf 8043699245025388494892) (lf 1679501) (lf 1679501)) (node (lf 132507191861423) (lf 7231763262812585050120) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96217938911371) (lf 3408255) (lf 9076689881661633511450) (lf 96217938911371)) (node (lf 135802505322647) (lf 963865983540641816) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327403610195) (lf 9371909862027747311674) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310192311) (lf 9076743914961557405704) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421711769739) (lf 837759151492251678) (lf 130855037599782) (lf 87421711769739)) (node (lf 4228341807) (lf 8043618171436002656284) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 130851413434382) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106334) (lf 1044912086343630860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29139809902597) (lf 954863187500105782) (lf 9076843027138708570180) (lf 29139809902597)) (node (lf 179226167328839) (lf 8043735266125826129950) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038159) (lf 16777527329) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 137448483241998) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1812062219) (lf 3375457) (lf 1126008768560676886) (lf 1812062219)) (node (lf 7583703085) (lf 7895918111459421437968) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 9298239972726016966702) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074449) (lf 9002686722688942260232) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97316511015049) (lf 927831143100301328) (lf 1044925280483065892) (lf 97316511015049)) (node (lf 8120639513) (lf 1144016568389681176) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 9298239993616737894484) (lf 16443449557) (lf 16443449557)) (node (lf 136905775325369) (lf 639588116256112652) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10478164982626875817996) (lf 900812295390167080) (lf 1099005860212703270) (lf 10478164982626875817996)) (node (lf 12819226783) (lf 8043735265026314502172) (lf 12819226783) (lf 12819226783)) (node (lf 14832853147) (lf 1107967980363235350) (lf 14832853147) (lf 14832853147)) (node (lf 3219847) (lf 8560235083095773691916) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 1144016570873266234) (lf 1108016363505369158) (lf 1384489)) (node (lf 57729259970569) (lf 7379517376979811090472) (lf 57729259970569) (lf 57729259970569)) (node (lf 663585) (lf 137452107366433) (lf 663585) (lf 663585)) (node (lf 3506473) (lf 7748524301755060109326) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42333143932933) (lf 3482023) (lf 738675004639838234) (lf 42333143932933)) (node (lf 168228903354419) (lf 8855337954478412857360) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 9371927873127721943092) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 1071946880394756104) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 109962102112280) (lf 1126007669988556836) (lf 1237015)) (node (lf 11584834534455804051482) (lf 6346391615862070296604) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441748167) (lf 882794046778015752) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578857179) (lf 1125982379610128396) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52231030431771) (lf 954857689941966892) (lf 945864778902454322) (lf 52231030431771)) (node (lf 1564857) (lf 6715398556030482104350) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1098966830100152346) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7305586271203111387150) (lf 3293449) (lf 3293449))) (node (node (lf 128105521160357) (lf 1080977171206242382) (lf 137455329984628) (lf 128105521160357)) (node (lf 128106595131529) (lf 8855364989270316662824) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445732885817342951584) (lf 141303217799250) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 1108016359747272718) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 872488965) (lf 3490121) (lf 82466727837718) (lf 872488965)) (node (lf 4094009381) (lf 1144046257687216240) (lf 4094009381) (lf 4094009381)) (node (lf 1495245659191222340) (lf 8043600165833586163756) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1117024664621220008) (lf 7305541231908302716936) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43432789811215) (lf 3539321) (lf 1107970178647736346) (lf 43432789811215)) (node (lf 31339772796951) (lf 1080950779503951896) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823237144659) (lf 9371909859828724056118) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 137448080687112) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044376608779) (lf 954852741669879836) (lf 1126035157779660836) (lf 17044376608779)) (node (lf 12685107381) (lf 8043555121041219354652) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061472918) (lf 1044923633632083980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720445434923499582) (lf 76969169698828) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 1318945) (lf 837768497676632116) (lf 137455463219250) (lf 1318945)) (node (lf 1459208065542299652) (lf 7896044219945569435678) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604059) (lf 107762944606246) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 8560027918612425900046) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205143287027277828) (lf 3375445) (lf 137449020211222) (lf 9740205143287027277828)) (node (lf 104465417232526) (lf 5829873768000938803216) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 9371900847131911159852) (lf 1695823) (lf 1695823)) (node (lf 131957436039342) (lf 1071934785766670344) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 927828394321764490) (lf 3539327) (lf 9076743924857162055706) (lf 927828394321764490)) (node (lf 135252279746710) (lf 918833285130780696) (lf 135252279746710) (lf 135252279746710)) (node (lf 64327403610181) (lf 9371927876426256826426) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050661371592886) (lf 9076842994153359736840) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603019) (lf 954852741804097566) (lf 945864778902454310) (lf 120407060603019)) (node (lf 4228309023) (lf 9371783744745506291740) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 725164212468531222) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 137448349122572) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1315079681179164676) (lf 1116992774085738550) (lf 137454926987332) (lf 1315079681179164676)) (node (lf 14362935495) (lf 9150566932148176764958) (lf 14362935495) (lf 14362935495)) (node (lf 14966972575) (lf 108862456250418) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 1044913185855258638) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10403029131) (lf 3490145) (lf 1126015365630541846) (lf 10403029131)) (node (lf 11879702701) (lf 7379454313390888255504) (lf 11879702701) (lf 11879702701)) (node (lf 14966972559) (lf 9371765743541136310324) (lf 14966972559) (lf 14966972559)) (node (lf 16174948529) (lf 693629111956094984) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697043081) (lf 1080953530431176720) (lf 137449959637028) (lf 114908697043081)) (node (lf 12416622761) (lf 981894675969933336) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 16778535041) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 8559928838321111941132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537361549) (lf 963862690173468712) (lf 135255903092774) (lf 10537361549)) (node (lf 516157) (lf 8855401011470265925660) (lf 516157) (lf 516157)) (node (lf 14967070875) (lf 84664945745946) (lf 14967070875) (lf 14967070875)) (node (lf 3293443) (lf 1126015364959453196) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241189) (lf 963880282359513160) (lf 1126035160061362246) (lf 57727112241189)) (node (lf 119310502125765) (lf 7600959370658021179432) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 945864784204152902) (lf 1827025) (lf 1827025)) (node (lf 3359023) (lf 9076689875064563744782) (lf 3359023) (lf 3359023)))) (node (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 8560027925209495666714) (lf 81000834017453136196747268)) (node (lf 31339638579237) (lf 711654505045000216) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 7896044233139708969014) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 74770146443272) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47832447049751) (lf 117658683621400) (lf 9002902910864219226148) (lf 47832447049751)) (node (lf 137451705696443) (lf 7526983236581629083676) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 130852689346568) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663316666) (lf 7231817308207136849932) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86441664369572614550798350) (lf 1135001675037114412) (lf 1107994367903711282) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 7895990176750040891422) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 90170758414372) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 1125982379744346126) (lf 3244303) (lf 3244303))) (node (node (lf 828759099802157192) (lf 963886879429279828) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7969930299079227113608) (lf 9298113868637915480104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 130857454280808) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 1126035156303265806) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630618117) (lf 3490125) (lf 1044917583901671446) (lf 4630618117)) (node (lf 11879686285) (lf 702640708586242064) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 8043618180232095678508) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 9002641686692668473352) (lf 16980222125) (lf 16980222125))) (node (node (lf 9961593097067841052682) (lf 3391869) (lf 8560172040397571784730) (lf 9961593097067841052682)) (node (lf 65425170161715) (lf 927833887449874456) (lf 65425170161715) (lf 65425170161715)) (node (lf 133605092925651) (lf 9371846811632964010042) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204444672243) (lf 9076680864566774104072) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50031738724379) (lf 1116982328255512604) (lf 127550328553510) (lf 50031738724379)) (node (lf 12685058221) (lf 8043591149838238384156) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 137449759145996) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889951) (lf 1044912086343532556) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270353) (lf 963869287243235380) (lf 9002902928456405270596) (lf 270353)) (node (lf 116561924391109) (lf 9297996769550045495326) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376054815) (lf 115459526115366) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 78068681326606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13422952585) (lf 3408215) (lf 1071964473520586774) (lf 13422952585)) (node (lf 130854635823246) (lf 7379400270195359711248) (lf 130854635823246) (lf 130854635823246)) (node (lf 1504253957957607438) (lf 6863008546213539004462) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1657395039200673872) (lf 6051207670890045292552) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1187857) (lf 756694357259911184) (lf 1108016360552579098) (lf 1187857)) (node (lf 3825655849) (lf 954863182198259736) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 8855392028460266979400) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 137454926495752) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 837756402579759242) (lf 1116982328389730334) (lf 1107994367903711270) (lf 837756402579759242)) (node (lf 8523341855) (lf 8043681221830785957916) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 82472029437974) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9076680866765797359628) (lf 1056881) (lf 1056881))) (node (node (lf 94569275629730) (lf 918836589504331834) (lf 1071972173323321414) (lf 94569275629730)) (node (lf 48933166964805) (lf 7379481348182792060968) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 135247849472033) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 137448483340302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1269899) (lf 3211625) (lf 1126027460258627606) (lf 1269899)) (node (lf 11879686313) (lf 7379481334988652527632) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 9371783757939645825076) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 8559982879317617229832) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850312) (lf 89620666875928) (lf 1044925280483164196) (lf 7674638256168252850312)) (node (lf 1531963) (lf 1080977167783411736) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 725162012505718792) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 1125977981563551756) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14832345229) (lf 1134999476013858856) (lf 137455463219238) (lf 14832345229)) (node (lf 499769) (lf 9371927859933582409756) (lf 499769) (lf 499769)) (node (lf 138003407855771) (lf 88521021210650) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 1108016359613054988) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 1135017068199903304) (lf 137454927102034) (lf 57727112224777)) (node (lf 114912455614601) (lf 8855337967672552390696) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 130855172317254) (lf 1810641) (lf 1810641)) (node (lf 3309875) (lf 9002956941965119864846) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112710479093899) (lf 3162487) (lf 1125990077131161626) (lf 112710479093899)) (node (lf 64325255864357) (lf 837755296490422296) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948559) (lf 7527172402059630149686) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 1044909887320277000) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782210711) (lf 138549404860440) (lf 1071972171041620004) (lf 118209782210711)) (node (lf 137451705688218) (lf 8855148809891132719132) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976631447) (lf 137449759113224) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711438235534524508) (lf 1071941383104970764) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 122606218076311) (lf 837765199141748782) (lf 1098993765584617522) (lf 122606218076311)) (node (lf 1515697) (lf 6863008537417445982238) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 891802896977936420) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7231817309306648477710) (lf 3440913) (lf 3440913))) (node (node (lf 1044936280432255112) (lf 1135023665269669972) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8560262142083443753096) (lf 9298122875837170237480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 1108013060339974248) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227973) (lf 1071941383776059414) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 22541129293829) (lf 3490127) (lf 137449020112918) (lf 22541129293829)) (node (lf 846773498580074636) (lf 810727101253746704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679557) (lf 8043681230626878980140) (lf 1679557) (lf 1679557)) (node (lf 138554572898476) (lf 5682236760618164142088) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113809185431691) (lf 3506557) (lf 1126007669317468186) (lf 113809185431691)) (node (lf 65424633159703) (lf 819749693805658136) (lf 65424633159703) (lf 65424633159703)) (node (lf 133055538430163) (lf 8043708259921224646714) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204444672183) (lf 1071965572092706824) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738707979) (lf 774708756708950046) (lf 16777625638) (lf 50031738707979)) (node (lf 16980091053) (lf 7379535384781250838556) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 88520215904270) (lf 8120901717) (lf 8120901717)) (node (lf 140204578693311) (lf 137448349024268) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1351843) (lf 837769597188259894) (lf 1071972173189103684) (lf 1351843)) (node (lf 1630279) (lf 7896107270340352737310) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 15972220961) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 1044913185855160334) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3539287) (lf 8560181045397803286550) (lf 1138699)) (node (lf 3288719377) (lf 6715326490739862650896) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 9371783754641110941742) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161131920359472) (lf 7305586267904576503816) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849055752) (lf 819744752043212816) (lf 90163309232164) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 1116992771199516696) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 9298113888429124780108) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554777) (lf 5534662810227242549260) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 981886983952621706) (lf 783718705078321192) (lf 1098993765584617510) (lf 981886983952621706)) (node (lf 17114325179) (lf 8043699236229295472668) (lf 17114325179) (lf 17114325179)) (node (lf 1558297154291458074) (lf 945844442500841494) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 2105585) (lf 1071965572361142284) (lf 2105585) (lf 2105585))) (node (node (lf 1324087980348211239) (lf 981886984287633466) (lf 1071984267951407174) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 7527082322370501181480) (lf 44535120453641) (lf 44535120453641)) (node (lf 761937) (lf 945863682545041476) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 1071964472983715854) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42332338626565) (lf 3375473) (lf 9076897045045469675542) (lf 42332338626565)) (node (lf 16174686377) (lf 7600959357463881646096) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 9371864822732938641460) (lf 5436465229) (lf 5436465229)) (node (lf 1126035163149394130) (lf 7231862342004387381256) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1736860) (lf 95668450738200) (lf 137449959735332) (lf 1736860)) (node (lf 4228341811) (lf 1080981565829988376) (lf 4228341811) (lf 4228341811)) (node (lf 65426780905495) (lf 74769341095944) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140411) (lf 7305586270103599759372) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34636696870935) (lf 837764099630121004) (lf 130855037599794) (lf 34636696870935)) (node (lf 401441) (lf 8043537107742221467678) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 945844442769276954) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1126035156169048076) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678565896) (lf 1117004868713644108) (lf 137454927282280) (lf 89464347826477860678565896)) (node (lf 128107132035269) (lf 7822338313941447966760) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105561) (lf 1107994368642302022) (lf 2105561) (lf 2105561)) (node (lf 3359031) (lf 9003056021156922195982) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552966797) (lf 3309943) (lf 945840589646381082) (lf 112711552966797)) (node (lf 12416622757) (lf 756691601501437976) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 9371846809433940754486) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 137448080588808) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 117659959279767) (lf 774708756574732316) (lf 9003056033251550101540) (lf 117659959279767)) (node (lf 4094124061) (lf 6862945485923151052828) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068487) (lf 738678858970333196) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020102025498824769596) (lf 738667307253137420) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 105014031999119) (lf 954858789453594670) (lf 1099005860212703282) (lf 105014031999119)) (node (lf 2105521) (lf 8043600158137004769310) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 1044925284308811812) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 9002704740385986658318) (lf 3211543) (lf 3211543))) (node (node (lf 483373) (lf 1117010366271782998) (lf 483373) (lf 483373)) (node (lf 14698537099) (lf 9372062974519473537064) (lf 14698537099) (lf 14698537099)) (node (lf 136905372803273) (lf 17249026286) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 738672805616582678) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 17314168836) (lf 3342663) (lf 9002749780780306956310) (lf 17314168836)) (node (lf 1342104577880981514) (lf 1144034163059310682) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679437) (lf 7379517379178834346028) (lf 1679437) (lf 1679437)) (node (lf 136355549880488) (lf 630578717172793352) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 918828892453732493) (lf 3449251) (lf 137449288548378) (lf 918828892453732493)) (node (lf 1098981675520925860) (lf 900806791724777496) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 130851010920456) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210760) (lf 900809546141335580) (lf 137454926725156) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 8043537106642709839900) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 891801246301208588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549853) (lf 1071946880663191564) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191210140627843104918) (lf 1135002774548742190) (lf 16779165746) (lf 8191210140627843104918)) (node (lf 46734143692805) (lf 7527109338470707314718) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826911) (lf 1107975679092113444) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7231862345302922264590) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 130851950444566) (lf 40133852274697)) (node (lf 11142112670088899641358) (lf 954842291477086224) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432133) (lf 9371864818334892130348) (lf 14027432133) (lf 14027432133)) (node (lf 140203773255855) (lf 7305550239107557474312) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124955787) (lf 3441023) (lf 1126008768829112346) (lf 113810124955787)) (node (lf 104465954168982) (lf 819754091852234776) (lf 104465954168982) (lf 104465954168982)) (node (lf 51132995625029) (lf 8855419042361449857082) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371822294) (lf 1126015364691017736) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102815008792731) (lf 900809546275553310) (lf 1098986069003108390) (lf 102815008792731)) (node (lf 4228341791) (lf 8855274910680699322396) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 130852689395726) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106302) (lf 130851279355916) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078338053) (lf 963870386754863158) (lf 1126027463345635396) (lf 29140078338053)) (node (lf 118211393167559) (lf 8043744273325080887326) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 16778534950) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 882783596854001678) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122891) (lf 3408225) (lf 8560235088593331830806) (lf 122891)) (node (lf 3288670225) (lf 8043492064049366286352) (lf 3288670225) (lf 3288670225)) (node (lf 16040714439) (lf 6863008549512073887796) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 9076473698983914684424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114908697059465) (lf 954852740864573456) (lf 130852889870372) (lf 114908697059465)) (node (lf 12416639157) (lf 927851479636181016) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 9298239994716249522262) (lf 14832804037) (lf 14832804037)) (node (lf 136905641238745) (lf 7231763265011608305676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020239958042) (lf 918826693899681832) (lf 1108013059601661990) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 8855392004271011168284) (lf 17114325167) (lf 17114325167)) (node (lf 14967070931) (lf 137449020071958) (lf 14967070931) (lf 14967070931)) (node (lf 3227907) (lf 1071972169431007244) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663461) (lf 918844286085726280) (lf 137454927003718) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 7896026211044618059816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 137452108128324) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 8560181040999756775438) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42334217805837) (lf 3506545) (lf 7231862351899992031258) (lf 42334217805837)) (node (lf 168229171789875) (lf 8855391997673941401616) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 7379535399074901999670) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9002749773083725561864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 112161125400600) (lf 7748524313849688014884) (lf 30238650343447)) (node (lf 138001394393243) (lf 6715326497336932417564) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415315) (lf 945844441561317384) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 6051225687487578062860) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86440483642843358226989070) (lf 963864889196724268) (lf 1044943972181000242) (lf 86440483642843358226989070)) (node (lf 1564849) (lf 6862972508620426952734) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 137449759260698) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 7748308128972945932302) (lf 3178765) (lf 3178765))) (node (node (lf 128104447385737) (lf 1117005968225271886) (lf 137455464202358) (lf 128104447385737)) (node (lf 128107132035209) (lf 9298086847040151207976) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990819) (lf 1108000967859552338) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 137454926544910) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 2483101701) (lf 3539273) (lf 882787994900414486) (lf 2483101701)) (node (lf 3020201997) (lf 1135043456478969976) (lf 3020201997) (lf 3020201997)) (node (lf 12249052440094493409292) (lf 9371765739143089799212) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517069) (lf 7748263089678137262088) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863553039) (lf 3187075) (lf 137449288646682) (lf 43433863553039)) (node (lf 65424767508519) (lf 1116979577059786776) (lf 65424767508519) (lf 65424767508519)) (node (lf 185823505580115) (lf 9371927874227233570870) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923154006) (lf 7305793433487435923464) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673631771) (lf 963859940924637212) (lf 107756703334438) (lf 32437673631771)) (node (lf 12685107373) (lf 9297933718055750565916) (lf 12685107373) (lf 12685107373)) (node (lf 9076798001593970114710) (lf 141303217225740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720445434923302974) (lf 882782497342275596) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 270367) (lf 900818892459933748) (lf 7748524331441874059332) (lf 270367)) (node (lf 1459212463588810756) (lf 8043618172535514284062) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376087583) (lf 107760797122598) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 1071946880797409294) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083120300036) (lf 3391829) (lf 7305793441184017317910) (lf 9740205152083120300036)) (node (lf 130854635831471) (lf 6198808649475800924176) (lf 130854635831471) (lf 130854635831471)) (node (lf 44535523106831) (lf 8043744281021662281772) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788145326) (lf 9002650693891923230728) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 927837190414786698) (lf 89619861536784) (lf 1126015365898977306) (lf 927837190414786698)) (node (lf 135252682399894) (lf 954862082686615576) (lf 135252682399894) (lf 135252682399894)) (node (lf 12544200349672429731908) (lf 7822347338732888768584) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050111280234678) (lf 1126027459319103496) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120409073885339) (lf 963859941058854942) (lf 1044943972181000230) (lf 120409073885339)) (node (lf 8523341879) (lf 7600959364060951412764) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 738678859641421846) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 7305793435686459179020) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681447600132) (lf 1135007172595253302) (lf 1126034060415500356) (lf 1315079681447600132)) (node (lf 14362984647) (lf 9298140884738121613342) (lf 14362984647) (lf 14362984647)) (node (lf 17114587295) (lf 115459526115378) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 130851413573646) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155211) (lf 3514795) (lf 1071984264730181654) (lf 1155211)) (node (lf 11879702697) (lf 7600815242275805528080) (lf 11879702697) (lf 11879702697)) (node (lf 16040714383) (lf 7379535397975390371892) (lf 16040714383) (lf 16040714383)) (node (lf 9445818464106941382832) (lf 7231817306008113594376) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114910844559497) (lf 1116982327450206224) (lf 882795691481907236) (lf 114910844559497)) (node (lf 16711622837) (lf 1080973869248479256) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 725156514947497992) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360920) (lf 1071934786035105804) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684861595) (lf 981877088682983464) (lf 16779165734) (lf 12684861595)) (node (lf 516153) (lf 8855419025868775440412) (lf 516153) (lf 516153)) (node (lf 138003676356763) (lf 88521021112346) (lf 138003676356763) (lf 138003676356763)) (node (lf 3318163) (lf 1071984264059093004) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 981894680869027912) (lf 1071984268756713554) (lf 26940786663433)) (node (lf 128106595147973) (lf 7822320299542938452008) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105567) (lf 945864782056669254) (lf 2105567) (lf 2105567)) (node (lf 3162419) (lf 1126008768023805966) (lf 3162419) (lf 3162419)))) (node (node (node (lf 86321394720907) (lf 3277173) (lf 1071946881602715674) (lf 86321394720907)) (node (lf 33538661834789) (lf 774704900767711256) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 8043618185729653817398) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 882780298319020040) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1252030385236410391) (lf 119857706909720) (lf 9076689887159191650340) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 7600770212876601507868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415255) (lf 1098966828892192776) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135045111048782010) (lf 7305604284502109274124) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 86441664369572614550765582) (lf 1144008874291871788) (lf 137452241600562) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 6715425577628246376478) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 90168610930724) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 6051225688587089690638) (lf 3293455) (lf 3293455))) (node (node (lf 1044936280432255140) (lf 981901277938794580) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8560226109437932765320) (lf 9371900844932887904296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 141303217979496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 693636808537489430) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 4630814725) (lf 3359055) (lf 130851950346262) (lf 4630814725)) (node (lf 12684992677) (lf 711647907975200784) (lf 12684992677) (lf 12684992677)) (node (lf 1712333) (lf 9371783753541599313964) (lf 1712333) (lf 1712333)) (node (lf 16913400012) (lf 9076428662987640897544) (lf 16913400012) (lf 16913400012))) (node (node (lf 9961593105863934074890) (lf 3416479) (lf 1071964473789022234) (lf 9961593105863934074890)) (node (lf 30239992635415) (lf 954855485616750616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970954121427) (lf 7896125300132025040954) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775538391) (lf 1126007668109508616) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 32437673615371) (lf 1134996726765027356) (lf 15972319270) (lf 32437673615371)) (node (lf 12685058205) (lf 6863008536317934354460) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 725162012908371982) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889919) (lf 130851279257612) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319071) (lf 1080962877555081268) (lf 9076689904751377694788) (lf 1319071)) (node (lf 13691846853) (lf 9371783745845017919518) (lf 13691846853) (lf 13691846853)) (node (lf 8523604047) (lf 115457378631718) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 882783596853903374) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109962438246537) (lf 3424599) (lf 9076680872263355498518) (lf 109962438246537)) (node (lf 1450033) (lf 8043483056850111528976) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720590862) (lf 7822239238048180518958) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200673840) (lf 675614713446580232) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 137454926643226) (lf 9346855575561)) (node (lf 3825655833) (lf 963870381587218456) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 9298113886230101524552) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445145505848) (lf 9076897037348888281096) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981871590655615114) (lf 1134996726899245086) (lf 137452241600550) (lf 981871590655615114)) (node (lf 12819325111) (lf 8855337961075482624028) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278171) (lf 88520752775190) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105599) (lf 1126007668377944076) (lf 2105599) (lf 2105599))) (node (node (lf 98967322140834) (lf 927843788759089210) (lf 9002956972751445442630) (lf 98967322140834)) (node (lf 57729259987013) (lf 7527055300772736909352) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056863) (lf 16778534962) (lf 1056863) (lf 1056863)) (node (lf 3227943) (lf 7305793436785970806798) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155085) (lf 3309929) (lf 1099009161029386262) (lf 1155085)) (node (lf 11879686289) (lf 7822203192758487072784) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 7896107282434980642868) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846348531) (lf 1125984578364981256) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252833928) (lf 89620801110040) (lf 130852889968676) (lf 7674638256168252833928)) (node (lf 4094124083) (lf 963886874261880856) (lf 4094124083) (lf 4094124083)) (node (lf 47834326425623) (lf 725164211529007112) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 5682272791614206427148) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414157133615939724) (lf 1144006675268616232) (lf 891820483057057842) (lf 8117414157133615939724)) (node (lf 499761) (lf 9298239962830412316700) (lf 499761) (lf 499761)) (node (lf 16846119067) (lf 84671052791834) (lf 16846119067) (lf 16846119067)) (node (lf 3449251) (lf 137454926528524) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128457) (lf 1144024267454660680) (lf 1126035160866668626) (lf 57727649128457)) (node (lf 128107668906183) (lf 9298059825442386935848) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105565) (lf 141303217700934) (lf 2105565) (lf 2105565)) (node (lf 3326259) (lf 9076743918260092289038) (lf 3326259) (lf 3326259)))) (node (node (node (lf 95118293082253) (lf 3211639) (lf 84665751093274) (lf 95118293082253)) (node (lf 11363464596172608782372) (lf 954848888546885656) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 7822320307239519846454) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 130851010822152) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12215107735) (lf 139648916504600) (lf 9076743930354720194596) (lf 12215107735)) (node (lf 1548349) (lf 9150296715071022415900) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 725157614727577612) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711438235534524476) (lf 9002704739286475030540) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 105014032031887) (lf 900815593925050414) (lf 1108000964973576242) (lf 105014032031887)) (node (lf 1515681) (lf 7379517371482252951582) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 945846087204503585) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 7305604285601620901902) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034107016) (lf 1144030864524427348) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698537165) (lf 9371909852132142661672) (lf 14698537165) (lf 14698537165)) (node (lf 1621361844068098088) (lf 141303620681844) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260741) (lf 9076491721079005593622) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 40133315338245) (lf 3539279) (lf 882787994900512790) (lf 40133315338245)) (node (lf 1433647) (lf 819734300642705424) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 9371846803936382615596) (lf 13758931085) (lf 13758931085)) (node (lf 16913105068) (lf 6051171642093026263048) (lf 16913105068) (lf 16913105068))) (node (node (lf 96217938927759) (lf 3539325) (lf 7748524308352129875994) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 954857684640038936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133055538446547) (lf 8043735281518988918842) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775308983) (lf 9076689871766028861448) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404224882845128286218) (lf 783715955963707422) (lf 891820483057057830) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 7527109337371195686940) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 882794047180668942) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388959) (lf 882782497342373900) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1351717) (lf 900819991971561526) (lf 9076743947946906239044) (lf 1351717)) (node (lf 47834058006599) (lf 8043681222930297585694) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 15973228582) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 130851413475342) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1071965573032230934) (lf 1006739467)) (node (lf 7583703087) (lf 6862900443329807499280) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 7600959373956556062766) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194345) (lf 7748308125674411048968) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 837759150552727568) (lf 882795691481808932) (lf 79724190736521)) (node (lf 8120639541) (lf 1144014369366392856) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 8855392031758801862734) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554745) (lf 5682236762817187397644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 810740302842593320) (lf 1108000964973576230) (lf 1286173)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 14832853203) (lf 130852689461270) (lf 14832853203) (lf 14832853203)) (node (lf 3162371) (lf 9002902897670079692812) (lf 3162371) (lf 3162371))) (node (node (lf 161631296618535) (lf 1080966176089964602) (lf 9003056051943247773766) (lf 161631296618535)) (node (lf 57730333745223) (lf 8043591156435308150824) (lf 57730333745223) (lf 57730333745223)) (node (lf 761889) (lf 141303217684548) (lf 761889) (lf 761889)) (node (lf 3408169) (lf 9002893891570336563214) (lf 3408169) (lf 3408169)))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 1126034057328492566) (lf 24740957921293)) (node (lf 16174686353) (lf 7822320286348798918672) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 9371900851529957670964) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 14228553884) (lf 98966985670680) (lf 7748515306650433257508) (lf 14228553884)) (node (lf 34638576115739) (lf 1135039055815114776) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151126) (lf 88519813152776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067229403) (lf 7748308127873434304524) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 52228882915351) (lf 900814494413422636) (lf 1098986069003108402) (lf 52228882915351)) (node (lf 1056817) (lf 6862963501421172195358) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 1157540563290570778) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 6051207674188580175886) (lf 3383707) (lf 3383707))) (node (node (lf 97318121808009) (lf 1135019267223158860) (lf 1126034062831419496) (lf 97318121808009)) (node (lf 114912455598217) (lf 7896125290236420390952) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 137452241600545) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 9076842997451894620174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 774704907479523466) (lf 3342711) (lf 1044919782924927002) (lf 774704907479523466)) (node (lf 16443187381) (lf 774706000279355416) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 9371864823832450269238) (lf 16174948553) (lf 16174948553)) (node (lf 1117027414004367540) (lf 882780298319118344) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117659959279767) (lf 783715955829489692) (lf 9076843009546522525732) (lf 117659959279767)) (node (lf 8389107771) (lf 7379454319987958022172) (lf 8389107771) (lf 8389107771)) (node (lf 122609976533143) (lf 1157515273583230988) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599029) (lf 738667308058443788) (lf 16980599029) (lf 16980599029))) (node (node (lf 122606218043535) (lf 963865988708352046) (lf 1108013059601662002) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 8855256897381701435422) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 130852890877988) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 9076491716680959082510) (lf 3277079) (lf 3277079))) (node (node (lf 368651) (lf 1135024764781297750) (lf 368651) (lf 368651)) (node (lf 14631420108) (lf 7379508371979579588652) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803241) (lf 1108019656671526945) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 7305649325995941199894) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1335435) (lf 3424585) (lf 9076536757075279380502) (lf 1335435)) (node (lf 1417261) (lf 1117024659922944112) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7527091331768779194412) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033337000) (lf 630578717978099720) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1171471) (lf 3473785) (lf 891797393312727066) (lf 1171471)) (node (lf 1499191) (lf 963857187447488536) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 9150548930943806783542) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 1098953083654127624) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774792) (lf 918823944650850332) (lf 9076897052742051069988) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 9297915703657241051164) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 945844441829752844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 9076536751577721241612) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104910) (lf 1144009973803499566) (lf 1108019656671526962) (lf 8191210140627843104910)) (node (lf 46734412128261) (lf 7600896314765679738910) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087639) (lf 10804936742) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 7305649321597894688782) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 1098960780235522070) (lf 40134926016521)) (node (lf 131403519221903) (lf 963849490866044944) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 7896161321232462676012) (lf 14832738501) (lf 14832738501)) (node (lf 139654084813006) (lf 7748272096877392019464) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 113811198828687) (lf 3473791) (lf 8560235090792355086362) (lf 113811198828687)) (node (lf 135252682408119) (lf 837768490630152216) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327672045651) (lf 9150566947541339553850) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371822262) (lf 1071984263790657544) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407194837147) (lf 918823944785068062) (lf 1107993268392067110) (lf 120407194837147)) (node (lf 8523341883) (lf 9150422815860589019164) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 130851414220814) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 1098955282677383180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1315079681447624741) (lf 981884785264377910) (lf 1099009164116394052) (lf 1315079681447624741)) (node (lf 117661570236615) (lf 8855401012569777553438) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 16778272806) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 891790796242960398) (lf 3178789) (lf 3178789)))) (node (node (node (lf 221195) (lf 3440993) (lf 1071972170102095894) (lf 221195)) (node (lf 7583703081) (lf 6420223621556246741008) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 7379517383576880857140) (lf 13893165199) (lf 13893165199)) (node (lf 16175145169) (lf 1125982379341692936) (lf 16175145169) (lf 16175145169))) (node (node (lf 114910844559503) (lf 963859940119330832) (lf 1098968476816818212) (lf 114910844559503)) (node (lf 12416639145) (lf 954873077803057176) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 88520082333708) (lf 16443416773) (lf 16443416773)) (node (lf 136905641238713) (lf 7305550241306580729868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280076) (lf 927833893154439208) (lf 137454523580454) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 9298113862040845713436) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 137449759227926) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 9002956940865608237068) (lf 3260675) (lf 3260675))) (node (node (lf 31338833174565) (lf 927851485340483656) (lf 9076897071433748742214) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 7379535391378320605224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827037) (lf 137452107866180) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 1071965572495360014) (lf 3244331) (lf 3244331)))) (node (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 7305649328194964455450) (lf 80999653353768227677749252)) (node (lf 168229171806259) (lf 8043744265628499492880) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 7527109351664846848054) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 9076536749378697986056) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47830836387863) (lf 113260637044760) (lf 8560181053094384680996) (lf 47830836387863)) (node (lf 138001528610971) (lf 6862900449926877265948) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748119) (lf 1044909887320236040) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052860663513306) (lf 693631310979350540) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 86441664234464075638292494) (lf 1080958479508570156) (lf 130855171833906) (lf 86441664234464075638292494)) (node (lf 1564833) (lf 7379481342685233922078) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 90170758316068) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1071939184215900174) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289417) (lf 1135020366734786638) (lf 1126035163148370036) (lf 128104984289417)) (node (lf 128107668906121) (lf 7896161319033439420456) (lf 128107668906121) (lf 128107668906121)) (node (lf 1982626) (lf 137453047652434) (lf 1982626) (lf 1982626)) (node (lf 3473729) (lf 9076897040647423164430) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 4630585349) (lf 3391821) (lf 891795194289373206) (lf 4630585349)) (node (lf 33538124849165) (lf 1144050655733727352) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495245659191222284) (lf 7379535393577343860780) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517037) (lf 8559919828922833928200) (lf 16980517037) (lf 16980517037))) (node (node (lf 43433863667727) (lf 3219847) (lf 7305793443383040573466) (lf 43433863667727)) (node (lf 34638307680295) (lf 783718697226534936) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505596499) (lf 7896107285733515526202) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684412239320891446) (lf 7748515291257270468616) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50029859676187) (lf 981874339434151964) (lf 108856349179942) (lf 50029859676187)) (node (lf 12685107357) (lf 8043564128240474112028) (lf 12685107357) (lf 12685107357)) (node (lf 1777753) (lf 1098966829160628236) (lf 1777753) (lf 1777753)) (node (lf 14093889002893308837950) (lf 891789696731234316) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270365) (lf 918833290969448500) (lf 8560181070686570725444) (lf 270365)) (node (lf 1459212463857246212) (lf 8855274911780210950174) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054863) (lf 108862456250406) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 9076536752677232869390) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 7748515298953851863062) (lf 110512261177481)) (node (lf 130853696299150) (lf 6715317483540607893520) (lf 130853696299150) (lf 130853696299150)) (node (lf 52232104501263) (lf 9371909854331165917228) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654017433774) (lf 9076437670186895654920) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 927837191354318991) (lf 734172510832263184) (lf 9003056027753991962650) (lf 927837191354318991)) (node (lf 1515577) (lf 963869282075574296) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230546) (lf 8855365006862502707272) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 1099009160089862152) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776331) (lf 981874339568369694) (lf 130855171833894) (lf 102815008776331)) (node (lf 4228243487) (lf 7822320292945868685340) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 82465922490390) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 7748515293456293724172) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 1126035159927144516) (lf 99517413531813)) (node (lf 1646665) (lf 9371927861033094037534) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 15973228594) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 1098956382189010958) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10403045515) (lf 3539297) (lf 9003056025554968707094) (lf 10403045515)) (node (lf 11879702673) (lf 7895963147455695224848) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 7896044232040197341236) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577896691) (lf 7305604282303086018568) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674566190327676371080) (lf 1134996725959720976) (lf 891802890870865956) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 1135017065582231576) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254343) (lf 630578723279699976) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812360888) (lf 9002650696090946486284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 1080956280485314600) (lf 1108019656671526950) (lf 103914386186381)) (node (lf 516145) (lf 9150566931048665137180) (lf 516145) (lf 516145)) (node (lf 16846119123) (lf 84671052693530) (lf 16846119123) (lf 16846119123)) (node (lf 3326211) (lf 9076842996352382992396) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241161) (lf 1080973872671359048) (lf 9076843034835289964626) (lf 57727112241161)) (node (lf 110514274869385) (lf 7896107275837910876200) (lf 110514274869385) (lf 110514274869385)) (node (lf 1826977) (lf 130855171833889) (lf 1826977) (lf 1826977)) (node (lf 3195187) (lf 8560235084195285319694) (lf 3195187) (lf 3195187)))) (node (node (node (lf 95117487743115) (lf 3309941) (lf 9002749782979330211866) (lf 95117487743115)) (node (lf 64325524299827) (lf 783712100156669976) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 9150422830154240180278) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576181) (lf 891787497707978760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252047979033067543) (lf 131952334995480) (lf 1126008769500200996) (lf 1252047979033067543)) (node (lf 1126004373065261210) (lf 7895918118056491204636) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631495) (lf 1107974028146950152) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052310303523002) (lf 7748326142271943819276) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 87421577519247) (lf 810743601377476654) (lf 1044950569250865202) (lf 87421577519247)) (node (lf 1548449) (lf 7896017198347805163550) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 882795697723179044) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 693632410490978318) (lf 3375377) (lf 3375377))) (node (node (lf 1044931881915941000) (lf 1080980469741125716) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262138234951729288) (lf 8043744278822639026216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1108013059601661985) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178821) (lf 693636809342795798) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1122313) (lf 3408207) (lf 1098960780235423766) (lf 1122313)) (node (lf 11611185293) (lf 774698303697911824) (lf 11611185293) (lf 11611185293)) (node (lf 14027432077) (lf 7822320301741961707564) (lf 14027432077) (lf 14027432077)) (node (lf 16913399980) (lf 1125976881783472136) (lf 16913399980) (lf 16913399980))) (node (node (lf 9961593105864873598986) (lf 3441021) (lf 9002893898167406329882) (lf 9961593105864873598986)) (node (lf 65424633258023) (lf 963862685005709336) (lf 65424633258023) (lf 65424633258023)) (node (lf 119861130461395) (lf 8043699252721969889338) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775538359) (lf 7748524298456525225992) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50029859659787) (lf 1144003926019784732) (lf 134148203626534) (lf 50029859659787)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 725164211931660302) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 1098955282677284876) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319069) (lf 1116991674574110772) (lf 1126008771647684676) (lf 1319069)) (node (lf 14228717765) (lf 7600959365160463040542) (lf 14228717765) (lf 14228717765)) (node (lf 6375989279) (lf 127550328455201) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 891790796242862094) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13423149193) (lf 3473751) (lf 1126007669049032726) (lf 13423149193)) (node (lf 3288719405) (lf 6198817656675055681552) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 7896044228741662457902) (lf 14027448519) (lf 14027448519)) (node (lf 1657395039200477232) (lf 675614714251886600) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 783715955024183312) (lf 1126034057596928026) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 981884780365135896) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 8855401035659521736776) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955257345633878072) (lf 1126034056388968456) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952629915) (lf 1144003926154002462) (lf 1044950569250865190) (lf 981886983952629915)) (node (lf 12819325103) (lf 9298059818845317169180) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 882794047717539862) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105597) (lf 7748524300655548481548) (lf 2105597) (lf 2105597))) (node (node (lf 98967590576290) (lf 954865386523361338) (lf 9076743949046417866822) (lf 98967590576290)) (node (lf 40136939708425) (lf 7822203205952626606120) (lf 40136939708425) (lf 40136939708425)) (node (lf 778273) (lf 891820489163980868) (lf 778273) (lf 778273)) (node (lf 3260711) (lf 7748515294555805351950) (lf 3260711) (lf 3260711)))) (node (node (node (lf 15944059559947) (lf 3342697) (lf 1108016360284143638) (lf 15944059559947)) (node (lf 16174686381) (lf 7896026197850478526480) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 9371846808334429126708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 738665108229881864) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295670941) (lf 92369915805720) (lf 1098968476816916516) (lf 14295670941)) (node (lf 33539064487963) (lf 1080980466318344216) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003799) (lf 738665108095639560) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140467) (lf 675616912469835788) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1302559) (lf 783720904101576748) (lf 945863679390810162) (lf 1302559)) (node (lf 466993) (lf 6862945487022662680606) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 882794047985975322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 9076897039547911536652) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678582308) (lf 963882481382768716) (lf 1099009166532313192) (lf 89464347826477860678582308)) (node (lf 119310502125705) (lf 9371846801737359360040) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 1107994367903711265) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 1126015365093670926) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 882790193923670042) (lf 112710479126669)) (node (lf 11363716799950966136882) (lf 963856087935844376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 7896107283534492270646) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 1098953083654029320) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14362591383) (lf 734173611149213724) (lf 1126015366570065956) (lf 14362591383)) (node (lf 4094124085) (lf 9297870667660967264284) (lf 4094124085) (lf 4094124085)) (node (lf 118211661586583) (lf 725162012774154252) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498824769596) (lf 9076491715581447454732) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 122606218076303) (lf 918829992434565166) (lf 137453047005234) (lf 122606218076303)) (node (lf 2105529) (lf 7527091324072197799966) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 945846092506480676) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 7748326143371455447054) (lf 3490065) (lf 3490065))) (node (node (lf 3959808045) (lf 981902377450422358) (lf 3959808045) (lf 3959808045)) (node (lf 13893214347) (lf 9371927866530652176424) (lf 13893214347) (lf 13893214347)) (node (lf 1621357445551554600) (lf 135255903445110) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293509) (lf 1125984579304505366) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 22541666164741) (lf 3162451) (lf 891795194289471510) (lf 22541666164741)) (node (lf 3288719399) (lf 837748699420622864) (lf 3288719399) (lf 3288719399)) (node (lf 1810637) (lf 7822338316140471222316) (lf 1810637) (lf 1810637)) (node (lf 140203907735759) (lf 639585916427550728) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124972175) (lf 3359103) (lf 8560181047596826542106) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 963864884028997656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 9371900854828492554298) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 1126008767621152776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10404369013426366930954) (lf 810737553727979550) (lf 945863679390810150) (lf 10404369013426366930954)) (node (lf 1564735) (lf 7600896313666168111132) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 891801246435426318) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 891789696731332620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 29140078370853) (lf 918834390481076278) (lf 1126015368717549636) (lf 29140078370853)) (node (lf 179225630408775) (lf 8855337962174994251806) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587355) (lf 17248927782) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 1098956382188912654) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1812045835) (lf 3440987) (lf 9002902903167637831702) (lf 1812045835)) (node (lf 3288703017) (lf 7379409277394614468624) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 7822320302841473335342) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194321) (lf 8559964864919107715080) (lf 16175194321) (lf 16175194321))) (node (node (lf 97316511015053) (lf 900809545336029200) (lf 891802890870767652) (lf 97316511015053)) (node (lf 3825541145) (lf 963872580610506776) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 9298239990318203011150) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456473) (lf 6051171644292049518604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025421) (lf 819747502097350696) (lf 137453047005222) (lf 33537051025421)) (node (lf 12819292319) (lf 8043708243428550230044) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 141303217307670) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 9076689873965052117004) (lf 3187075) (lf 3187075))) (node (node (lf 161631833489447) (lf 1116994973108994106) (lf 9076843028238220197958) (lf 161631833489447)) (node (lf 57729259986953) (lf 9371756729744811786280) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056857) (lf 1107993268392067105) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 9076680867865308987406) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 1126035156840136726) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 7896107262643771342864) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965263) (lf 8043744285419708792884) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 7748371176069194350600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1736884) (lf 100066497314840) (lf 8560172045895129923620) (lf 1736884)) (node (lf 4228341787) (lf 1144050653250650136) (lf 4228341787) (lf 4228341787)) (node (lf 103367511432038939215052822) (lf 74775448043528) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067229371) (lf 1071939184081682444) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 34636696870927) (lf 918828892922937388) (lf 1107993268392067122) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 7527046288075924013086) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1044923634571608090) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 675618011981463566) (lf 3178761) (lf 3178761))) (node (node (lf 128104984289445) (lf 1144026466477916236) (lf 1126035162343063656) (lf 128104984289445)) (node (lf 128107668906181) (lf 8043699242826365239336) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 137452242346054) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 1126027459721756686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918820095555379338) (lf 3375481) (lf 130852218781722) (lf 918820095555379338)) (node (lf 12685058213) (lf 783713199668314136) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 9150539923744552026166) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 891787497708077064) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330428900450345598984) (lf 810737553593761820) (lf 1126027461198151716) (lf 10330428900450345598984)) (node (lf 4094074925) (lf 7600815248872875294748) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068439) (lf 88520081588236) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067245757) (lf 7231862344203410636812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122608365592727) (lf 981880387217866798) (lf 137454523580466) (lf 122608365592727)) (node (lf 1613893) (lf 9150404802561591132190) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 141303217422372) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 1125984578767634446) (lf 3293463) (lf 3293463))) (node (node (lf 483375) (lf 1144031964036055126) (lf 483375) (lf 483375)) (node (lf 13826097290) (lf 7527082324569524437036) (lf 13826097290) (lf 13826097290)) (node (lf 132506789159081) (lf 5239505895649074839560) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227975) (lf 7748371183765775745046) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1327242) (lf 3457353) (lf 1125990076862726166) (lf 1327242)) (node (lf 3288703013) (lf 1135039058432458864) (lf 3288703013) (lf 3288703013)) (node (lf 51132458639373) (lf 7822239236948668891180) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355079848104) (lf 7231754255613330292744) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 25840603766799) (lf 3506553) (lf 130852218880026) (lf 25840603766799)) (node (lf 31339772796967) (lf 981871586225405976) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522266157846528083) (lf 9298122883533751631926) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 1107960283043086344) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 927831143905607708) (lf 1126034058268016676) (lf 1269787)) (node (lf 8389107741) (lf 6862963500321660567580) (lf 8389107741) (lf 8389107741)) (node (lf 9076770979996205891734) (lf 1157540562351046668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 1125990076191637516) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 819754099167117364) (lf 137455328985138) (lf 8191210140627843072142)) (node (lf 1459212463857270853) (lf 7822257243650597011486) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 107756703236129) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 7748371179367729233934) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 1107967979624480790) (lf 40134926082057)) (node (lf 131404458745999) (lf 1134986279256260624) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931085) (lf 8043735273822407524396) (lf 13758931085) (lf 13758931085)) (node (lf 139654084812974) (lf 8559928836122088685576) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 783713206245908618) (lf 3506559) (lf 1071972170370531354) (lf 783713206245908618)) (node (lf 1107989974287310998) (lf 900818886352863256) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158341) (lf 9298140900131284402234) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117028513516011702) (lf 9003056017858387312648) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558603) (lf 927831144039825438) (lf 137452107366438) (lf 102814874558603)) (node (lf 4228309039) (lf 9297996768450533867548) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 1107974028549603342) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 1107962482066341900) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1315075283132653572) (lf 1080963977066709046) (lf 1108016363371151428) (lf 1315075283132653572)) (node (lf 13826064583) (lf 8855419026968287068190) (lf 13826064583) (lf 13826064583)) (node (lf 17114587343) (lf 107762944606258) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 945833992576712718) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597722763) (lf 3473761) (lf 9076743922658138800150) (lf 9597722763)) (node (lf 7583703057) (lf 6715371526736136437776) (lf 7583703057) (lf 7583703057)) (node (lf 16040845519) (lf 7896026217641687826484) (lf 16040845519) (lf 16040845519)) (node (lf 16175145137) (lf 6051225685288554807304) (lf 16175145137) (lf 16175145137))) (node (node (lf 97316510998665) (lf 981874338628845584) (lf 1107975676205776932) (lf 97316510998665)) (node (lf 16711622839) (lf 963880277192015896) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 134151224172660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641107641) (lf 7748272099076415275020) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164998020239958028) (lf 954855490918711336) (lf 134156391448614) (lf 10478164998020239958028)) (node (lf 9371806279240076607646) (lf 8043744272225569259548) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846151899) (lf 738678859909857306) (lf 16846151899) (lf 16846151899)) (node (lf 3285391) (lf 9076743917160580661260) (lf 3285391) (lf 3285391))) (node (node (lf 22542605918217) (lf 954873083104755784) (lf 1126034060549718086) (lf 22542605918217)) (node (lf 114912455614661) (lf 8043618178033072422952) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 945864778902454305) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 9002902898769591320590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 7748371185964799000602) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 9298239956233342550032) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 7822257256844736544822) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 1125990075923202056) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447000599) (lf 116559171977240) (lf 1071965573971755044) (lf 47832447000599)) (node (lf 104466222637210) (lf 7379409283991684235292) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415303) (lf 1044923633363648520) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 693631311784656908) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 86441664369572614550798358) (lf 1116987276527599660) (lf 1098987168514752562) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 7822203200455068467230) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 90163309215777) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9076473702282449567758) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160329) (lf 1144027565989544014) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 8043735271623384268840) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 130857453813793) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 1126034056791621646) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483134469) (lf 3457357) (lf 945838390623125526) (lf 2483134469)) (node (lf 11879686309) (lf 1144052854756982908) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493409292) (lf 7527109346167288709164) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16174915757) (lf 1071933686255026184) (lf 16174915757) (lf 16174915757))) (node (node (lf 9961448981879765196810) (lf 3375485) (lf 7748515301152875118618) (lf 9961448981879765196810)) (node (lf 34638307680279) (lf 819747494782369816) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 8043681238323460374586) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537855774774) (lf 8560172030501967134728) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029725442059) (lf 1080953531236483100) (lf 115454224252966) (lf 50029725442059)) (node (lf 16980091067) (lf 6862999529118679597084) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 1107974028415385612) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889967) (lf 945832893064986636) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270361) (lf 927840490224205876) (lf 1071965576119238724) (lf 270361)) (node (lf 117111747322053) (lf 9150422816960100646942) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 115454224154657) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 1125990076325855246) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11275468937) (lf 3359063) (lf 8560172038198548529174) (lf 11275468937)) (node (lf 1071961176731410574) (lf 6862891436130552741904) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12322848423588720590862) (lf 9371927868729675431980) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 1125977981295116296) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354310794) (lf 734173610343907344) (lf 1126027460527063066) (lf 927837191354310794)) (node (lf 3825655861) (lf 1144013269854748696) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230532) (lf 7896161336625625464904) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393833) (lf 1108016359344619528) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073901723) (lf 1080953531370700830) (lf 1098987168514752550) (lf 120409073901723)) (node (lf 8523341871) (lf 7896107269240841109532) (lf 8523341871) (lf 8523341871)) (node (lf 1117012018962530504) (lf 88520752676886) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1056889) (lf 1071964472849498124) (lf 1056889) (lf 1056889))) (node (node (lf 810742502202319010) (lf 900822190994817082) (lf 8560235114981610897478) (lf 810742502202319010)) (node (lf 44535120453701) (lf 7895981175048344272936) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 17248927794) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 1107963581577969678) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171595) (lf 3178857) (lf 9076843001849941131286) (lf 1171595)) (node (lf 16174686383) (lf 9297915697060171284496) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 8043618184630142189620) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 7748326140072920563720) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850316) (lf 1144003925214478352) (lf 945846087204618276) (lf 7674638256168252850316)) (node (lf 1116994424628740264) (lf 954876376337989656) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 52232641470535) (lf 725157614459142152) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812229816) (lf 9076437672385918910476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684861581) (lf 1116985077504344104) (lf 137455328985126) (lf 12684861581)) (node (lf 1056831) (lf 9298140883638609985564) (lf 1056831) (lf 1056831)) (node (lf 14698569883) (lf 84665751052314) (lf 14698569883) (lf 14698569883)) (node (lf 3350935) (lf 1126027459587538956) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 1117002669690388552) (lf 1108016364310675538) (lf 26940786647049)) (node (lf 128107132035271) (lf 8043681228427855724584) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810649) (lf 130855172579398) (lf 1810649) (lf 1810649)) (node (lf 3277107) (lf 1071972169565224974) (lf 3277107) (lf 3277107)))) (node (node (node (lf 95118293049483) (lf 3342709) (lf 9076536759274302636058) (lf 95118293049483)) (node (lf 64324987412517) (lf 819740897712504856) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 9371783759039157452854) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 945830694041731080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047979033116695) (lf 136350381572120) (lf 8560235096289913225252) (lf 1252047979033116695)) (node (lf 137451571470490) (lf 8043492070646436053020) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804653068499) (lf 1107960283781840904) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 8559982881516640485388) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031895) (lf 819750800632234030) (lf 130855977238578) (lf 105014032031895)) (node (lf 2105533) (lf 8043591150937750011934) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 891802890870751265) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 693632411296284686) (lf 3408145) (lf 3408145))) (node (node (lf 1044936279962452104) (lf 1117009266760155220) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 8855401018067335692328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 1108013062487457896) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195205) (lf 7305604289999667413014) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13745036271621) (lf 3457359) (lf 1107967979624382486) (lf 13745036271621)) (node (lf 12684992653) (lf 783705503086870544) (lf 12684992653) (lf 12684992653)) (node (lf 14832738501) (lf 7896107278036934131756) (lf 14832738501) (lf 14832738501)) (node (lf 16107798700) (lf 5534662808028219293704) (lf 16107798700) (lf 16107798700))) (node (node (lf 87420906365067) (lf 3473789) (lf 9076680874462378754074) (lf 87420906365067)) (node (lf 65424633258007) (lf 1144006672784883736) (lf 65424633258007) (lf 65424633258007)) (node (lf 133055269994707) (lf 9371864826031473524794) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672215) (lf 8560181037701221892104) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 756694358199435294) (lf 135247849472038) (lf 50031738740763)) (node (lf 12684992669) (lf 8043600157037493141532) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 738678859104550926) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 1107962482066243596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319057) (lf 1144013272338382900) (lf 8560235113882099269700) (lf 1319057)) (node (lf 14228750533) (lf 7822320294045380313118) (lf 14228750533) (lf 14228750533)) (node (lf 8523603999) (lf 127554154201126) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 945833992576614414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109962438246537) (lf 3490135) (lf 7748524306153106620438) (lf 109962438246537)) (node (lf 3288719401) (lf 6346391609265000529936) (lf 3288719401) (lf 3288719401)) (node (lf 16040730831) (lf 8043618181331607306286) (lf 16040730831) (lf 16040730831)) (node (lf 13577380161131920359472) (lf 7231799291609604079624) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849072136) (lf 810737552788455440) (lf 1126035157108572186) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 1080963973643681816) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 9298239987019668127816) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554793) (lf 1126035155900612616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981886983818403978) (lf 774711505823563816) (lf 130855977238566) (lf 981886983818403978)) (node (lf 12819325087) (lf 7822338307344378200092) (lf 12819325087) (lf 12819325087)) (node (lf 12765570287955625000986) (lf 891801246972297238) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105593) (lf 8560181039900245147660) (lf 2105593) (lf 2105593))) (node (node (lf 30239724216359) (lf 963872585778118714) (lf 1126015368851767366) (lf 30239724216359)) (node (lf 57729796874311) (lf 7379508369780556333096) (lf 57729796874311) (lf 57729796874311)) (node (lf 761945) (lf 945863684692525124) (lf 761945) (lf 761945)) (node (lf 3309863) (lf 8560172033800502018062) (lf 3309863) (lf 3309863)))) (node (node (node (lf 15944059559941) (lf 3285391) (lf 137454926610454) (lf 15944059559941)) (node (lf 11879653521) (lf 8043618164838932889616) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 7896125296833490157620) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 738665109035188232) (lf 16846315731) (lf 16846315731))) (node (node (lf 1474716) (lf 94568939094040) (lf 1107975676205875236) (lf 1474716)) (node (lf 4094124059) (lf 1135023662652096536) (lf 4094124059) (lf 4094124059)) (node (lf 65427317907527) (lf 738678858701897736) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140443) (lf 7231799293808627335180) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 17044242358287) (lf 819749701120606252) (lf 1044942872669356082) (lf 17044242358287)) (node (lf 1056825) (lf 7895963155152276619294) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 891801247240732698) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1126034056657403916) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678582280) (lf 1080976071694614604) (lf 1108016365787070568) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 7600977385056530694184) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 1107994370789785670) (lf 1777873) (lf 1777873)) (node (lf 3424565) (lf 1071984264193310734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552868493) (lf 3277175) (lf 891797393312628762) (lf 112711552868493)) (node (lf 11363716799950966136868) (lf 981870486713761816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 8043681236124437119030) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 1107960283042988040) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14362787991) (lf 756694358065217564) (lf 1071984265669705764) (lf 14362787991)) (node (lf 4094124077) (lf 9371657643955939688476) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164759) (lf 725164211797442572) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711438235534327868) (lf 1125984578633416716) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 122608365592731) (lf 927837191689322542) (lf 130857453813810) (lf 122608365592731)) (node (lf 1450145) (lf 7896026205547059920926) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 1044925280483049505) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 1071941383239188494) (lf 3522833) (lf 3522833))) (node (node (lf 385069) (lf 1080981569252753494) (lf 385069) (lf 385069)) (node (lf 14698520715) (lf 9298239969427482083368) (lf 14698520715) (lf 14698520715)) (node (lf 1621361843598065704) (lf 141303754899574) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342661) (lf 738672804811276310) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 40133852209157) (lf 3195219) (lf 945838390623223830) (lf 40133852209157)) (node (lf 4228243495) (lf 900799095143333904) (lf 4228243495) (lf 4228243495)) (node (lf 14832738445) (lf 7896125292435443646508) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735727) (lf 639585917232857096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198713999) (lf 3383707) (lf 9002902905366661087258) (lf 113811198713999)) (node (lf 135802102669463) (lf 954858784151683096) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369477) (lf 8043744288718243676218) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805995245751) (lf 8560235080896750436360) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10404369013426501148682) (lf 819744752982736926) (lf 1044942872669356070) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 7822257242551085383708) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 945844441963970574) (lf 5973286937) (lf 5973286937)) (node (lf 140204310257855) (lf 945832893065084940) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 24741763391493) (lf 927841589735833654) (lf 1071984267817189444) (lf 24741763391493)) (node (lf 179226167279687) (lf 8043699237328807100446) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070879) (lf 135250735710246) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 1107963581577871374) (lf 3473695) (lf 3473695)))) (node (node (node (lf 106507) (lf 3318163) (lf 9076689879462610255894) (lf 106507)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 8855337970971087274030) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194289) (lf 1071939183813246984) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697059469) (lf 918823943845543952) (lf 945846087204519972) (lf 114908697059469)) (node (lf 8120639529) (lf 981886979388424216) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 8855401042256591503444) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456441) (lf 639588115450806284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069837) (lf 837761900606865448) (lf 130857453813798) (lf 51129237069837)) (node (lf 17114325175) (lf 8855364982673246896156) (lf 17114325175) (lf 17114325175)) (node (lf 16846135515) (lf 1107974029086474262) (lf 16846135515) (lf 16846135515)) (node (lf 3195139) (lf 1126008767889588236) (lf 3195139) (lf 3195139))) (node (node (lf 161631833538599) (lf 1135009371618508858) (lf 1099009164250611782) (lf 161631833538599)) (node (lf 44535120437257) (lf 6863008542915004121128) (lf 44535120437257) (lf 44535120437257)) (node (lf 1056849) (lf 1107993269130674244) (lf 1056849) (lf 1056849)) (node (lf 3457321) (lf 1126007668512161806) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 738675003834531866) (lf 42334217707533)) (node (lf 32439284441139) (lf 8043681215233716191248) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 9371909858729212428340) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 8560027915313891016712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14228553884) (lf 102265520603160) (lf 9076680879959936892964) (lf 14228553884)) (node (lf 3959840795) (lf 6198817663272125448220) (lf 3959840795) (lf 3959840795)) (node (lf 103367511432038389123694614) (lf 88519813251080) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067032763) (lf 9076473701182937939980) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882915343) (lf 927836092177694764) (lf 137452107366450) (lf 52228882915343)) (node (lf 1564861) (lf 8043555122140730982430) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 130852689494042) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 675618012786769934) (lf 3211529) (lf 3211529))) (node (node (lf 101716168319113) (lf 963883580894396494) (lf 1108019664724607092) (lf 101716168319113)) (node (lf 119310502109321) (lf 9371864816135868874792) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 130855977885778) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 1099009160492515342) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828891648401546) (lf 3408249) (lf 1098962979258679322) (lf 918828891648401546)) (node (lf 16443220149) (lf 810734797835190296) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 9371900852629469298742) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 945830694041829384) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10330573015638421454856) (lf 819744752848519196) (lf 1099009161968910372) (lf 10330573015638421454856)) (node (lf 4094074909) (lf 7822176177757792567324) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 88520081686540) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599005) (lf 7305649320498383061004) (lf 16980599005) (lf 16980599005))) (node (node (lf 7010483411371519295630) (lf 1080959579020197934) (lf 134156391448626) (lf 7010483411371519295630)) (node (lf 46734412161093) (lf 9371765731446508404766) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 1098968479837356068) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 738668406764765198) (lf 3326231) (lf 3326231))) (node (node (lf 385035) (lf 1080983768276009050) (lf 385035) (lf 385035)) (node (lf 14631403658) (lf 7896017206044386557996) (lf 14631403658) (lf 14631403658)) (node (lf 136904835670185) (lf 5682227753418909384712) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260743) (lf 8560027923010472411158) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p42085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2c33886cea67f0c1c37b533d8b7616b4072933302ce4cee3cc8780a67314942d0846f0bc14cde1bf8461081d4c1e2e1930702d54cd608b825f21154cce28a80e50201051e0c8805d0ad2051a998c18d0606016c0a3532f8e5a158c33186f8a47f000c91f811aa65b194425e8498a6570b0429093038b864c0c08053298f7206f2970c1910582148497080b6a64f106c992c04b00f91dde3bb880b8fd6202a991c8630eeb212c3ba5321848e11ac05a531f860e1d5e0c6856b0ead1bd60c686f4975b0f341c94b93831e0b042908101261e1ad237ac56b060e1bd25a8c8990f2f212c3cb4b298c9a179257bcb9316a22ca408b8af697272eb45c9810d19511e8e32891ee8eb31d643d1531d8bd60afc9264bad8222042c5d6531b8502086298cc3cd006120b60c693188ea71d4c4165319820a1e440a146f58dea050a416c82d09594c5e0c681468f7f21843df52fd831e4bf298ac24325c51f8e1ae81030fc61e164418784a6271f8c1ae52b3a5660d72971c18f25c54c363c288830ee11f6644f87d88eaf4c3437ac7970eae226437a531185821ac4082930f910e1e2642587888c7308ec31c530d860e051a96cc65f25b14c2e0278006a6131d5c0c7878902094c1e3cc8840a60b170c981c785110621123b9c49d01b11d563aa8772a60321643ccc89f0f314bfe04f8626a5fb04143c8814690e7223443952fb8912484c13052f9904612223a2c74500051fb63f6838aa5ef18040f541b3833206ca97ac0d50ced4bce2628396a5e34b441c452ef87c20e4a968d2d103514bb63ac87768faf06343eb52eb851a493a3c8c79111261e0a42fc75510bd4ba60368006900f221443088068f871d643e152e78096001a3a8c751101a1032972c051000d4b8e05c92e18ee21d4c3c28104a5bf0e7c1c592dda3fe1fe296dc24708d618e296cc3010df14b5e183856b0d6a1be443f88919126224296ac65d0a32158c35a84ad105621fa969c013071a1fdc3d681aaa48349040de52d18f561fd641f87f4a59f1d643c54871835a07aa3f6c7ed111621c2966c2190c294b2e32b82e8a593013409c52c7891a208e001882310ae1d1291bc02b0f5e1d76445875c8f731ee491b839ea58b0a4c3d852c389ea0eaa960c04d000d4afe39985a70bc14af619b812d03094aee2fd86d2a57309440d681e896174ae417d82f716154ae65838305164d4ade289872f056a0c9c34392b586ba1acc959c8810fc54a7623a929ca51f4a3c0a34127824e001a094c129000d4a262e19289095d4a6e0ca857325354ac619d92aaa55f0cec35552ad8e661ce431352ab849608a2954c195061a0ccc1bd52a7898a0372952c33b05454a8e1b892a186c208a294fc64f0bc94a761c783e8a537166c2f04b9588de166c5ca85e107e64a66294839698770a5c14c8f088b97172c2e6837a972b15b42b783968fc31f841ae4b65972a022c0448b64972b2e540438c3aa5034a041ae5297833207a294ac56d01b101ee024807aa527194c3514add8e561cbc56e52918eb221325fcc72b0e5e2fe2942c32b250922063a98880a51f170c3c88893108512ae2ac8585095509ce18f8272a51b234c003528b832a15f403c81528957143c24285c309564a26421882b912620aa424c7571092170a44ec5c310821d6e3ad889d24a94a1e87584d321e520464258810a50b0abc344928386ba4954940c7df24ff227c44e527d8a5203723bcc88d0ef109ce17a82af04be0d7493e82728fab224c3ea527d8faa224c3f0527b8a5a1b4293cc11f10421e3643a878ca4ef131414152758bfe1b4a67dccfb19f20dea939c251062206b410c47d7828e09dc3c988830fad49c632985e4a4df06b4936c311050549ae16480d6a4d30c44128837a82ff064c0bf526788ea0e3c1f84a79832629e2932c199000d498e19982e6a4c3064c19b817ea4bf496c3fe5253860e494a92ec7b324b721d43b4470d8e56163c38652598e1e1aaa92bc72b0b261c3292ac72b0e19494e396856b06ba051c3f0925191261e42927c731249b18dc1ae885f10c21f923bdc4bb09311d1e3bd87470f6a06f2417c89f105d209642c8813913e204a3a5c8250cd21d2c436524b8ca649260cc85e4a48f0a040da52458f6a490e42b877aa46348c41ce4801907e20023a1c7430005490690287aea47f48043c6523d8f8e48ee00187498e961d223a7c74f0f7148e63dc83a1246f1d3c40147418e821fec1d04767911a1d9a91ac4f501f51ec63d881bea46707041ce81bb2463200441f87b6a45f1344916c3a124571234914c7fb111a207a913c38d0e7b1fb439e873b8e76000a63ec0130355174e6f08df30e6e1ccc2ec85d3098e36ec253848918fa1a0c63f47ad8e9e1eb2912c7390e6a4862911c41b072d48868ff881ca3eb000c8fa81aaa43f098c909848aa43b20fc412521b90ae208a90cc4190c25485e14a8df6a42b12341329213904a20fc3e85211839206f23d8c7b10e821f34132520fa3da1f32906c26124171f343a087b10379482614a8264a40f1f2c902c88b0f49480e13782628ec7222c3b147cf90ae1f3a900c8750e8547fe44587eca3fb0b7c13251fb808e02ec05551f9835247de00191f58f4a222c39d51f3808e001a8f8c88d0ff51f1643a87c4a3df13d424d51ed911a1ec28f5c4c9090d47a623382450bda18da8f3c3a307cd) (ReplayFast.packedGroup 6 0x1ce439a9364a89f188c394544d858e1b42a25c191108621043aa8785016e0d540825449819e033412b8034a88f054c18980dca88b15e41868152a8870d040c254418a52148c1d2543f8cae154424c543d8ff60e722f9c6af0be550ee1d68604a87302bc0549437849a034aa1ad21d091950ce26883a0a8630bec37c942f91221f829e6c285279950b614a81bca857444ca14c2211f55509e19b82e6a84b0a640de44938992127424954238aa24f4aa10c2991ebd507e102939ea83b0c24173541b852e0992683c31104920dea404c80906b934166838d0506f5356e6ad8d5906f5506635785f6a82f06649235415852a0982a09c1c10375504628080f4a81f099c0d9540b852a06f40e0940aa81b078c0d9487790ee1ed2a05d3cd036550261da8e50a80f13441cf540588e20e9aa01d2810e155006314825b01554ffe13c81b2a7fb11e49a353fb83c60f5c30253f989120eb426483a8a7ef003472a53f587c20e529f9c29723f94fc63e78744a7df1bac373833f26994fb62ac838ca7d70b1c36743cf88760f3c1d342aba78a1eaa154c2ab06c20aa29f4c2df24114f9e264839ea7cb195c24c53e3896e12629f0c2951c694f7e3028601059a1b3a9eec1e70d9d4f6e23d852907cd4f660e48e0c8a8b14f42a285e0a7af48149bc53d5a23a08847da53d38cae126a9e8c27b0cf54f3e39e8388a79b099c13053cb90020e7a9e4c3c7074d4f1e1e583a6a6f3071c9bc53c5801648ea9e1c22127830a640df53bf8ef203ba9dec7a106b94d169a28878a77708840df53b9902e210a9dbc3cb07514ed61ca83930a4615d42f053b38a4e1b3a9d8c53109194ebe009800b1cd54eb61378260a7570eb49d4c49d07294e9e34685ef03794e961d9839ea7471a34345872b06564d469a8870aa7430ef41cf539f838206c2726c3c11c994e763578666a7370b8c9c6539987260e5c1d6849d272f0e7c9cad22909114e4e91d87d104c14e460269264a71f1274244538b90be18da171c2e327154e3632786ed0dd61c5c37e837aa7170b941bd53898daa17929c3c87f11221be29c2c6672707211c3e540678166019a9c0c26704c54dfe1da839ea6fb134426a8ffaa6f707449bcc00b034d4dde137937584c24da690381aaa6a7129c24453519092229a9a7c14901014d1690e8488a67f1cfc99bd1f1073d4cce244922107194cae0cc929ea63b01249ba53118e0e1a2a96cc63525af217c421480b8a3e202a96ac24526394a3e0c6928ea57711a49a852a5831e4caa3ebc2ff0fad49d639692d6a4d31cbc9885253858a4a925c9c72d25a9224e0c69252911b01449b4488b8a364d4a441c731268921d63978b9290d7063c99948678ac24cda430c72d267d215e39792d88c731cc431c48518e6e4aea425c2c924d120fe16282a2906f1cdc93a46b58e5e1ad2359c72f0d6505160c68144828706340a14141831a0502385c72b0e151c2639587088d631cbc35846f38e5a1bca05cc191017102d60c880b48c671cc431946318e6218c2082c18f020903fe0c780fe8203063c08040fd831e03f2081c18f02051be639686f88de31cb437846f78e5a1bda31ac7310c69206642588369013212c40c47dd909620223d0c84b0f41000e3ee80028fa71f743e9477f8fba1dfa3bec83f0ef91d8641f8760902f218440b480f90c2203a419c8831065201644188049077224c41d480d912620323edc8930fb5213e42b886a8f1f215c3c7476590ea1d92426c88d10a11d7e446875e908f222c43348459116213a2e1c84d0b85210e42385c2908321142e147e79086170a3f2c8410b850d763f3835c8e9b1f941ae40038e9a000a39fc73f000505960c5816482cf062c0b34169831605a20b1c18b02c502de0c880b682d7062c0b5534d8e664d329a1c735268549ee39b927aa68f065c9a7532f832e4d1a990c301265d4b6e0c89320a57b1cc496d529d8a524a7295cc19325794a4616492b8a4df0b2493740d3832e034a066c197019903460cb80d0819f065c0674153832a054a0c3c193030d060e0c981828c971ce432551e98e6247a2369c7370da51ca639987288da31cdc36846cf8e6e1b3a366c7370d991b2e39b86ca836306640d841af833206ba0dac199036906060c98180830b064c0c247278e661c9a392c7330e491c8e39987228e431ccc39047058e6a1c121f6c19707d94a2e18b928a8f7b220c3de47e986ba170c94887e8a6eb052409b47a58f4a1eba920d241034d1f7e3ef835c8fd70d743f587e8a6e705b4054535788a20eaa900c0bb014d08c60269356845b08b41b18230913f010490047c9913e1f229b8d1f10f4d4dbe06a81308d3f03cc34f80f4a42f485c6d7476b907e1daa9b6c4d907414dae357868c906b205c4308834a6d3153c200487790ae21da918d231037d1e9644587a5034d4d9e8f687eea6cb100c3094d3d9b3a36bc1498d3ca6c706fc3a4c0030e921eda9b0c045258d4d7e269935aa6bb05b407d535b87421fee00187fb111a1cfa9acc02d01514d5e0b680aea6ab48e40df520182ae1da604a800324021da29a9c18d057a0412405c10507861e2e405878aa6a3008c11f805b25c54d3e12980cea69b1674394534b8b4614021f6c47f04b603421f5c3eb0bae0fb29a4c4750ade178231bc7310c6d4d1e23e80cea68b08ec31a53438cea15dc38253418e6a)) (q (ReplayFast.packedGroup 6 0x4922abec4bb072d53f600694fcaaf7127406f55798b561c929cec4a7273953161e48394a92711b432b94930cae4f4ca628498aaef12cc2728494aadb166c1ff554d832e065401c956d07e601f4aa6956d0072065c0c9837706ca55d622595728e831d0440f55738456029aa32c37303260d94079946501e955c63878624aadb065c01c8193015255b2ab7c197006155b62ee954caad7120c07084d30546140cab4c92b190723a407189a2974b064c6418ba501c62b62ab3c4d52429559626480f4aa9b00fcaa655638506036aab0c4d305264852aafc197032602a2aaec19703261114054555b875a00c29b4c00126d2098aaacc6b70cf1555e08087918f0a4c4a1a4c34906961e4498b55558b2e0cc40b45553860e1be2aa8d3f104c9553e21480a8aa9b010c679552f87821abc1c5952f0bed552e10a81b4aa930f5c1d35547805e00d423e9346aa8b29040718a24aa870b0c0d95541806a00bc292847d06f554fe1d9839ca61b0d042d5861f0e51142e160852102064c3405b45078a16171c283553d8a4a1402a9dc087065a05aaa9cc2c10d6154de2d58186aa6b14a429183a8aa67084c10782f0a4431224910838aaa630cfc2d186a10e514d0e18a9342aa5f1fd4429552d809e11141fe552baa0a50143255529aa0a192c23f8032aa4f112c1fe552580e6035aa91c4d3091154862cd8454aa3f0524098551d868a16ac0c2551b893a0372a8cc65f2049545e1d98388aa2b16743718724a89f0d0ca275513867e1c92a88c39707fe0e4c294859b0ada11bc1bd550f874e0eac99cc599267154363f986f8aa1706d416481b0aa1309e40efc1df0365541e059802aa99b013c1fe94cd0c29541623d864aaa07458c1da9156aa031a9435585270da553fe2d38726a9fb0ed41c4544f8b4e513aa7dc2c901b953e616580dca99f1abca6785f6a9ef166c2d0849aa9eb0ecc1c554f38b3a1c92a78c54d27a553be29180dca673149499c54b9a9725132a76c41707920deaa75c33d01e216940c354e98b5216ac31654e784a20c2c17854dfa9be0e32a72c0530431491e92384c6a9c7209c24454e18086000aa6fd22109155376269922ca9b70ba409853d7838e06ec9eb87aea9b3065406c54d7832e00baa6ac3150c164d0c1cb54d38c2a185c18a857b8af61c12a68c4710c42093c32554cf9002214aa66c4770c95532e25d8397072a125c24c83df0b324ce2a64c5a50301531e07783a10eff1dfc40154c58a46530e2d0837aa9831c3c35154bf8a9a0ffa97fd2ff0c4952f602783fea9774faca5cc6950bc952de34d93eaa96b149c36854b38a46123c28254b189ee195424b4837859a20da0eac7c30fd60a340ea54af863e0abc3f054ad8ad652ae44886f6a9530aec32f86b0a94f168c19f86a10e49529620c83fca947096c06954a1839a17dc39c81bca93f149407b414f829e035aa4ec4ff07551e463c88100a93715349f25499884e0e4aa4bc63b292a0d0c31254958c7618a2a49c56f0aea12629dac63b0c2d341e80f84a720350d9e1b38d06a7370d9c9cd538d86ce4e329a4c367276915161b3854485c70d9c171533986ce4d22954c36726712e561b38b94a5370d9c94d484b86ce212a2f0c36725510dee1b385e085e30d9c1bd42ef85de0d7c178549180a20b9aa47c42908015236201842907f92d3e5a78baa964f0434593548b807648eaa44c6690916521e90e886ca90b484c13152d180264b441c5548388520e72a40c1c1036551fe198870aa667129c9994a7595da038c53a4a6f95c60394537547d96722e7c0858c9496bf15440994b5b95c22d7c0888b5aa8f704ac17354798bc61b9409786e6a8ef02ec0185475913251ce3cb8142a8e30b0429086b30c6e217c442546f839a06eaa36c23b08d651ae31b9323016d51a626c82992651519e149826085570aac9bc5373809a4dcaa32c4ff05492d3e653810b169d518e3b38092a8c3131c06e47778eee0f0aa2fc01307115176253838aa8b71f3c130540fa3ee0fa2966c403255b14c41fd523d8086024a912c04f015d485e009923c9bf301442a783fe9bef05240994df397122dc40738a809bc312f424b4dbb80464b8a6d7c68124a9367614a93549afb004c1c64b7b839206ea39cc74f10a91cce0e0940e86f34b3431a436fa72a0e821b3c36f0e721ccc1bc836716f608aa685c05124c92dee312844b04511cd60e083e886eb492410c436f86ea1ce439a85e50c2610841b74ab7808248ea3f9c8910fcd1cde95e932325b519fe55b80e516f5174e3db87f50711019e01d806687d3004c0d34375a55a1cd439c86130c2a48946dd84211a1600441f48daf040a100c1ba83671b3a37dc15285d31bc2195c6fc45d39b761cdc39a85d3093a129c6f9867f0502099c6be45d3890636ec1c687f31bf2486c32785d29b3b194c6fc4d7da6ea35f269ec3f5000d0fa695683e91b3a0a1439b8733242e34f427f86a8a8b349fc38554578e9206f29e5c00924754b3642f88a486df1ce439a837906de066496653658ee24c263c281049bd74c241ae4dd389924f2a2eec04b08420ff21f4c3e91ba5176640b88a487d3489439c87370e6a17742ec837906de180430a86130c060fa421081e30431374e9129365255a1ce439a8613084236ec6e98deb1a1651561d9803f00224f3aa29c3b30712514696e839ca6cb) (q (ReplayFast.packedGroup 6 0x26e405685db0326065495d8c8f0cda15a42b2947d19360e3c26388938cae1792336c19714ae2afc6bf8c112576323c02d823f0cb604240c98b8b015a176c0c4933125fa1e4c3cb80210f0a2f1c080883702b22c4c397835c8693065c52b8d7f1822016c11f8abf03262e2c056856b0cda2c4c29082c1112605641a4466d8cb6065c52b8d7f182208fc3368ca30e5a042455f80ad0bb60dcc0c486d32ba221442fc8bc7191e0af4ae7835c9aff196c084819714ae2afc0c98b8b015a176c1b981a5169e1cb42b5813d06aa090c1238bc7194621443078b13192a1484232805d262e4a3c3c9815b0f2b1e14080413d834a2d3c2b5819714ae19b4651860f192a119402e813d032e295c0d28b4f0cda328c3078c9502121e540a3466d8ad61cb4084819714ae2afc0c98b8b137202b42ed837303120654aea846b16261b4cae885e7257a218c432885f0eea1fac91982b3178e1d2c41b95c3191e2bdc28f859710850696084819714ae18343088ca3192a01742b481a50f2a4c5a0d2c19714ae11ac09ec80f081904260568193171604240cb8a57157e0d441a98303027a0bfc1838c11189e329c3068ca30cda00840d28bc70cb649ba336c19714ae11ac55f85db01724b8c3ba851b0a42218c64d8b130c6e179cacc41a59822313c0cb8a57157e26e40108017178e48ec0d687ab034a17943368d7eabe31be423287f2a49b091c235924cabcf06540cb8a33164202b411f8247161218345a555e38aba1bc296bc46b25ae4af23a8c46500ba1d443f34ba7815a54fcac1865b032606544808ca515ee56ec0c9819515ca0cc42c58b270aba2e9c378553fab06196c0568193032a044408b88f5194a2bdc2c4832516b22bd417d93e58de62e9ea2c888e96b30654add4b4b832606545a5810b174d297e05685db06e61b4454381970bf617e401b8b5919e200840138a5e96b3064c0ca8b0302162d626b0cb291ac148ce01082bd017204f43f54d618bb60dcc368819714ae2afc2fd85f9178e00dc0108cf0994b17341b28b290e492c4e0568b1319492d3e0568193032a2d3a5a6c32524a92c4e0c9819516991d2e0568193032a31ac5b8810d162504d6137874b091102b60c98195026a02b4af48cf69abb012c1ff4d4b89a24e62669c3e70061174e3058624815b064c0ca81351a9657c4ac18d61032e0ddc1b285d31aba02b46aa95930832013c1fd83931a2a08a421483ad0442334c98c802f2466355a669cd5d1a960dcc0cb837719a607c40e695e7148902b600893e52bea100c1c687ef23e247b46af80ad080210a4221953f1aad02b60cb83f5015a06ec0e081cd2bc557d61fd84292bea0e2c3f791f1073a57de6af84431aad57d60cb83ad078200c466945d38326065409a95f12bea355400885d2a7cb0dcc1b6837706ca127425393e51ab5174e0c98195026a57c4afa8d552b060ddc1b295f70806357c31d85d3292a100402782288ba7352c2ed837306ee0d942258d150452189c110870f0d9e180c30081c1075a174c0dd55f78326065409a95f106ee0d941ff94bd000a08a4af98d5eabeb17342ef837706ca564c20c8005009e0fec1c98229079657cc22a40ad832e064c10d8221015957ce31d85e52bde1b5430955f18326065409a8d62abdf18ec31355ed8caa13cc24d55eb889610025a8c2470c6905165a88144a5b3091c23592d8abd3012c21083feabcf012c0278cf701663452af2c1e30361578e0178cd2abc31adc3014d9d89a2367295ac2c10a424ad2056c0ad1a2951cea39835cabbf4c2442055dda9561f9aadac7292b6a1c9aaedc195032629a447a85150a422bb4acf8af2abb34b3c082547f8b2e51fa9c3d3870d6905860b0846b048e1fa41ae813f0eea1e2496d8157020105861238160abab091c29082c1060e57540b0c16102b6555aaebc78902015756183856b08d6091c29082c10fd2056495255d38ad62182ae8c9b903262e2c0ca833106522bdcae18c6aab9f1e2428f95bcab9b15ac37c55cb8bb6064c15e82b916b22dbc3398836ab7f176c1b981931152226c92a86810d9e196c33795beab3f176c2e6837306ca1a5cacf86ceab93570c57b55b9857a56e2ae3c1930216065c52182f90bb60dcc9a086d127d656a45d585e70cb61be444b95c590be4af2ae1c5db0b9a0d9434c959f27d557061bb8365045556fe37c8baaab7b008c08255bb8ce219bc06d55b98042090c6f555b7802a0fbaadac6530dd556ce3398b4085371f7c3ec829aab632104419c83309b556be0cb81931476091c5c655ad832606545c7810d16492c9e0c98195164d56ae0cb8193147611ac22f8b8d0c3a2e125d4c193032a29c40868a80969b2d340858ba8ab53042c2b58baa950f064c0ca8a87021629da9dec7550e992e4607182b3277a05aa593cb271721569ea9a837a9b63082c0d34d958b32140a672c18d032200fc0324cd99b2a33940e48cd89b2b071c0e88d949b0336c41378d80ab4b146432e86b0ab470494ad0c57302a5567e94f8724ab3b03c42d28182ab3700d40685599859619cc369559784a6034aacac0410005564e20c83feab230114001558f875211bc1d5558da68e11cc315c47f0c55562e18c958984920862ac3c6530dd956161ff846d0801560e32786fb0dd521361e081d126f617d442687a6ab0311c432554d58c2e535430d557f8ca2) (ReplayFast.packedGroup 6 0x188c117415b832a04240c98aef032e28cc09e80ad02be051c590832314ee24340c4802100462c0c598815b16261cbc16087df24fe0de43858bc6827b06540848b21015a0b5c0ca810914ee051c0cb8a33027a008458180231662056c58982c10e5e2c840c98aef064624340c4835d0fbe1e8493f8379271206540848b2103262bbc1918a77015a0dcc0c4836515ee561c2cb816b172203841a44379832a0424590819315de0c8c48680ad06da17543828ca515ee165c385415b832a176cadd8836827b051c09e819502122c840c98aef0646065c51985db06e6062405b877502b60de458986cf02c24d04ac18b1119920bd41ae4379832a065c0848a33027a064c5778a7706e60d9428580e101c60d261538b1682b706540cb8109146604f405b876d24fe1dd4590819315de0c8c53b80ad0d020d24589850b01c603940ad8b17168e49543508af68693051c0ca81091642064c5778323121a06240b0834906ba0bd4588813f0d2217921a4c1950212243405681930e562f1c6644161832a042453b890d05660ae458b8b112b8604fa0a3c13d032a042459080ad03262bbc0898323032e28cc5a781470b5a159c2b1947d1682058457b86e9069216f405b876d06f249fc6d745bd832a29dc0cb8a330046005c59893cf0b6f0e3c6e14379832a04245908b4f05f61cb40c98aef064629dc2ed837303121dbc3ba889106ba1bcc160865b0d9e2c4a1a4c193032a0424577819714660ddc1b28085010e2c341178109032a064c57781971466022459e8087161a02b40b08af7027a2c84310947f06f22d2a0b0c1950326042457781971466058459e8349010e2c3431195c0869304240ca8161167a2d3c0a385631682064c056856728fa16b459082fb0e5a04f4577832314ee065c519890d03122e4458b95c316260b043a6835d0eaa1e8405b816b002a008c0728b31168e0e8c94e4161832a04245a781470ac62d040c980ad0ace51f42d68b2105f61cb409e8aef064629dc0cb8a33121a06240448b91162e570c58982c10e9a1d5440b80b7002a008c598929d073210ba0a3cb4f032a042459082fb0e5a04f40c98aef064629dc48680ad0bb60dcc0c486f7111e226444d927f0fd60acc16082b9162e2c4c58895c315ee165c92a88490d02146cad986ce827b06540848b2103262bbc1918a77032e28cc48680ad0bb606242df85b908ca11aca3e8b4b0c1e182c5a78b0b0dee226c3f582bd05660b045818b17162617eca5c4109815a04240a3816105ba04f20b0c197032602b4084810b14860654398872d16962eac305860d173e020c02e8cc4828f065c0c980ad0212042c52182471696065411f8b5b0c1e2e7c30695a9169e0be443088990f2e051a09ec193015a0424085892d05f22a1c0c48195027a16bc2db85150a36148428f8ba317422c4c5cd959f2b962bdc3f595be827b064c0568109021624b45438195027a0acc16082b916f22c4c5b795c315ee04fc5a795a90dd2218444c888f24fe05842c78ba30d36297cae38b4a82c3065c0c980ad0212042c5218189109211ac92a8b4b0d02297a09fc5db06da17549a086712b0e1c1209ec197032602b4084810b14860be454385db031206542ef874d0fd61f841ae885f113649443c495cf173604f409f87e92b5215a42b2947d020a2e843058015071e2d2c1f885e7249904fe056810905f216b431a8b4b027e065c0c980ad0212042c52181950c1a4cc45ad413f8dee2d3a09ec197032602b4084810b14860be40ca846508d651f45a5860b295a2d3a084c0ad06e6065c0c98189032a0d944dc8b8b157e295c08483490b7a19b4589872f0a4204f4ac18ca515ee0cc42cb816119461d5c2f3813f1932534461b8b290472021c5c882a50e9504fe0c480ad03262e2c0cb8a57157e19b4589872f0a4216f40848195027a26e4ac18ca515ee0cc40b08ca30b2e0d2422f8089027e08fc608860d169e15aca86413f8e9a1fa43aa813f016904f655f866d1626148439785bd0212065c52b8193171626e40568189032a0db42ea813d194657540b08ca706621c145e3d38915ed04f60c98b8b137202b42e6819506ca04f4198832d15ee30dc30f81a58e4e49c4394413d957e19b458985210e5e16f41a48109032e295c0c481950bbe0ddc3ab85e70c9606943f5813d1136304402d8d0d0106182cae68b4e834b2afc3368b130a421cbc1a48109032e295c0c98b8b015a06240ca823f0472304461b81a50c1e187c5a78c9515ee15ac37c84650b2e1fca3abc72f24ea1ad465388890c1a1fac11f8c108cdb16f41a48109032e295c55f80ad0bb60dcc0c495d10cda331c36985e7249a328c42885f9178e00dc0108cea8cdb02b4ae885bd069204240cb8a57157e064c5c589b903120654ac18ca515ee1cac3368ca3048e05843f585b70a36226c64d86f90cde329a336c9b92b0635822dec3490212065c52b8abf03262e2c4dc80ad031206541ab82b305820ae43a58b13189e570c57b85970b7a19c43398b4f193615ac28d86f90eae226402d805d10923044a3e846b0c1e328a2decabf05822c4c159874b1372176ca5d4349957e26e42ed865b06920acc160874b29762c4a1a4c19714ae35fc608823f02122afc0568189069216f42db852126622c4c3cb95d106b90d261b685d50cb60d246538705032e295c6bf8c11157e)))) (q (q (ReplayFast.packedGroup 6 0x2c3c0d68105002a008c0f985fd1631103e0cb8195145e176c2ef823f00be02e4207801500460df458c85fd07e10de61e281950c1e182c58586f7164d057e08480ad027e04340ca815915f2065c517813d17520b04397819308ca117c2348b1b163a2c6430785fd160e057c11f8af70662056a0acc0ad021204f45d482c10a421cbc0868195032e28bc0c48ba90b160f141bc84651636182c593860f16160084121815b0dee056444a85bd8f0a040a1e2c1950aba156c593860b16350de60108243028f051c2e192ed016d056e0cb8195145e06242dc84651636183c3058b0b164e1fac44d86f6827f04f4056810917520b0429081970326065451d8ae50abe056c5aa8021027e0de4232846b17062e340d2c60f16b60c0c02d92fc827f064c0ad8b55027a04240568ba90326065c51d8021032a2b942af8921058214841b685d52bb2226c09f415b832624840cb8a3b015a06542ef837702b656bc11f823916b62d8c3078b8308ca0de40d2861f0c95056e0848193032a2b942af8197147604f40568ba905821484397818902b62bdc2c482d717020d2c1bc846508d6117c5c18b8d170a183c30594d116b62c9c5b183030dee0cbca174379815a04240c9819515ee1624572855f027a2ea4290872f0bb617341b9818906da17541b288491132218459387052b0e1bb432b92a501c20a9c2828df28697064c0cb8a3b0312179c2fe834a85af008c23495de82b704240c9819515ca157c4908197147604f40568ba905821484397818902b60b5c2f381a506974b5c5c641a58b9a0d9431d81a485af064c0cb8a3b0bb606242ef837702c22e34325815f2b56187c5c287e50b862d8c40992cf2bb2022c21995bd002a0e641f78b8082c3062496c415b832624840568109175204f42e683650b62161c2c28b851712056c0af8b8d02c21ca4393869d27121baa0b0c193032e28ec16085210bb6177c2218b5110c62194ae795d92b6e2e020afc5df06ee1874325415b832616145c485b1124217341b285e702b618dc5c6863b0e521a742f2415b83260654572855f12420db42ea885b112204fe4308b2727121c1209ec109015a176c1b98197032606240ca813d021a157c0888a3b12422a045c7815f02b620dc36988511702179c09f8b8d0a3e1cc495e88632b9e212415985892b921d2a0adc109015a04f4086819302222e3c490855f032a196cac18ca516b22bdc5938589060e1be4447927f02b60d34385415b8cb604f40568109022204340c98b8f16b22c9c183855f0df2225c42f888f24fe0654ac18921194a2bdc2c4815f032e28ec2ed837302b60d2c92a86810da2179c2fd813f0c6e2e320adc65b027a02b40848111021a064c5c78b59164e0c1c2af86f91132057c0c98a811242065c51d85db06e6573c5c085ff02b5057e08480ad027a04340c981111502065c51d8b550042057cac194d719e1057e0568109027a04440c9810d171e24842ed83730d9e179434a86930ca637cc07c8d44827f11ac2348b8d0bf22e0209ec109015a176c1b98197032a057c5d3813f0da604f40b08ba9145e0de416b846b08d22c8c2fc8b1885af065c0ca8a2f15f2008412182d7016d0de60cb8195145e2be401082bd03262b941b985db0da6179c042815701122c741bc8b23257a218c3c480fc86f317340cb85df0bf218ec01b845519a213fc1d442d7832e06545178af90042090c15e83730bb61b4c2f387710eea1e144318637164617e458c851f020905861b985db02122e9c36985e7027e1a0405681970326065408b8a2911ea29a40b08adf00420b5c57885f90c7600dc6744351a6ca02da16bc193032a02b4084811714d2065c5148021257a2164431927f05ae576c5a68af685af1e2415e8104827b02b4084815f06e6176c5d386d30bce064c0ca813d106e0d4408b88f505ad0d460cb8193031206545d48a2f15ca2c8c58c81150b161cc4123846b257a147c01188630eea1f7442480b9078a156c2ac8011244d0b5e1b985db02122e9c36985e7015a065c0c98189032a046408b8a2914d22bc45738731048e11ac95e851f0046218c42f87750fba02e41e2801100061fdc0b088430ab64fb20b0c109015a064c0ca85890b0a2bdcacf8aec82bf064c0ca95ad022e2bca09fc1090bb60dcc5d386ce827b04242ed8373032a04f45928ba710a104f608480ad0bb60dcc0c98195022e2bcca9f8850821302b42ed8373032e0654084890d164228cc09e8243048e2c0c5a5813f162621442fd815b96521b4209fc109027a02b40ca8b21032e28cc1238b4b027e090c581835503262bbc53b83650a42056c08180e101c620fc58b415b821204f4af38b4f032a065c519823f161202b459082471696183c59c856706a652ac3c1414782ae057c9828102827f06540cb8a3304862c0c53b837306ee00540118b310bfa07c209ec193032a04245778a77032e28cc59080ad028e04f40428157010e02245868b3d05ae056c1a882f5162204fc589852102020654084813d010a064c57781971466021c5868089167a0b5c59080ad15ee057c19194590f01056e0c98195015a04240a3813d010a2bbc0cb8a33010e2c340448b3d05ae2bdc395815f02ae2c841918a770bb60dcc0c4815b06922c4c0b087df262649fc3c2925502061a0428d86cf0cde2d021a4c52105821f8a16bc37706ca) (q (ReplayFast.packedGroup 6 0x3425a7c46d074d2d3618580828f5306a4a2d87a896970d0c39348898eb2222210bc21704220bc25a0d20523fe211c0d4838b0bde199a59ed3830cd12ce638786a496630f4c27483a8964f15b42ba83fe90ef21dc9b54b2588860eaa591c26f28292c862598496963f14c46ae481d903a121a58ec44316371004a8783fc9633012c21b841507f92c5e1d0842927621002589d4510715207640e91ff1af916c61d985b096231534a5f949308012c3e0e48013161e07dc0ff940e961f07245bd87b70f5e48ec90281fb034d2c3690287cb24052c2e1eb83a896131de40764b0784de519a581c1a90cc217da57cc04505be4fc49014af78d7a1a8a57ac7d10a621fd41ff8af3880635f2578c41f06f52bbe2aa80ac95d74ce42004ae788861772572c4432a912b7e2988a86957f134cac894e2950f100c1ff4a778806297e1d693ce94af0e64ab541d585620752521c18f172128ee006952e94671cac9424349831e0d22517c19125b122660c792b490ff0644adc480b831e202a430c72f25a904fe18f813e827b0ac409e485785ea52ba1e3c3c729d921460cc9246906f54441fe47e3815a4e323f0c18f24d10b5e12382d68fb3003c6d8476f858a550a033c00900cd1bd639686f4834b19c40d241098a4204223abc46b16a11d462b5955283df13141ca41ed83de0dc40f6474d8a4254e23a5c59929651bde32992588d3b194ca604695867a5672349c04f2ab919b61a295788b870d14a9b45bf8a4e52da2dcc47f294516de19c95148b63129c2afd40709a24e52257c00d07820e2a232c473019d103e20c8bac86f318ec30143538766517a1a5c36306e20a8a16ec56108190b5e23580b526462d4214ec4d9073d07ce28e85e90d65069618a82cb0e0a173c36941618ae21c120afc2490451056e18786dd0e09051e10a81b0827f0bd4157874c827b0cbc28a80e70d1206dc088c103053a1f643c0410f8b3a1c9a084c2c10d6502b62e68193032a0d940568109021e044408b814715ee04f42d685b10b0e2bac09f8af505f61bdc44b885f2b6a06540cb8193145218745a88af0827f064c0ca80ad028e2bdc084810f022e044447a938906da17546528704827b02b408782dd03260654056813d0212043c088811714d214840cb8a290e5e056c432815f16b60bdc11f813f0b7215742ad8af515d2182c31a8af0827f226c0c98189032a170c37b813f15e9057e0ca8197032628a40c4815f0b8611942358ae90c1e2bc20afc193032a05820adc13d015a042408781110326065408b8a690582065c514872f0312057c5ad815b02c315742ad8af50c222ba20adc0ad032a064c084810f022e062409e872f0222065c5148a690582057c5ad852102b62bd430692d915e1057e17b823f0fd5056e09e80ad0212043c0888193032a045c53482c10a42065c514872f03120bec37b87eb1132091c11f884915e22d6c232860f15d1051e09e80ad0212043c0888193032a045c53482c10a42065c514872f03121624192814715ea157417d86f71132226c42487eb08ca11ac11f8ae915e2183c5ad4147821e0c940848589027a02b40888193032a045c53482c1032e28a43978189028e156c574860b0c222bc45ad824705ee500a0a3c0ad0212043c0888117027e0c942c4813d0326065453485210e5e06249a8413f832a065c0c98a2908ca11ac574860b15e1043e09e872f021202b40cb8193031206545d48521058204fcac18147021a157c51d8921194a2bdc2c482d70212064c0ca80ad027e560c0a3810d1242329457b8589032e28ec2af813d1752148439781890ea204240568147021a064c0ca813f2b0624846528af70b12065c51d810f0abe196c09e8ba9058214843978b8302b606940c98197147606245c6846b2bbd056e0c98b831702065c51d85210e5e176c2ef80150042005c5aa923b279e0d2c0af83f110fe0e3c41584af170d051e09f9583015a04245d48197032606545178ae5022a051c01180171632056c2ad855916364f3c2db8b1e82b704240568193032a2b940cb8a2f1752051c00b81152476008c010813f2b0624046528af70662162c32d813d05821484397818902b6057c443888910921fac232846b16362c8c307860b1615057e42982c10a421cbc0c486b525b217d20adc195032e28bc05681091752051c0118b1900422be41238b230bfa057a0a3c193032a02b409f95831202329457b810915ca162c0cb8a2f0cb604f45d482c10a421cbc0c4816103e62c8c0a38353047e2c1c307860d163657c45934147832a06245d48197145e064c572858b03e62c8c198815b028d07ce123846b028d0586056813f2b060424299932d1bc905661c695910fed04fe0ca8109015a04fc086811517520db42ea81610aba156c2ac8533164e2c7c3828379015a042409f810d032a065c5178159164611ac123813d17520b0429081f302ae040c3c383c590be18d21bcc195163624040cb8a2f0046005c58c93cf0bca0e3c32b8db683e7065c0ca8a2f08d6091c9704161832e065408480ad027e043451781591646162c09e8ba90a421cbc0b0415f86e60ddc00a81f082b3065408480ad027e04342c5813d175214843978189078a056457c815f0b86210c42492ed259e203c44c81f3160e103c1bc8b1a83e70f140cb8195145e2ea4160852106e60ddc3068b2710ae) (ReplayFast.packedGroup 6 0x110c24484c9075537763e9826505263e8473c800d2b29107e8a78eb5001a57ea1c3d1c7094e44cc16f82931bba59041328f3f0fa22c6402587f5243a122c29883ff0802100c20f8447070e0e346be837b075a003487686bd0c0e078c74e5641802200f4aa1503da1d2004c81e563b809e1114623963aac7f452cafd801100263d4c881963d80964992b1dc445075558e60278aeaaab31934aac5637a25e54b47ce56358df6186ab19c295277558c631d8600ac5f1bec30a562d8766501cb15c7ff10061f3ca05c74f28152e862688ba0a87747c48f6839d287606eab14c4010dc21892b13c4a7272d58961b182e6a443004c91055c1840a186a942c293037e07f41324b09820a2c223a0c4d3052e0b6c1c19617245632643e887ff28361a3e921811701dd0b6e26982972be2044c08c8115250a506a089c4d302261232076c7412a46207c439877909a656e414b82db0d1e1a3407685932b821c2ab11c0452be1588616f95b8aacf44c416f84d5052e559cade85311f2a57ac89654819e7a051c8754ba19742122440f882723da1f4ca0a826704be52025d0c4d117424822b0fc5230d4d03ae0c5818f01d550368638e77281a450ab0ec4d10911586e2259494a91f523c9ad56198502503474e56179002487464c83832a454d960089364ac2b05ec05456138c9a1adc33b503da07a5846afd912eaacf0a5cab3560f83c6051ab06c6fb0c25582e12b80d0ac130d8c9a6560788fa0fc2b02c63b0c09573610081ff0f61077e33c81df2b9950ee0e0943aac07552c0a3920d84ce07049065601802657eaaffc2c5054957f61a28728abf7011416f9542abf33e2c16f94aeabeb00d4018825703d557c626a82970e8a4b1c92187cf01de045ca0d55e7a7e2506aaefc4072609567e37d959f2b05573e16f95ceabb71bec33e55d9a9920604aeac4410755574636d861aab9f0a54a5755c185825702ae6c52b0da156fe26a8489052656fa9fcc5710c252bbe25393f8905f20bc26e42eb86ca17541b682eb15dd572e95986b0ab93168c39355c7852e55e2ae1c293052e44eaa1ac531286956f602081572b7a1d1208fc04102ae047c3a254aba9561a8aae0c105259e22a2adfc81f104e47b43e981bd0e66505296bc01125ad56f692180eeab77129c9a24cc7801a331aadcc4d51742506aadbc5ff24f556d692a95b382d61d663ac88a8ab5f1adc33d55adab2252daad5cc47075556a635b86a2a90352040de54a38d4e1a8ca5183aaab3f1b94acec3390e51566616594b4aaf33fcc1499080aad700447a4536385264d8aab1c3430c4653faaaecb1d0baa0db40ca83730bb6131cab1555385264e4aaa8c13b0235550e1499550913f088444f48078d66201c1e1553f80262be2a9cc40328bd54de227843d06f554be27c844f075554562a995e89683129c009826f1681544627c844d075554362a983fea9fb07e40d554f584ce04ec06d4b4196821ceaa76c7b70379538ea7094b6a9af30dc2a3853f191d047e3c7811ea68b135414b934526d530de2008c3707fd530e1ea83a8a98308a431454bb867608a2a5cc5312bd149e693c848a95bf2b7c1c64aeb8d262baaa5bc8270fee4fe69fc838aa96735f456fcadf09154aee16f92baa95f08843d854ab8d4e528e19f94fea90b0f4c27383a895d754b422283a715d60eaaa3ec33703054cce2699332a8cf204c218545ba50a09923e4c0ef022e0992111c7c904454c3e084930f020551461d98c98a81f220408447fb8ff632629f6c03f008a3b9a95ac15725694efe007803f041647d29d8c5a903054e561d68034a71b1c3c376538983921f623d2c1c90f4a2dea9c1c4a72a454d9601e8002a45332649149522a683055c077533189a6129c9ca8c9888cb095c23252fd805e4cbc01a52ed807e48ea903d20704c54b86967889aa5bb075c3e18864a5b3129ca7a52d7807a48ea926cb07241e493296ad20f04c102463b38090a5a30a4c9dd52bb84424b1295ac4d901dd4a962a98400a3f70ed48fd43538766200c3fb839d291a0d4a94ed09905be457a926c1c924994a3e16f9560a427484c2465285a77e1f3293ac4290e8149be0588092a4d31c3c3135259838250b2926c293037948562989214a48f200c4138b16a46713ac34e522b89a648ac64c51fba8a253f26f9c3b31cbd36c60e0802e9aff43440e690b8960707445814113903e48543bc811301dd326e1da84a7193535861da839c9a8b0ed474f4d0d876a2c4a678c24d05e133a610d91fa9993134c1d0474189a61d04a914cc78e7a12ba662c6ef0dc9329e1a08182994b10041fe85310806537a651c8232a45326e1c592dd1933134c1cf45cb85e2172c2ed8502992b052406c4c8f809610541bd843507f9313e2648b0a988f10041fe85990ade155261bc441082930461418bc7862603625d6c13b02392eae3b087aa97530c241414b4180262d025d3d52305be52125d1c15101b12e869098488973f0ed49684b9b876a4f3a578c33305e1105620a8af097230f440184b8f86c2061a5c6c4012b0a530a5c5c70f0dc92e261a0862c970f0e6c7b04b6b988e2dac0728aa2970b167c0c04b83808a2db616f93f104c529fe53f8b6d01c62ab25c0c63f0c4929fe07480e714fd2de603e831700fd2dbe1a0818696c7054406f4b5b9f562d661378fde96ab065406b4b51849a))) (q (ReplayFast.packedGroup 6 0x3b2a3bccf1105260b7c1328f4b0f9a1de4592804f09924d0476442d585b6004c58b801119d2012cb1c82d505264aecafc8d17163933a677c92bb2c723af2638c1b5241a06c258bc2db002600440008c71162e3c3485e819923e63e540ab82df265644bc25394b924f12c5e16d8011002633a40278b1699d30b6c0088013001a33a458bd2bb162d33a69328eff1cb6439c16f844b19d24b12638c2db002634f40278c709a7b44cc95d8fca98e349948764b179d8a3e143e08f9495d70c2c1734ae58df61b9256fc3ad2a711a3e1e081d12a0d0b6e16d95fb0d1e0114af88adf1f3e4524aca82df104e0e1cb214adf808a1a4c0278b1d2be24522347d5fb05b644c426a82972b7a34f216dd5fb15ca2b7c16d927115d63e84aca882722962ca4347964295d7013c93290c885b7066416d4ae595be57ec85e819924e22b921c3c0410e8a1f3c24e8157070d2b7e56f8b1724e2001457595fb16820114575800505be3e6c0ab9595247e377409d87729683110c3878b1d0c5a0d941bb8228962f2b7cafd80ed225601145a0912f05be194c37d912d0e1e2c5c3728f950a62047a58bd271000a3634329844b08020ff4ab885470a7e11dc1bd86b909821bec33b4adf89062b7c57295fb05be2c5c7d0811f0a62452c2218b29174f00142004b17820e58ea56fcaf915bd1f06149960285b70014afd82d59aca2c748614159808a48ec3e891fc822b10a41fd40ed8bce056408c811505b603b400685e702320b540f18e770e825882076c00d0026431c3a080ed076248a216dc1150bce056408c82db008a2afc16f923b093a129c3e8914d04c6454413387bb8c9e576a08cc11902250b560d9826705be1f0208ac159022a0b543dd8b0983322ca23ddc64d0bce046400982df0f761274ad782670f83098cb0b87d08f771adc326839901c2120ca91882721921f4c1328263050a099c35386a50cf61c44260850285ab179c0ac81150232003400982d51caa06649388e7885ab179c0ac811502320b540cc81e324e206cc1338ba70d1f129c8a742d5802600448628ef9094e4e0c16f804b1042209c3c687d304ca098c16a815502ae3dfc05d927501510b56000826704be554406b4119801a004c26982932c2e1edc3e881bf037a0994130823705aa0adc0ec87c10f761e243ea827727064cc440f83b1161104560ac8b170c9a011455f82df247612743e893812b5d044e26982930d1e044c08c811528b51a3e14984d30e8a4b1c3479542963f099c06e4b1782b22c5c2538abe962f01140018803104e134c651849d083e57ec7ce82df02ae48fc57ac13b01b1107e0278b16870f48fca7a8262870b129c00194b682b30e1c07082a902b22bd40088013001a107c58f8297070a041c0708c710c9e4cac2f28aeb2bb2398c7bf4c71a192313eb1e8f18870b0a5c0098011020e03841c2929f26562bacaec891f02ae57e45738ebc870b041c17782df0906041cb1d8297001a56e43d88999070a0e0c1108c711c5d2c7e00680130bce2c7ca068281218d2c7e00680130022313c58f849d0502037220fc0e10552120c2838e1109aa0a5c4d1929f083d2bd60ac838715ea588cafd8d9f22a24a7c0028b1d2291398e0ab891e9b0747dc9bc4af5870e2bd414b84d52b7a57ec69ed567009e3e52572d5fb226505661c38ae5094e34f40ac801100260034b1084a7189e431cb1e8f16989f0a4c16f82650fa24874b218489189e3aba58fcd831e0a012c58e910082b334f45728387094e588425395fb008a0b7c0ac84032a5a3e7c0ab8e6324f22c7c78b4e63a6ca52da69ecae5094e0e1c69e801100260034b108e11a1d63a6c0f194809a7b2b9425383872c422bd6afd913095cb0e1c79d90e915ea003400880e1055240f457281991a7a4b9c78a4d3d83320a5c00680112b7e0e141c18c712c063842638d54907ae34f46384ae59cc62b9487f50e980262bd6b118af49e770e1c07082a90906141c8e2912f09aa0a5c4d1943521d2584400896031e7550d614b84d5002657c4ade803d1f8e47cc79d503da20a58f47aa4af5abf6453256fd5fb229d107eb0c90ec870f107c1c347e3904e1fdc56f441f883e49c4a4287e3286a40f4002819915ea56b42218b1d002252262ee8cf8a86b194c00995ad093a56bc1338b828fc71f8c57a80050332120c1be955c95eb00140cc8af5002235eca6b8f0295eb57ec86147e3800a0664241837d00261f8c253955d2bf6451a3f1c013296e52cc3f14aeb800a2baa3f1d5952bf605642019636883f194c08380e10906107c35b929f000a2bd4387869d0d4a0d2c3f185231b2a140c22384008fc7194c35b870f0d4a0a1434e84c92b5e584c13383150586098493187e3286a1f4257ac41f2656439c20f8af5207b127437d961295eb107c07084830d6e194c37d96132ab2099c57a82850d4a1a9c38885230a052bd6009826126ea1f4410287f515e6186a20fc41f0e1e194c07092710332001481e84a701c240f457a90bd05260b7cb2082651dfe1f4490e94b909152bd61378af505a21bb437385310dde5222ad5c5a10d5552ce16f8af584de487c57a92029bbb209c3fb94b2883f49c40cc91bf2a7e439a1c3d63f020e120c1c38b290332001420f84432b55107e876960122650e1e1c384432a923774253841e9bbb120c083963b2c86209c16f8ddcac87) (q (ReplayFast.packedGroup 6 0x2843f3412187360f0a075c39b0865028641d8538808f011c050818d031e062c534833d11a20644508800701d629ac129806d019e1724028818481d7063c0c6804711a2062c53480a1000e064450880eb08fa0484067836b049a29b40fa8a71025a498a090c18d031e011c46892e681d7063c0c6804711a2062c53480a1000e0644508803504ae4ac453681f514e24ae42e4804b019d02860c6818f008e0644508818b14d2025c4688006808f03ac19e804701420c4c0c482c305e2049c0608a17024233c412994d70bc1285e0c285c502a5049e0758313031e0644a6b833d03120b0c1788de70e8e049a063c1210309028602380eb067a28746a180a116d605b415140a19a86031c075818f03220c3450b88ab024e02840034a17818e285c0754d43818e011c075833d031e06446a1836b061a52ec09380cf0b9206140908a809a8703ac50e80c7008e0cf40c781891a862dac1788121025229ec1268de7849600ba50ec0c7008e03ac1b882c525fa28746a1c12329e928760178a178136025c2f0c18f1501049e50b8a1503ea2872063c04701d60cf40c483170e8e0dc43b78218808f063c0c880c70176011c4558006818f03ac19e8189024e01cc06380750bc20bc4545c31b0c351786075812729ae01ac039818f0252001c95185e0950304a453dc0070bc3235c0fa88d88253237c0034127831e064445592e681d703ac0a4928c81d706440c5818f14264a34ab3812714f6094c075939515064e4499740eb831e062cab3876f0322284c0938a7b04a6062418b82f1067e178467888d3251a070401681e302522a0c07592c1054203d4962958d296a2a2454585e91bcd03ae14282a92b0e36840758d42824f062c0c788d3251a56bc0938a812b5a541aad7c2052ace1dbc0c8818b031e284c469928d031206bc1898cf114fa07d40938a80aacf4a340a59566ab5b56b49585567a51a062c0c788d3024e4a340c5818f2ace569c53d81911426234c0c48a8103ea29f467882c5272a2a0c99795ad82524b22ad3c3170431559e0c8818b031e284c129824d14f629f40fa8a81251a062c0c788d3024d557619982a299e30cec678555984a60862aa8c929000d52e64918006a51b52e40c5818f251952e602794b8aa73248400354b9831e06440c58a1329720c5c03993470ba2054aa5cc1910316063c5098a7b29722a040fa8a7d067654b61268228aa1b0c34173534780e64d1aa83c1f514f953d6a2280dca6f301d49bc52c588fe4b12a76d48b29d91d1e18b82f104a21d1aa6bc12329730c34931474784a600ba075c74701d54e9e196816895e30b0c57842d390e647b48f884d1052a4e9ca0341cba7d201149f840ed8442010c00480b324761d0c07687b70f8e496c9dd81bb040648f40478287051a072c16f82d30b2a0d743d0816696d7035c06e857902a529fe53f8b6aa9670f6430254898ada16741bd5485ab4e1152906cb272419520683e81572025439e800910109b2439aa2dc5070a0a14941d353b1814e4ec4055534185ea4d02a28c47f0c9550d62bf8152a81b1a1c80253798afa054a9a0c2b70fbd4c7e2d4809d03014b1612d80cea54b0cec12782f0a50b14b436552798c9e19f433b852d05961b4293ac63b247f185c3098319245715dc382520d8a462e328fec56d0a4616641bd50ff88e60e9a6eecddd072943a623d86128b0305442c0503d8c0e180412c92969e971b1c79dc0f701ea3c0e19e82a49cc7561495f8400969f149c2d1869706f62d3c2804df7800a37da708c5a30dd937761cb93390931367e25392209af70b140f44d3d85920b2c3034ce99316263c1cd8990991f0a1407b4b1f862a0a0a111c22303324b9c58f822303321f5c0088001191e4b947754c8fac2e1edc3e89284963f088c0cc92e7163e088c3eb963900220a4c0008199000e014475d93bb1dee1edc995921d1de6129cb214b1f8446066497387d70022000458f80511de12c7e93282238fae004c0088001163e088c26992470e9e1f4c94242238fae004c00880010446323c77f90652a2a43b2647cb1f0886522458e42238fae004c87380010fae00440098f031af641ac0a48223186f54d406c4b1f809601447714b17894e1f8a543c2810365290e01c8ca49467112c6524a2fa67605a23ebc2932b9a03b23e4c32914851de62c78a328447012411147418e6228ba2a4c72d263d150622e8638893f0144a86441f80a24a921c3c2211f150b6e16881388447088c2a48c3685ab0aa44b742898442010c9b14223986e1504647411b963e098208cc549080103b6aa181fd26c5000616a84d305b6066c07683b328a248a491593310ff21ff43ff88030946127c3a0853123fe21143c687c524861f3c9b287c905120a4c147811900020b7c13182670fae06cc08d81c102ae06d42fa85f7040a1ac4101887d0476088a08cc0032a2e00e454340ed85b6499407682d502320b7c025804f1e223e640088387157d0b6e16a804505b60ecca28922b0ff61ffc40185310022004c3e7874f250a57a477c42db85be011416a84d301da0464860801300062afc4018827070e107c7cc42d585b658f416a42db81da0b6c0088b1705aa0664003877919d23c649958f152b7649c478b4ce9962e0b6c16a8199000e013c008829319d24aec76882df2656099476687d1094e4874b214ce9a576) (ReplayFast.packedGroup 6 0x177c34985db032e003c0048d6d19c257946694b7596be2db45ba800f1ada369c6c48cf5852631c25bacd1b16ea355408f82df1b4d2dd62ea94db07e62d7c01d8b6d258e132426983ab1b692da605682d1032a2d5406c8267093a487c6d34b5f945a3402550cb6901c62a82516c4210bab17545168cf51a0128b6688849f06da0d94516853129ad28b65b685d51a22127c6aa8b5f1a36055c248837303260d946d38d151b120a8c1498a2d16e934562ea8b5f1a22127c6aa82df023d2d7e2ea8d1116da013c3498ae1297a52fc6da84290a6253746db45d59a222d7c2ea8011002633d4a7a8cf88bab2db41b683771a5e014c2ea8d1502ae28dc10c94f516be344268acd1116be344424f85d51a5e00ec1b9836d06ee0d946ad8d191a6634542989491015934ce5b684c909a6355c5928d5e9a3300ec5b6836506da0dcc1bb8d5b07fa0ffc2988d1509a657da68ac36506da0dcc1bb92c71ab517566978d11093e2db41b9836d06ee0d9468c8d15009e1a4ca5e803f297e355c29885d51ab534666978d1116da34cc0278d351a3e000468c4d358a9a53c41fd84c9085200f4691844326b63472699cd11032e064c1bb8365297e34cc68f8b5d2ae534ce1fe8d330d26110c6914d3396da34cc2698d1d16ba373a699c3ff0a6234bc01e92c69a5f344467a849f19ee2db41b9836d06ee0d940228d2f19e6013c3498ae1297e340c214935f1a0934be24f84911a5e02b4a4883fe9a5f14c4ac64a37946e065c0c981951a5e2ba402d8a3e9a5f065c0c9819500c6017c51445d589a64b1a176c2ed0ba92d76027952695c3013caaf4a37832e064c0ca8b5d15c2017451b4d2b88524d6a2eac0ad0b9a064c0ca85d52b5e1552516c197032a018402c8a2c9a271244ac68cf29a2335a46888db31b860db41b282e900222db4056954d1a26550c6d14d11832e06549928d109a270b7c6b14cf5832e06549924cd1839a35925b6c49116da354467a4b6d89222db4689804f2abe112c69d4b6d9a560664a6c849d0922065c6998b6d0022002469a8cd109764c646978d391a6e2e8469f8d29a4e256ea5b6c4911a662d5401d82671ad22db46944d69832606540288d69026534ae2488d2b001e2d5401d826723ea12441058d2aab5b003c8fa555b871a56543fb52778326065493b52cb8852223293bc54f23d701440994de5a676058a55cc2df0405284e55c80e51909047e2488d551a36047c69a401f832e064c51e801f1425365e0158d858eba1cea6bcd237037935c6681800f1ae11ee63dc81be9acb1d240dd4bb187c255ba546cd791aca365a522cbb1148a008c5464d79838e07346bc4491892202b40c9819506da0d9417394910265333e667839f26fe0eb41ca8d1a8353004c0d44491892235a62a785532b7512462488d518096065c0ca842100f912462488d51259636ac298819319fe35a46d39365104e55942464d69892233fc6a892cb1b5614c40cb8193032a35a46d4931919be0024ac8882701b203d424e91ea9ad3124467f92771ad237940048d8519bd37962488d511b56065406c8de5093a34642459595104d49de1b68373032a066c5aa927701b13616aad8d8496bf0db41b2854d015a0b9ca488b5eaaeb05ac3d088a728fd37960cb819306ee0d940279575015112462488de52597064c0ca95ac89230db41b280ad05ce064c0ca8de5026603d496584912c0552461b6836529214cde99b87cca5970db41b280ad25961262aecc1950976036290ac4190725379690a95f12bb22d541b9836d1bca0a0a92ec09324ba06ea6f2d24b1bc9556e0cb819301e603d401782850992078caad55d78016071c8fc4b9f894e2e7a9f8d20300164fc2a32d27105d5515e290941185821ac4994d5d7110d4856a328399282256ec0c9960101e60a140ca92151b224ca46719271033200146ba81330016071caa69456a42b064c07980f509920a1432692152c0700142f25601832603ccaf882eb0c9e064c1b6836501ea0b9c35086fb0dcd57e6310822aabe351941cc94118bb617340c99410a42b064c0ca813102660b4490a55db82660b9aa32d4652bb3065406c8b55093a099c0c980f301ea0a1426492faa8cb51946e455bb85d6064c0ca836d06ca0ba4ad7c05102610bae2e682eaa653064c07980f5050a132427f8d911b92065c017803103820eb49944b99832e00bc01883e12ab52dce5cc8c7501ca2dca5ccc0e701c62e62523c4d309b2378a00ecab915661a0c55d4019832e00645238017151d00660cb801d0032286aa50c6af2941556e1b9819706ee07040f8955b265129f607380e914f9536e0c9819502652d7e0c9819506da0d945af94da8f4b08843d255ad81ea123c06c4b8b8ca62e2a6b2c1d1039a3592ac6ccff19ea33dc16f811e9447009c511556788420ddc1b6821903320d9400392e507ee535aa83c221037553d62ed81950baa2d5406c8281098d535e17380aca7d712fc261837aa72b0b349c8c25103e14cbe29580dca5830ecc96f52b98366539c0da528d8a5a4faa941c6d1296a479e29584969bcf0e5c1f34d438a4a479a678c25701a529c61b085f90da22ca43694a6d8a4615dc1bd4a6b867a03dc0c04a69862a1c1250ec5930e56091c9414a1781ee060a3bbc6a70e49178636c866c84eb0abc12f82748313147401285ef0eee02da096c55b024f))))) (q (q (q (ReplayFast.packedGroup 6 0x954a8240ad80224b02030c04f2bd5016603b959680ab06c41c9860f0c09007e10782590361007602681752871005e6b4801680371f44a0d401780aa0164056801f0036355c5b68055032a065c99380610bb612442e68509002e53c46ac801d0e8a0eb490d93a92a4502b602a8195032e4c9c030801f0bb612442e6801b0a12005c5b680ad29e2064c6f18dd709a634ac5704193803e176c24885cd0036142405694f1009e2db402a8195032e4c9c0308017032608bc523954f26b508be00f85db0922173400d8509015a53c40278055032a065c993806116da372426a8dc900aa005c96385312b2502b65b68195003e176c24885cd0036142400b94f1015a375c6f180d9093a2afa056c01f0bb612442e6801b0a1253c45b680ad002e08bc6e484d52b2a209c9c794d8845f007c2ed84910b9a006c28494f116da02b40ab8055032a065c9938061002e064c26c801d2b7a2a1452083ad052e008c0188cde815b2db402a8195032e4c9c030801f0bb612442e6801b0a12005c68e8d2709b21cfc3a2933f23e2486c1d694f11a3e122424e8b6d09b2065c0188cce80c3011451c401d802e2db4523933e80370db41b294d70036173424885db003e15342828b2500aa007436d806107960e4c1f983a480c301542ef83770c96486200ec01b0b9a12442ed801f0a9a1414592869306ca0dcc1538055032e4c642ef8377276e192c05685e503324a5c117801d06ee0dcc0f48b6d00c20bb417580e901ce29e2176c1b7151a336a175cb6d03262a540718b56803b176c1b986d1003a32145e185eb1bd100762ed83730da20d942e68729032600745bf8b7d0d0637d200ec5db06e61b445b680e51426007454785eb1bdd02b65b68193015a19fc5d2406196da064c0308aa0815b2db40c98ba501d2039c544406196da064c53e401b86da0d9400d82ec80b35764175401f80aa576400f4057917206dc45a401f89220dcc1b282a3002e2db41758057003e357c6ef8d9b022636b202bc49106e60db41bb836524e21bdc00285cb0d262d0200fc01f0d26373a00fc37706da2db402a8195032e4c9c00f8d2300ae51940cc8219146e055c6af40578832015200fc36d06ca0b9c0568531002e344a00dd5d900a9005e6a8801700aa006c00f800f00122ec466b401f8036015467c800b1762332a00dc05506e60db41bb83652bb2007c67f8d050036018402a8395093a2db468795bf19f9006e1b2837300aa57641b68377003e34145b683cb1a060eb40ca801b01b1007e00f80552bb2066402b8d0b28c9015e0048ce319be2db424885db0b9a0dcc1b282a70a0a33b426a829700b1007e02a819700330f840f18036802f295c00b801900aa2db424885db0b9a0dcc0cb8193032a0d94aec8a29054e141400f805901ca29bc02b8a1a94530154aec806080b3065c0ca8b1500ae295200fcb6d032e064c0ca80e914ea015caa24019803e340c02a8197263233fc6658b6d09220dcc1bb836519fa0a8c0f882930031007e02a8b6d06e60db41bb83652bb233fc68284d3003e33f41498b98803f34241cc805516da176c2ef8ccb07de0ef41ca801b893a48a200bca5700b2005c02a8395093a2db400d801f19ce57642628ce319be33ac9a28ced00c3492cadd401f80aa576402a8197263212442ed85cd0a0628b402a8197263200dc0308b54803701540cb8ccb2bb24c6451440178326007c00b801b150528a61b2837306da0ddc6828b6d0922176c2e685031a06134c52f405980aa295c0cc8b6d06e60db41bb836515c60164aec8d0509aa34a4687405980aa01641c794d880c306b45b6806109a6364467a8daa80c32db46c68cf51b5101660cb8193032a0184514805915d101860cb819300c2015c51f4ae394ae2bb45718a2c95db295c52f8ae380aa066424885db0b9a5764694850494bf2db4248837303260d9467f82a319fa0a4c5bb4a5780aa2db424885db0b9a0dcc0cb819306da0ddc1b28a5f001e002c6848ccb2bb24c64ab78d050a0635c41d684d319321fe43ff88452486295c52080ef150a0acc6d885f50bee11ac123852125c5295e02a819714be003c0058ccb263235c41b2837306da0ddcaec8d0516da064c2ed85cd14ae4c2c1b2837306da0ddc02a95d91a0a2db46b881930bb6173452b8cf302ae4b9467b4a5f80aa2db424885db0b9a0dcc0cb836d06ee0d9467d800919ae576498c8d750a0635c42698a2d00aa57646ba8b6d03260dcc2ed85cd06ca295c98580552bb235d45b6819306e6176c2e6836514ae345c0ab92e51a8d28b60cb8193032a290402b8aec8ee708846b245d594be0e9a02acd69145a2db42ea842100aa559c3b98013002233e467f8cf519f91dce02a85d5080606543b9922694cb0ecc9e74a2d808a28b451cc03f19ed047e201922680ab015429880ad06da0d9417380550a62064c0ca91ea80ab2d7c02a8db716da12441b98197032606541b292771aaa047c0078d6d1b4e06649858d1b1b120a8c0ab829315c6015c51c411f80aa36dc93b8a651b6a1a4c08f82d11b8615340564a659b8601546db92771aaa00f42a694f1015a1324168811f009e523a02acb5f00a60154241836d06ee53d410c40558baa01541fb8b6880ab17545af84830922176c2e6819703262dd43498db50a06334c0548b6d09a6065c0ca83f3258e2d1c02a8a6499a7) (q (ReplayFast.packedGroup 6 0x39f41d98e809a73540c1de83c122a534de0cc8e57219a0ef48684d33833234cc4ac8999135e06740138e571a6b399414a8e549a6706646998d1f004e097c4ad819d1afd34ce694819d12ae34be12f8d2b9cd207247404d298332399a693c10b1fd9348e49c819d12a9347e49e8027133534762d285009a3724f407389489a33257c1cd89629a2f066468c839b128a345c4af4d19833225244b18d17804e06747184d0f8a0e344c6888d0e9a27344c4d180e31255345607983a70726237447088e311ce23a447288d306fe0e6c074902a9a270394073891e9a2340ac81c83c11c71343e283819916e625044e48d031ff6071c71c4d0d9206242c1cd89069a131b1436382cd005e00d423e94f91a1213141f34d0b813e4a8a684c3c5006a00bc23e82a7000a57542d08d058b321002681d00d202e13448074d0191aa06dc46c4cff92ae01cc47f4be597ca15845ed42d985b2165c16f87598eb2059a67ec5910b2e27f2330c66105761ac2578c00505de0cd457847598eb24952676c5e319d92c862f18b2099f70f141d484e9106d33e629184e5287e060a67bc9a30736266a67aca57072933ce36b861299db14a4292849699d70a94673c2c301b9174e2f185d30dc9338e1e283a9074e168421d82a699c3178c24b85990931337e0cc9005000a0814105807f1dbd336e0e3800b1ac9335e0cc8015004600844c5893b0bfe07b2669c6810d121a0c4c38995058e0a92667c1990bfa07b2665c4851b7212aa64dc47508ee18025d8c0f7033227bc4f488e71342039ca064ba583320fac5cc8ba51cb2396c1d98ba2974b06645cc81cd21760f045d1c9cf0bd627325ccc94d129e17a44a04b958062066447788e111aa17bc72f802511552e461289296971b178c5c692910cf12e363038199119a282c4e88951004a17bc72f4b7f93c60e6c4e74a6b94d606125bec30f05d12d8e336834509ee060a1e2c005164e0f142bf83c501be15f40cc86130c3609545b195a696ef066486c82df20e12d8e1e28b6296eb1874a7f457f8afe037a5aac19904a22d525b6c19916ab0c2c10c49bf85720412218c4590861244e124822a921b254437a88f6878b10741e247039e520b7c77b43c5878a1c0c30d4753937e26f432e89b48e072d542bf80d88b0324241bf89048aaf016c02e895c878b155c38183c48aaf0c445aa819924da0dc45d18218878b0c445aa890d0a620f142c08b68878b0c442e785c503320f1420a8218878b0f143078b55121a244c2e785c5082a09441248253031a178c29884990cb6155c212854913e2281c466898312a21cc4235875313f62dd45b689d10066181401285ed1c192db62e88b6d1a852dd64c188cd000a18a44f280ab01163b2a5b6ca070b9e17142f395e10e6e140404583a313c90f16307857d121a14c432d83110b9e17140cc84152ab2086411983c4921b2db45ba857d0ade24325bac31116aa2e8c5b44b6d96aa2bd25b4c19916d1244e18880530332086412a837105061c0c20e86128ea71614242850f0ea621021e2c90d122622b4487846b2bc60f1444b4b698c262d7e12a821896ab00145934b4f8b0e04b622c812c968f18743724969866e5072426c1990b9e171ca9a884d0a4e149427484e712ce256c46b82a912ae2d1c2e6803104ae2586a7d81ea909b54d4a6285e30332258c1d4852d07aa259c0f688d7126e03744b0949f0d4e255c5a7868701ce17ac8198e43109a40124b0c3a911ae14b44b382c107aa0eaca9a89610a1a171c2eb819905862d5407080f5067a0a943408b5f116600840818789110e56943a689690cb62c7a5afc09d030a2d5e64a80cc96ab178c15482a3067e1a8a5a7c8d70a5a259c4b185e3293e1a9c4ab868701ce413a5a3c19903da24dc2f78027168339c475482951d012c7615f85eb0d652c6e29580da9633091c05b4a5f8976297a58ac3ab2b1e166c153406daa8e01b4017406f81ae01bc18b8b6a962305b407a4af182660c341744aed85262ba60df924501dd2b8e7538e5f04de3a02570c65327192afe2368aa187b20e4a546c5a1072611b41b944b98ca212e452f4a89833257940f192e907af0f5c0194a8586d20b245b54a838a4614020a8c5a9013a11cc98f818528860d7c1b08363067a0cdc06780f7009611cc06780d101c22a0c0039265145a036406e934702a24a6c14185cd0a4e196c0f585e714f729ec0948875137929ee5428a7b03ea21d44b34a8591b221d44c04a8394820ffc03a80d894fb267c00343d187a243fc5c84a7981ae0364133849d25f5297e52f849694eb48e40dd49c393861792537cb190a7e0a9a536c00d1a19005e00b8b4e94bf005c6ee4a57802e4faa52ac01714d9291e00b92a49483005c9064a3f802e398a51cc017171928de00b9488945b005c8fe4a29802e2bc250dc0172571284e00b94848e8f005c3a3484b802e2c6a41bc0172a6d1a4e00b8b10882b005c20a467f802e2c7210bc017042d177e00b950e8bb7005ca9945cd802e55022e5c0172671151600b94928923005ca6543c7802e539a1d2c017078d0dee00b883686cf005c1b34377802e4e6a1b9c01726910db600b854485c7005c1714365802e4aa2178c01717290bb600b92be85d7005c42542a7802e0dea117c01705e1065e0068c9a8327005c220844306f615dc0c9419588320e5a0c9c6130c36) (ReplayFast.packedGroup 6 0x9d434489530e521904314894d27be4a8c23e808511624af4a3388589ab3350c16582cd12762354163893d039e0f142f18199054e16dc6ac8d5b075603dc4a48d1b04ea1a244a9859d0936340c14a8d5fa03a134480f4d5b9a86073c6ac86cb059a0b1c165893b0b6e0f14153858311aa24f42d285a301e6245c4a980e30652356c4a085f90c4a415481182952025356e48b8015075a008c30288b107da0214aba4d59858e0b340e782cb1276350c2db83c5054e160c00a88d5127a0dc434086bf1ab213e434b85a507de254c48b89410656038c01188b101a20214ada4d59878a0a9c2f180050d56355e2ce84008b6f0f1415385e305da56ac2db4d4385964cba35dc3b5077a40ba2dbc8d5127a0f140cc82a705da16a42d0895301e6344c4a485b38d1209d6813900504de41620e7c3c50bc60b34163836906c21b1c35d81cf04ea1c1c2d9893d11aa16dc69d82a70b3616a42d0894b093603cc48b8d1312921a24813904705b2121449f894705d219bc3724d3b88e611bc684c8b10d8b008c4a045b7859a16cc46a8275039e342435d86c7078a0b1c36282a708ae11cc2db846f0a3e2502362c8d5127a16a42d080f31a2625243448e428b6f16cc16688b111aa073c0cc82ad06d20dc4238846d129a091c43f86168b67073c68486bb0d8a1b1c16682cb058e0dc42d9847108da16da66ecd19033222e44cd89a70486147c2f68e5f033a255c43fd4e525c51f5614b82931ced16ce1e282a70b52168407985b311ba234c47480e904ed16ce1e282a70b4216a46898277089a008468f88b907de113c068444d8332113471e4277833209dc5a0844d9c6207247194277833216b413b8ff707e307448084277838e16ca13ac1cf1a121aec36286c7059a0b2c16382ad06c209d4226847308de11c41f882771a32262c4c987d5130d11361e285e3054e0bb42cd85a90b4223cc4d680f30936344c4fe844d07de340c4e980270a960a54721444d8b5224d41b88361089a113c11580d1130a233c0db80870042387213bc361055a0b1c16582cd0d8e1b1435d8d09039e09d42e4847308de11c41f88d1904ee338c39489d3141226b43eac5ed168109de3628d0906c20ab416382cb059a1b1c35d81cf04ea11cc23783f11a32152c2368393087609ac13b89d3135a28dc5a0443b8332399472a8841052a266a1f8c1cf08da11cc22b83f111c509de35d81cf289e11bc236839308e211cc68486c50cb60b1c1568277039e11bc35d86c70a2a147c4e389c9097a4d2a13bcd19020a1e0c3c387d510be09dc21d899b23d2269a21dcd19168228dc0e488bd12e63374193887e84eb0f140cc893d11aa24ec4a9818f05da169ca27872908e611bc21d847108da24e44588941129a0e4c19382390a3e008c4208731168234ac1358dea839f09d436383c50b060a9c00281cf1a6b11d41fe41cf84ea0b1c16686c50d761b1c1e28583054e0d8415682cb0cb634240e7836906e2350c06e84c51aad16de06e866f0c2516d64e2847d118116ce0e6829521f516b66bf81c703a244420e7c5b50b6616b42c180050332237446d88d511ca164c2c388f311d61c942db86d7025223c412f831f05ea152c37c8d7f1136073c3f5427583320b2c1b483711a8609d445588e508be0fc44718d3511ae086403c80d69a6f00944704d3584ea350c47288ab08be0fc447182cd11aa0b2c46d82c711ba342435d86c50d8e178c0cc819d1a7619f493383a711c2009469a8d369a770b2c69943f1859a235416588db058e237432d83f11a6719bc06e43f19156090c0c88199055a0da41b888f10e5a0c042b383f111ae086402986f9112e226c3aa87eb016a0c9c04292a311b10fc620195c084eb09d468486c50d8e0b2c06e84c50cde0fc423a90e88a9706642a5427583de09d2697c023116134ae73d83b31cf9345e6a38841146e34ec7384a37839239ac1d98e6c9083396c6f98e588a9734ac72b4275874e063c6a18d090d761b14363865b03320b3416582c7055a0da41b8836101ba035c25e866f1aae09d468c854b1336262c4e289d1117a1cb422f8243108226bc17381490246086407985071a2d210669782728a9734641e282a701ae03741d385e30a3e351c420854b02a6014c51b86eb1a6622ec4d9845f262934ce73c82df1a5207247284a37878a0a9c2f18a2d146e167c07b8d130dce39122a5c5e30332052410c8d330a961baa420c2e7083e0ba213ac18f127a24ec4a2894112a222c428f845b0e5a0c0401181050f061e143ea884104ea157449f947b1295355e06e84bd074e196c0cc84570b92140407b8d170bba08626aac94512820e6c4a44d198042009c45e4d17874e345c68c898b19d2355268cc3a7033234644cd895b139222f40ce80e7004238c268cc51f004e04143c187d51aaa34640ce82fd04ed355601381991cb639b40e4880a9a2f0e9c68b4d439a121aec36286c7059a0b2c163836906e20d8406e80d7098a19bcb0383a71aaa350c6ab4d179276250468d8d171a21355eb0385e301a6052403982e71a661bac51b86e69aab035c46e88db11aa00141d388e11a8e350c12f80d3025205241734d518b461b926a3cd371a7234aa6a1c47f1a7f11e430949c78a36147c4e34d3385d234cc4c3893b1316009c6948d2b1cf2072469dc2951d5134ce699893d128224fc12f8d391cf6))) (q (ReplayFast.packedGroup 6 0x141b88361015602a411585ab0c49366e95186291ae2022c7cd4cd783420f146a182a70d16335c00a829b039e0b1c0108d191172364435f85f91b4e168c2d28d8d0c4a03cc45792a301c6366c6b84da7804222e42f1800503320eac07b88c501ce09d434488cf0b3a16ac24d80a91a064a8c0db8d709b231b2c1f784f907551a2e1b881a1002a034434580051b5635d6317800506e20d84057822b1aae1892345c5c706e2068400a80d1010a335c14d81cf000a066416682c706d20d846c886cb0b5a1a2c3408d751b62009c68f89cd04be192c6d389af0c5a274c173809b0656495c0838da9297136c6042800506d20d8446e88ed04be369c09488f31b5a0b9c195925711a6041c6d4c8a70f4255526c8c37103420054068800506c236444768dad1b5202ba6d6c0051b57167c2004d918d7e0dc40d0801501a2335c14d81cf059a0b1c0138d910bf2347c6d580e701c627242d289229b570e9c2f180051b5602bc4b985a502f6167c0db89c90936340a6d5c37106c236a631d822a9b4f00141b883610b5602bc6d1c61f045536462f18199134e36341d580f713ee039c13a86891412167424d8d03038e0a547fc4cd7802a068414d81cf078a0b2c163837111b6335c01388b71316034429682a70d16179c6c885f9132536462c1898f11b6261c317824508ba363407b899101ce36444b686291b3706dc8094d91810a026c48e863706524c040b54d8d800a0dc41b085a30b4a189411580ae8d1714b4365952f07dd068614d82cb03421a2c46d8cd7004e22dc23e898a834300140d0828f88f20ff20d0c2cb059a1fb40d088db1b1a262c28f898f058e261c2eb84570536073c156837106c222dc6c48243254608ac0428d7f016e1b2c2a5876d0ee21dd4340927f0f0a218c08191e9051e264c92b861f132d363616582cd0fda068446d82c7130e175c22b829b039e0dc41b0847d08f622dc4c982431b1208ac69486250bce1b2c34b80f71322039c2264d89916e263c002896d015606dc0458e1c9a534a8c042946a8fdb00bc23e80348d17001469a868b058e0b3414d87ed0bae073c0cc836906c235fc36585ad04be34a26bfc6410c0934a669480271a3226bc23f957105d134a600288e10252009417488ab08fe55c2345c2c7059a0a6c3f6819906e20d84115868b1a5234ba6bac8e5004e27126b8c8d9004222d2697d13f03a2430a694c2cd000a34d40028d690c091fb646e8d1f004211f445c468b9a0206dc013802112e611f445a41a1839e06646b682c7034206640e7887f059603742eb829b0bc61a2c3658ae30d561c3c0e48d288d17175c2e481cf078a001416682c706c21afc2db86411ab61c949ef94b3254611f426380a92846285a0d0c199039e0b2c06e849d0bae172414d82cd06c21ab42648d2f0e0e1a5c6b886cb0e523a1c72b864103424f7ca59868b075a1fb473d4d718596175c2e481cf058e0da41b086970d961ca42f383cf0c82356c28493df254603cc0b6847d010a0b9c5b580531ac6097c4dd87371175358e4d387371171356e320862890ff21fc7344d2f839e06640028d6d1ad2189207ec78501f921fe73a826f1ca916de32086248537073c1e28199059a0b2c163893b053621fc6b886cb0b6e34bc2e48d5b1ac617346b6ce611ada3a0a697c2cd0b6e21fc0e78d710d960a6c46a82cb12760b1c49e83c5000a06641568371054e34bc2fc8d7501ee252468d82750d12355c4a94d7591aa24f40cc85a30b4a1894079891701c6408c809829504e934be2c188d5127a00d44a08d2f0a3e168c2d2810512a6245c6ac87810656038cacd8799010a05aa2dbcd7110fe0b2c166893b039e0b1c5ad85b69ae30a6c16582cd1276073c16385270a5a00d46974b5b8bae11bc23886050d9521fe14d82cb059a24ec46a81cf03320b1c156836906e21b045ad85b708e611bc238846d08ae22c44a0894d0c2e147c123887e96b71b0416582cd12760b1c49e83c5000a0da41b08b5b1ae200d423e82a71aea1c442ce85ab05d2252c48b893f02724cd26bac6c1078a2d6c1668d71006a11f415382c70bc6001468286aa9ae32d6c36086bf05360b2c166893b039e0f1416383711a5e037406b86971ae20a9c06984f909de01d41f78393098d35c60cc8ae308fe11e423e862507260e9c4a088411a5635b61378eac96b70b34360829b059624ec0e783c5000a0b1c1b88361005e34bc34b8b5b1ab216941538d6988ee0ff26acc8b1005e251446a893d000a03cc48b80a901c6022470b4d2f91aa066407b8d1b0aa338c471a826f1c810a6e16688d5031e0b2c49d82c7127a073c156836906e20d846a18d591a76251469786810d7e154423e847508f622c44a1894d048e1cc45ad86971292346c28a8d69127e097c18f82f5053535a617382e90dc6041c5a7894a96b722c44a280050332189411589390156022c5ad8f8a8aa3235469d89450b92063c49e85e3074e250428f8023116211fc23c894d12860e4c3988d3904be24fc17382e9020e2d3c4a586e3025e154435580f30a0534be16688d51ab234ec6a181cf0d9635a4302894108fe34ba6b4c0051a69358e6ad85e70b9223540c7893d06d20d841e786410c5214244a693df254603cc398847d02da22c41738247257a24fc42f813e9ab7179c4a285c908ae235449e819906c203dc4a48d1b0b1a) (q (ReplayFast.packedGroup 6 0x36c635e82a69b370d7c38087269b2b16249a84d918d860a9a6c6c32302d1362627a84949aeb57143cf4d6d8cde1b3a6a1c0871a6f08e405b466181c60acc08145198a321982678c18b08be02246784cff890a1614ad84cf18b2a4c1a66ec337030d2d6e2d58182969b15d458cc475054d016623c805894ff0c345a6495f8d12495243fc4630c6903ae2c680ea906f063c29088488f931a5c9d947bf88d62c623ded33b0f2d1b0636087828f2f039408146c988d20ae46dd46c191224c8235fc6d303da07c412894168b670c242a8c335045d12ee31d862485e35294ac982f124290dee20d837a853711cc67841cf801a004470041a1ab0a13d433f8445088212545938a12802f0b3416582c70bc6073c14d8017034217242e3859b0b52169c2d08db309361aac36584bb0b66237468f85f90aa116ce2f186ab0b66344c469868b81d223a22d9c1990d161afc01088db11e616cc47446bf8332233c46285b3116d1a2e00a83c503320dc468580d1106e1a2c0e381b7200a2614344897a8d1706646818ff72012405413789908aa300542f186ab078a06641b888dd1346344c01088b901a24bfc41b8d03038e400225dc1a10b8e073c16380170b4e178c2d086ab0d96166c24d8db30b520b341658387006a0f846e4438783320e1c680887f14fe38ca1c3c19911ba261c68985508343005c1e281a103af14b423782a683430b2c16381a1130e237400b829b078a0b34156836906e200d499782a708ae11cc238860519b9068600b829b039e0f1416682cb058e350c153845708e611bc238846d16b61fb430283930176068445b899303ae17b44c541d7848639c469481b712d906862a583c5033221fc14980dd089a131c27b80f681fb066446d88ed11c217b457140bb9a3234dc45540578faa152a00bc29b078a0b1c0d0868b00ae005c05d854b01fa0a9c36085270faa03dc22640fd8d16015c14d80bb0a96005c0d081cf03320b2c16385c71b66364422683a7052621fc73688db19d2038c2d2891c8177005c02b868b03420a6c0e783c503320b3416582c706d20dc401780350a5a4a1415386810b060e1c317864b0e3618b4951809b010a02ec10c84bb01fa23944f3895f124e1cac17e823d0f9103f615680fd0d7e063c07181d68d7f23cc46b88d30e560cac92b82fd047a062c94040fd810a0f141538db30b06066415680fd11ae36c40ce8ff881fb063c07e81d7926a2464395832b03ad03f6194816b01fa1e7225dc8db131e265c48e832b24ae038cad943879b660dc41b084bb04560e1c46d896d036e404c07180e7123a16944c84387897606641c390c321a60a4c800438783b207248ea826f22ed07661c39146802f015c34581a10536073c1e28199059a0b2c16388dd130e063c00b887f005e00d42969285054e076425d914721860e1e1379112802f0b1c46e818f133e0b2c4c380570d16068414d81cf078a066416682ad06d20dc41b08017005e00d42969285054e076425d822b12de1e5c0e4838706e20d8425d822b0bc600146c680af0b561aaa25dc71b0c490766340899f03320ab41b483710c961c6c31689ad2546026c39580bb123e0864198895703af495c17e823d2501005e163899f0596261c02b868b03420a6c0e783c503322b8c0e480dd265e0a9c6d98d91074e266c72d884107360e4c25d8d6d1cce268c6ca80170ba5015e34581a105360f1416682cb058e0ab41b885e70d921afc15380571b66075c3de85f9006a034c68088dd130e266c28f80d7020a04ec3c38cff0f7e067411e81d88f7b075c16381a1078a1b241538db300ae1afc345829b039e0b3416587bd1aea340668093e11c8535d61b881a100ae0b1c16582cd039e0a6c34586c90d7e075c3de80d1078a0a9c2f382ad06d2267c4d38797013635d23ded3df078a0a9c2f385e3055a0da41b8836107c21ef431285a31b691f0e122823d12c91ef61158d9b0f2e06dc4bf824508ba1f0c3de81d88f8706dc4b681991a46549410c47978332261c4d3896f048a150443188650f2e1f0c0ec819d12ae086403b805319fe267417f8569262d075e2f3868b0536073c0cc82cd05960b1c1568d89130e267c43f80350bf2269c122845d03ae1ef63de885d0c6d362602b81a1078a1b2415386bf0d16073c16682cb058e0da41b883611b1200d41f085f91b6e370c2cc8d8d019e035c6fb937900e6185a6e1c3c5054e178c6e1822b0c4a36d62ce8db49b870f141538db71b6600140578629019e370c6e4836d05d2035c0398a811a26404a540c005150137261e294609b870f142f18db49b6f0f142f185a50b3e36d624d94609b6703cc2d280f69b13034473487d51c6605ec079405783420f1436482a70d7e1a2c14d81cf000a066416682cb058e00bc02b8e6910fe261c6c487d525465854719405783420f1436482a7000a015c6d580a89a031f5414c8e8680af0a6c16392a300ae0b1c14d92a31b360b3466b802f0bce1a2c0e7819905960ab41b4837108be34042fc8db3130e25bc0458e2b1c3609bc70f4db3848606646c481b712e6147c08292e30f0e014c3df82191a460762680c6291a01366e4cf81b712ed34060cc8d011ada261a680c1991ada362266bcd0111b91a2e0d0829b039e0f1416682c7002a350c153868b19ae237447288ab004a23846c885f91b4e4a8c6808d9a9b4f) (ReplayFast.packedGroup 6 0x2cea553caa5166e15ac65c4aa58ac2159c2b48b4488130dfc2044aa3a49207aa54fc19110912a6e3378577098d2a6638887150da20dc4325415b82b6066454c8671862a19c254cc15b002e4cbc6db80dc952f06745114a939a123562547c25903d5294e22d872b0b2619aa511ca1910820f041da90e4937f146c4df4a199cb243740e690ba942b06440c78a19142a287c0ce8d7719aa0ef41d48d6e8fd31caca01475b867a08ba386c5170a3e2a4a365c4610ac23722335c5610a2e210c40788668b831d6c3b645bba6ba285a2c4c5891446296a2c4c02500422b122bfc037187a2ed454f8c3316ce294c01280e31c7238f4255c3b31c6d0b1e8628e7503a24502139c1a51a5e39ca0d2c1c703923a920adc1a524e2056a0d2c15b034a1794326827306d20c6c58d86d284e7069438285770afd06be195870c82b7056c366866b0bc9056e37786ad06d20ab416582cd058e182c30685e5035e19ac94286cb0b9e1434293852b0e0a056c1c886d50cae1b6c54c84ab0b1209cc6288bbd18aa31646308c4918b6317c17b831f047a11842ad837f0b0a12146dc87e884e717041398c7918f6322c63f85bb191117065ef8bf517d62f545f985bb88c20dfc6654273847a06741398c9d192232a46508c97090a0dfc86d427384be35ac1394589831e2aec5578a971582067412f8d6689572a6c2c485bb095617043448d811bf517060c78a8f15622ad40ce84851ae512ae17e858f0e56170411e8779152a31ac6328c6708c20dfc2554a958e560c94a2c93408b831cac2e0870b114e22a43f58235152a2a8c2ad856117cd2a8e5ee855917b12a5639588491bae11845eb94d117651706192832b177d16ee2c7872b154e1c2c45385bb152a2eec5dc855b08c221222ddc18f0b7617045518aa915560dfc44e4a95847a163c553870b11521cac3f582f7154a009c54a4aa7864a0cac6214a958b1e1cac38588a311521e143f5810305ee039c62145898e562a5411e8aa718ba315c5568c4d0b12156c230818f064a0bdc3f44a958e562f0c5ed8be5152a2fb41958461031e3652553c2fd047a06745538c6919022acc1928589031e3902553c72b06562a9c64f8c93157a16242ad8461031e1fa2553c25f2196435486784a70912521c3324a9b8e562a6c63a8c53158e32345e6818f047a06741394a9b8e56163c54d8c4518962edc553832b05ee08f40c7940295372a6c5e28bc11796301c5e74a9b85fa08f40ce8ac9153631cc5d78ac4959331dc5648baf831e1de254dc58f090a43cc6b9868918c60c947204a9995322a6a54ec02702092a6e6058c01185e30b46118c13183630a412f848506fe455254cca99180630545fd8c17181a301c60c4a998e562a6454e8c25175e307c6158bff031e009c2b084610b124c144df4a998e56163c5fe846115361184395837f0ac2227454c8c09031e12aa44ec58f0e560cac3448dbd11392ff660e8c21180a303c5fe8c07890a1a2412f91729537301c54d8c2706561a240c7855b113919c61658671050552ce1989254a9430ff42a381d6a92714942939630a92317242eb8502a91f168ca30548988ee0a9aa42c411054d51ee2a38a56a8d70ecc4a054658b36167c05754618c9e2b92a25c3fb145a0eaa42bc65510ad4f2621a93c8a72b0a04a0b8a87272a19eaa1cc3b3267d50c635386a506725722a0ec14901ad503627684b5054d5026237847d01514fae21c83fca7c3195c52f53d1885235829e3c04b06f54c062399300a75315e4263539b89fe2c929c7c27d045d38667128e171c3e000470c538d8766501a9bac3ed01a24d4623c8616a6930a64574534583ba06c2048c03b0166024439f485789e6126c3edc4970756563c2cd856d2a6a0a9a170c2f504be215c3ed82e0a67308f417e835ca66b0acc073810094530c2451453278b3611b415353258a5a1b3a991c5a106e5199e343866682371f3c08d532180961a4a98fc52b2c3d4c6621392eea62f0d7c1b58228a62b193c363c6c709824f421e5d3b7278e0f2c5465301813e2d4297dc26f001e082c9ba52a184964a840f452f185860a941af8282a5d3005c14f86a6a5bb0e4c1ca846d14ad4afea2180faa13b012c7754e4d9c9a0ecca044e4d9c9a427295cc3e300614aa601a802f08fa0f9a608cc1101b94a961e09276a53704cc66e8136a50318a46f98624a4ef0a54a50526786d60dc41415261876a071c978524589d2530a921c3c103a24bc20d4c1c90351483640087f5073a52341c451fd8852107a8f5d51707120f0474a51d5a88e0362520ca41093145de06180a8a2230eacac782eca1ff00f4004874496b70d145ad495f8b1e257a874c86b0646164407287810f32059a0b0c16114d240be18d80de9d5b1cb419194309cc7048c93040eb88b603aa72dc18f0aca4c0a720c72b05ea500a412d1e9004a17b496e443388ba150441284329c63169ca5e84549c570ca42ca816a9beb008c159851f020537ce1a187249bdf12d41cb4de98c26562c30b4d759aea55526f1c525054d378695e93230f7d0d6ea25835706b60d426efc2cd045d2dce3ab88630f120404082802316e537763288de09baf164c22d884888c71cac231889c8fe706342b587f32ba5373e12c85fd2a09372628b837f2511370e2fc927a9b770c6c9bc43dd87ba0e526dbc66f0da536d612385e9249d)))) (q (q (ReplayFast.packedGroup 6 0x2424483891511fe242c2c0845b0a2e2272445c18d0a9227c44e889e513b6294c50748718f76191c188864f0df619dc165803704aa08bc3f983390fce17e4316950490932f24525802315211d0632786fb0f76191c1888677059600dc12a822f0fce1d0444587f30672183c43884a30bca21241ba488b8f76191c188864f0df619dc165803704aa08bc3f983390c1e17ec94f8375094621264a18945128e25044a9805314a51fce37d864f0dce1cdc38987170fe61b0c3228bb28fe7192c2eb86d08fcf0d0c19a86e68e83191c01b87bb0622193c37d86770596095411787410e2e18b23a0c1c10c9e1bec33b8647006e183c94f83a7006602ec07987410a4e1f9c2848ce10a0d1f9e07980050332191c01b860f07221becb09844d1d4a1f74a5c899b01c623823eeca3710811d0607981c100662d9c68a45bb8b3e0cdc09781848787168cace42eb848a18da03cc0891c5500de32785e50df6184c3278677006e1b0cb0987e70fba1eec32380790b76179c18882cb0cb600143a0860508ea0a9c2c1873706b652543f980ab07860bac4f288cd1356260c04581b71f351fce0cc80772ab11cde375859d0dcd0bae175889710be1cdc46092bd13c11cde175889710be22543c287f31092091439b4849921e27dc46489ed031a117c5ec47f3a5160b8c09182330e6e23b44fb892f057a21aa39bc45d0c6d0baeaf186f10ea227ac5f3890880f31b0c2f386fb0c260b2c327865b05d61794939805300ee105403c87190dce0d6c3f9854911f622b44838737121d1fce4f28a07119a260c39bc08b0e6d1f9e3278bae8fbb11b499382ed28c116ee32786fb0cee00dc36185bb0bca1d0637d8613078a181423a85cb291e0a9a2ddc0370bce193c37d865b0bca25144a48951128e253422e858d17b21bc41ac938b112d10ce1cd84328947062c0c88a3487874fbc1b3c33305490d6e19a8366806f1bec30987bb0c8e0c4432786770596196c5ef86d12b3249e42eb85c70a1a2f945e18b7303de1084a78841f251628ac01b92730e8100de94581c1006e16ec1e1818f004e1f7425188490fe6163422d87e706b6299a3f9cb3f0fe632f21adc18f0b1a1f9c5a98c410aca022c1ad48499692330c3f9c88b25c2574a251ca631686330465f8cbb08d21cb425147dd804e0af42f691e91d3e39447408e8f10c600043c481028787070401b8a1108d20f0c5398ad515ae2b4c5678731094716343f943c388d206441e18adb15b2288456843c3804a11a412181910e6217b48f48ea91d3e3944747886309461dd43ee8849016e0f0c29a842d245d16ee94585bb14222b145668ac715962b0c0c88a249457094c067822f009e289e1a280ae8b77063c9458a2714560d145ad951d054a16ea515ca2b1962296c6578cab196630f45cb87310ad628c2515c5651456298465a8cb7195a30fc5ce872d14630cb40728cf094571cc45158a5114b228f422e832d011a29740c7858d01ca4c1a515c245057a00845b2846b06a1289e5188b3316562cbc59a8b2d144b11ac510c58d17b1287e70e8e270392386a3a0ca21143e29245e98bcd17a22f242b58740943f289450f84690e5a1d443f9889710be1d5c5f7858d17c128965268a4b176a293a510cafd15f628ac57f8b01160a163422d81910fcd287e5f48bf117c62f745fb4a11944a28445108a1f176a289a5b9c6fb0c9e184c5b983f30dd52dce5f2864f0df619dc3dd82cb17be1b4428685c724f25664323831106720bac117872904a6179401b80d9054a3d2c2258e6316e602ec5f580571a2623725b9c93d1162253446a82b316e52fae05d844c97cf04ac9454be58df6193c37394610c26191c5f283630aa62baa5f2c4210f76191c188931a97bf1bec309864f0cee1ae4209841d054e151c388946097bb15943a0c58d0e812f6e4878d0d120617b48dc4bd98a1e1f9a5ebc0871fad2f560aa84c91a2603a446e46f18ac61bc23f3c72d0ac61f9a5e7c2550c952f2e39586cb8b2e1b2a3f3c7e7178b22443784bc386860d9a5e0cd910c952efe2b78599054d2ef629683e69777135414c89a2976f3db47c88f5d00023e4a5b3cd13152602ec71f4b458842475254cce43200a413c819800d2485191eb1a86fb0c2a11dc32786770f760b2c2f283c5168a5184ac18339061208bc323863f15320a9c35c959e9533171c54c4b458c9e17941e296350df6185423b86770f762edc373830917722d143618b66977304ac06c4b4588ee0b9c1f98b45066a18b25dbc64f2c6a1bec30a84770cee1eec165859d054e1b0c35c8bb70e2e18fc13f822e976f58243254bb58b1a116c39687f297670a9c5d7c3c50bc92d9e2a382a6968b58943254a19804e286474781c91cd52cf67fa870f1fe12cee0848521265129960088a64966f15341fd4b1b85be2b261378b3d24052b0620c929924292af634c95129577013c33f4ab58caa126a558c397072611bc52b4083a932109caa58215028e0f6c1ef8de7005a03540414aaf8502037a556c24b067608aa555c147084e526410a8dcf0c2d01560f183e100a901ee0a4807a871b110421a8a5725ba0e941cb413b8152329c05540698ec647fc034838d027655ea204c561081106be34481ae955310840674aa7873634424dfc3fb07fa01442aa46c18d8226fa204c4610811198e33186f4954b2a9455385630aca) (q (ReplayFast.packedGroup 6 0x41bc00780131dea488c84b41598bc61bb42a9813d02b2420441e828901ea3fca41ec5e30dda154c09e8639092e42a48408531106633f47bd9639214220f46c687a1114e52cc16e89ac907b2704ab087588c7320cc31c883d086626b44d1899917aa0b62483c26f0d6120f607a8639106604f4379c2a913462f54379426984d209ac3f446f399fa0aa44d694b3114e1e8419890170eb205ac08380850442241c4b74639906633f40c5813d03320a1419480fb121e27f407490171a8240141438639122a041c4a3896b040e1bcc10482750fbe0d744cb87990f1220f4110816a8de7066480282071a82196c37d8a0f060a50bc3794947a02e00140cc830b15d60d841b18335043226140db822112a63d9c9009296922b0b444fe849d19fa3fcc0b394230f361e7482388911102257c32d89150cde251c50649158bc61b94507812b0ea224524afc199200a178c82c8275243e2b242988cc48c7300144e0825f05be18e44cb490f893a33f42f181992966228c4408929202e40143ac890f050e0b6437389b70dde2c6c82c866f137a251e28986b09253038c345490f85a233f4a5988a70f42228c3c288a90e560ca40c58199202e40143ac816b050e041c0228085044220f4483896d04ea09ac3f584c5040e40cc90b8202920f0cd498b82e6907b0c24173833512f621ac46c4833827a24ac49a80f50552247c195895f11461e144698515266920161e28b148c734dbc7f94537a2760a4c82344639a26234a219c13d05bb03d4154413d8bc600140cc86810d564a4c00b890f0ce210cc09e892b126a163c39582dd1252143c23186df2a720c9492a88a7265e166c1e29327054e249422b84730ac22a7c45744638a1e24d42c785e30dda24b4187833305ce156424282a3020e14dc070883310790b7609e89351256163c219890f2526005c2f186ab0d022014295872b033219c448e83c5000a1b7c2cd9539054e0c9417a847108e6495449788af1152091c0c887eb0572234a09ed293002e178c355813d067623ea09ed293002e178c355813d06be23ea09ed293002e178c3558907027a4a4c487843319fa062c00b8681078a178c0cc86ed0b36075c4c982a7264e115c2388473072653c454d8463128e179c30b825104322e44029801513d652cc45088a5101a1d5442f863905ba25e46a188c28c73275c31c897493d728244e989dd13e61cc43354947a526243c00b89ea8acb15942b0890488c733f40c5893f12a625244a08947129a250c19185110ac2118a4c9c19902cb19c4997413d8866243c94980170bc61aac1e2813d01c20a8c19986ed0b3605942388db102b505962199293078a178c3558017027a038415183330dda166c0eb81c1121e18140b285d713d5059694983c50bc61bb42cd81990ce20ada09ec433000a264c949890f13da04f40538473010a066433880170bc61aac34083c514220594ac3859b056f4cbc153416599fa062c19982e7045e041c129875902ca265c4c28a0912d61e8415b832d0e624ce2508c47302b6096c35e822f054e0ccc2cd958693db49a431d815a932710cc94980170bc61aac1e283a903ae166c402c9070dd904f6949890f086620140e08017078a00144c983ff027a52842eb860513d71b4c6db803693cb0e4c4ee89d313e6276e1bf857e932733f40c5843303324a4c48786710bc61aac34083f30dda0ccc17381070eb2265c4c28a09056e0cb439881670f424ce4308896a900b11c40ad85f90752182c09e4433800a10cc2004541838e3e6a219c1992526243c33885e30d561a0400286df13260c741b1833b0c5a02bc2199539125624d4493891d1236163c92a88a510be150448b8237152a34841108d988a83005c0cc81eb0bce17ec2a0892e886718b400b819919fa276c94b81eb002a179c2ff85fb086652cc45188a5114e201442f87a113ca25dc4e289e108ce18e24f2c9e512f625cc288845b024127964f58541137510ce67e89fd13ce26144e98a09011a10ca4edccfd031618b40cc867113b627f44e089e7132e254c4c28237011a34949a0879902d6039447949db8316066439594b3114e49fc3d089e513b602344f58f8b1f363eac4c4893f04d6070c13487de93b725b449c89db048a08f44bf860d12a927ae0468d8d05be3eaa4f2c9b3131e25144bb82372681276e4b893411271264e2f186ab2526005c47d490fa526005c2f186ab0dce241e19988fb81ea0a8a44ec12b2a19225e288839b08b620be41787e48eb333f41988758912b06644a689cd12ca2a5c4c9488b916a02244bb487183322ea23f9c4c701bd1eee21f82a68de308f43f44647804a22ca2c4c8c90bd2232a2c0c7310e5e28122bfc199144615fc0e881c7223d15fe0cc87dd1d1d04f6002956d08a900de327865b0df61eec33b82cb0c8e0c4401b860f04aa08bc18e87e70fe60ce4a308337145216042cd8471265617941ba8397078a014c5e082a703ae18ec29386b91e9607ac06c8035075201cc09e899b1282272447080e704ed04f6438874111421bc44a3857f13d226844738589027921c64a989ad0176345a3a0c70b28fe163c49546f191222034378886713b5160601b87bb0c8e095432786fb0cee0b2c188822f0fe628a419b88710e8211fc0f7833928c21f9c307865b0bca18b41ba83c528a2014c0398bc12c262a942cc888b1206) (ReplayFast.packedGroup 6 0x27ec17d872d0a9214c415489a3090e24ac191818b0332409c7fc9009203a0a2c37c81070216242c44784330f321f7c11982070386258c4a4928b03d617ec309488f810a08844bd8343289e08a412689df01122312219c045204e0aa44d1892b078a178c7af8e2b13be4d6c917843305da479c80f46f98aa63fb210ec2a9134626dc495800513ea04e410e888f0df10c064198300911f045cae3483392560aa4641482981c623a2180c6ad090e07e44db892b027a001437c86d710520c0440e81311a4e242a180c9fb0d5a178c180899090530aa44d189b71256001412f8991103a04c4485810b098920762f1819906264bd414146f98552268c4db892b000a27d409c821d022e13167f582951fe5121e49581f9136e0c8c0c5813d0bc606641b0837106d20ab400b89f911d2121c4c882c30592268c68986a71292157426282f905ee0bec485896313f60864039860d005e180c13b455d846e09144bd8da313ed1316290872f2aad121e474801713f21cbc1b88361125607e44db8323027a0bd424382a9058a1a043878949045625ec11b88990bce17ac2f789f72a0a2722243c26711d2005c4fc81f9136e04f42f189a31a261a9c12f821d0dae27ec180c6792a3108764db892b000a27d409c811721123fb414c907283f304f436c89fb03f20c0410e9568860307e409e8339060227e400b82a32ad10c060fc892b027a55a436c89fb0e5a0ce40c582a906960a8c16286810e1e28a411582ad129226444bd88e906020cb411b92b30e990876154834b0d3228a44fc865f132107e6495813d06721b8c4fa84c50db227ec10e81f91346196c24344c5820e0434173830d1215121e194858b0aba13120fcc13d125608744d181f90db227ec3718339000a4094243899110e20c2400b82e713f204cc32e80d513d1121e81286e30db227ec1e2800504ce197c4fc932f147d087636c89fb0bc60aa41a586990e1e28a44fc89910cf2197c82941f986520a1437189f50db20ce40cc81f9090e0a1c10e86f9132209d4387905304de400237cc5e3033221c400b82c90d4e27e44748949200a072459d421d8b1627ec2ae865b043a264418482e7020e13160b38bc50f35087632d89fb0e5a062c2f18267060219e437c8017111e226c3cc87eb02d608cc10e8085045e4c5c4bd4487a02e1c3c80941f98bc61b8c24d86d913f60b440cc82951fee403c0fc901504de480c4c887d110e2487400b84890cba27e20fcc5e30dc6126c80786d905a20f1400281f904ce19f433c852b147d07e613187d1243a12240acc49d006d04f62f18199027a20cc0c58cfd02b2121c0fc89fd01ea0aa44d18295052e1a144fc8017098a264433886e70dca0b4443885310ce6125c807921304c513164fe82a913461a144fc829703320a547fb85e304ce09bc80a8ddd201e1bec37289fb0cfa14c42a4849d098a1234806900b103e207491088730ace0ebc1d893a28cd72614341898084d3270434189bc83f3121c0ac883319fa04f407a82a9125224540fc826906621a243358267128e196c45086df0cde26944d0850f090a1564a2c8829095922861548929122a09a4344866b04ce251c67e89ab0cb60c0419893e48cd71a241988929122a005c67e8199130e21c433886730cb626ac4d0866b11421c2a335c563178909a61548929122a005c2f18199135a0a5414b8269132e21c433886730dca125c2a48d0284d306647fb80170bc6099c13790151bba4cbc68186d10a924edc06e8a9b0dc907e60ac813d01ea0aa44948915090e178c0cc86e70ce207e44d689c104be265a0fcc159027a03d41548929122a178c376854903321b9c3388487106633f40c5872b06621a244cc898704d219ac0fc8956928f005c99786ce8cd7005c0cc958b00a61bec30886cf264a2674295899b08c219ac4d04269855206644b781f512ae183431389a7047609a48734805937a07d44c0448782b204f4243880501ea134426c85e30552407c4948497122a14ac00b8ddd0d9d20162438159106604f42f180f5055220141d48929122a005c2a48ae5264924a63418687135924565068689135120161548bd52039121e0ac813d090e03d44fe85e303320aa44d18685100a27e41d48549002e14b43728d6d104319c406e4805a03a0a648864549875214b44024487906627f40ac813d29e2245407a89fd0552268c34289f9002e1b3c474865b13fa1a144fc94f10bc606640718ff9203e00dc24e866f0dce1b944fd82d10a62154c2438fed1042209c02295910f1a003c2a4811c922b03d415489a30d0a27e4295852d13d223a44e4839501c6406c68383b3204a1b0c810468ba8423e4229bc2c910e110ce00294091392277c1d0846d08e6200c1c989d5014e1d3c1c0821b01ea406c9e0910a82b320cc09e8159086603ec8138d130d1614da41ec47f0c491bce0cc90d70026003c8ae94991e4d14de0ac813d086603ec813883d10650566419813d02b214dc07a86f2907b2f544d14759843618e6225862c8a6f18e4419813d050a03ec49485e3092e14dc41e95790eb2154c4fe89f3090a280a41ec1991229056631c8833027a06640ac828501f620f4abc890f122b401448a8af9006e416248ac00f00263b7c9119032921f03a416f89b6907b178c2a986ec82b3178c3768639027a154c0ac883d05be0b744cc483d8332))) (q (ReplayFast.packedGroup 6 0x197c4cf8715015202bc23c847f0e3302fc6f447159ec20884044896f11720d0ca96465f85520014a27847312de029c1108f608ac70c041548005206e158c4cd839b133e513c239896f014e08847b14563923e0014a04847d08de158c7b145bd923e01e4ac7810b000a06645dd84d921c645841b6918b08220e4ca04847d08de3f042b1c8b90112267a226c3b512810db600987d68603340c180913109a644ea180c4d509b244a2143c2950532357a03cc13d078a01e414383a907a64442143c829027a0c0403c844d0bce042c21980fb06da181c2b182870a2616f2143c563105201e41b68601027a0c04226810b086603ec38a865f050d1c5603c813d06021134085843301f6409ca788d5e8cbf0a5481f8b7f0c3a41522dec1c10d0e0ad48139017207e1acc146887d0f322cec46988e10b220e6c0b5889b0086088492e45638602237441489a90582042c28a891f0b220db44cd80790c0e180412c81c1027a11342f3843301f606642b185c70cbe267ca27861d12de1ca422a832d06c202140f4816b002a16f43ce465f858206641cd845b203a3fec43a826f0f52002c4054563878a0a9c176871486db20a409e830100f211342f3810b086603ec1e2836d0e321b5c371859d054e143429483dd07ca197c46e89a9134226ac4cc82c105f6158c32e93868cbf178c33b8d03111e340444c88a113de2ec44f88687038e197c81f8b9f206522864478d07094e0a548194899a04a0a5482c471982160c04219813d00f2113407d836d1a0620a42f383c5000a28fc1ff852907ba0f942018719111e228424288eb11322802450c9ef11ce226634382b516751c666818199134a268406e848504ce3ff481b902d0e3238ea447d047052a407a38cc01324c11c564cf891f000a1c6438a883312de02bc0468f64906700144194829827a01e41e2800510520a9c2ce8a3e906708ac116824d015120a600b85f78332132e29586c3182111361e285e30e2236c4353407982160c0409e83c50bc6066403c8017089a1c44243c2a70d724c7c608444d802e10cc07d85e3033249ec94186d1075214ac681839508c607b41f8844d128234e471a4463833257d2226c19903da0fc449e88d51282340414a8d0f076a40ca03cc10b060210cc07d85e303321a9c231807903da24f448b894f11aa0ca42898687056a390c80b9005089a1e04080444d8b221e640b580430442336a03cc5e306021a9c085843301f601e422683a9050f53c46814079802a118c2f183010d4e042c21980fb027a06644148833204e413c03c83a9006a00c481f825703d60d8415682c9090e14540818789110e132c14389a9120e261a265c931120e2472243c8e107360ecc47290330b4e4b72143c591051a14543cb87810f3205ac0428221113208a44c040798bc60c0435380fb021610cc419904f204e118c4148015027a0db44479047207e132c2678079127a245c4a788d5050e22643cb4079899e132c1d68015033200b4243828700f224c446981030f12221c358865b04de228448e4079850e133c26589470bee23bc46588530f2e20043c0839d0f3201e24a3c287051a066444c87971156226c3ce88810d62196c13788db11430b2493381ea913705aca9d808911b2513c4724899850e0a343c087890f32221c0b581670d62088416f826f03761ef69078262890f247c46e89a9090e0b043de4833802a118c2f183010d4e042c21980fb027a20cc1b6888f1abe0a5448f88dd135224f42c8851505821e5c016933b090d223e1e283d522210db69e98ced06d920ce18084631052042c21980fb027a06641d480350062095c0f582c910664074268901f27a62c841b64833800a0a5448f88dd1352266c4c3826f10ea17a44d394510c3e18744b780af133e02345c34829802a178c353810b086603ec09e8199200a3fe47ff8295123e23744d4893d0b22145416087970d5e1e048018799090e095c01681eb07520b249be86791ffa1b5c9e94487923e001445c953b12de0d0ca27824b015208a2231c5e306021a9c085843301f604f4002819903820fc40178035089a118c8028ff91ffe0a544d485eb134e096ca94861d0c3e25bc05782211eb5118e0e080fb08660fc401a85e30d4e0724827848707aa33b42319038890f0fc40e083c50bc64444954903914be118e2689042889b0c0407d810b027a0f142269111054e340c2ce93d2889b0f546768d0287e311341f8848688672f542314301821604f41e2830106e20ab400b82c5058603d415486810e221c3c153843324fa181a219c64b0866152493e80348a930664139854887e3071c1f846f99236039446c45498332121c37c80e51262152449746f9833223bc47685498bd643da243c199089a3fdc0e68ffe8867245c46a80e511aa253c59d927d17310c0609e833f11f5042e07a810a8517181c23d860283f306640fc81cd03a23dfa10ec221227d07e60cc8f89038e3e62085c92b027a121c08587130546268c414813d02161c3c81181f9136e0b7c0fc89b70332178c0858487027a1c4c15186a71346097c4c8867113f61c3c495800520260a1c10e8131167908760c5819906260a0c11780d50cb608cc4f485631d59042e24381f9136e00140cc82a9134620cc085825f13220b7c262813106260a0c06a8036821707e418089f9027a087436b8833136e) (q (ReplayFast.packedGroup 6 0x1baa1bbc35906ee1d5c4fb437786b201e41a285c92bfa0b8c065836906e2175c2f1851306ee203c41b8375082a1d5c4eb483792ca257495e84750bd2256a407c23f0eae005c22b819913ae11b423a8c9b0c5227844e692a3073602140c4894d0b6b00c40f6437786b2032c00b858106d20dc41bb84030eae157667989fe86ef100c0c884570b0a156c421880f06ee1036102861686ef156c22b85e30eae25941ba805308190d6606580170b0201e41a285c92bfa0b8c1b483710bae115c2f188c51192232c289837711660dd420a8613117e1b5c46385850ab61574431887f110618c41ac88b50bd24a8ca2785b5010a222a2aec0171196160422b883711550dde4648457040a090430b863508da11d442c8629118222f440992a3010a03aa171c47f12bd09fe37d80cb002e178c13d8678849b0c041f8827f0e6a26a444889a6821703dc46288b9116222ac07383f08197172403c8345054a285c2e480792bfa15744f8865b068a19044af85e7054a563c083942313d211b423a86290c0a092c11782e306ee08a417986fd024a02140b6824d0602032c143810a93d3172403c95fd0aba27c41a2864113da27ec4f4822e93f709241288d5b08de35fa4f6c5c900f257f44f6855c93e719043018601049611bc6ad49f18c82175c36793df0c0604f4237824b0c5127b6320861692bf11cc42d809b0c51042e47f810b13550b8618f82e08abb01e41a282a50aba242e07b85c291fb17bc8a1485b88e654b4314478b82be185a2aec5d70da201e41a282a50b9257f4ac784570332021421f875103d608bc17987a7261a026c3c589a313f225244fb88c5056a15742f588910322257a3c5c45703321e2c47e89a9140a232c15882450322216c485895fa49e378414885ac92170014485485b800a216c485c5ed1a6a273a480c28d2779216e0cc885a91fb115c48588fd133e24044f0490b857e22e446486870bd609146f6914325d645ea47ec457119a11d447e899b139a2406343889091fb090c1cd81889123066444848cd800a0ff2448c5eb10b7450c87d81c71bc11e2e2c08457127a253c4a2894d1162144c343858d0322216c23a89430f16254444586d71295222e218855b2771216e4a08b99073646f23d3c43f000a02ac23f86288ea310fc0028225018a02aa39ac1990526435c0e4917a8ac745a4269917284ff03840cc8bbb09b20a1c87191af039224f2126c9f7118a27ec95e890b10b622443a8413d8c820664301860107c607a2065c65b05e6179c0cc860503d2005413f80cb0216281c6f088cc82171d442b594748197240447e88ff1a1a097c8b44079827a042c03c85d72b1e158c07a824d002e032c15486d108661cd23c8c96f01d2246a39ad03f0f2220a47b3889b12361cd4238847f11151cd680b8199200a257c214846d08de11cc55f943b19be181481987a70e69257e31490548f2317240028343289e1ca40908d351afd04860028199049607a48bb82288197093400b80f500f2042c09e87130e1e1a644af89df01961e4409048af849608aa3c8c46d000a33ccac2478b8ace1cc4aee4121906620a4090892712ee2784398823b0f1623040438f648f17267c4bb83270316066405882570b6a07a41178511002a0bcc472866105661e42090c8331052115c0cc8f65095611f412b81e903d608bc00a85e705e622bc046896f12e6236428881210f161982457c91f123624bc46983270476063c159924e895727b448d808b115d032e03c958f01ea093409e870f0d32257c4ef810b000a12ac065880b006527b604680891169032e07a824d00f2042cac7813d0e1e1a644af871313be12ac00b85d708fa11e40658605045e1b4c4f4c6fd0c2512ae255847d08f211cc302839307e22504553894489570014255940908de27a44f5c199202640040e38e3e93d3245c458894501123d92255c60517d62354458894112d6008c2368e3d1c720e4c25549df800a27562388d6892d72a4c46a45fb802e06642fd495f827a093434c8433021517ee2fd8a8e901711bc69a454988fe11ec019424d81ea01e4ac7810b027a178c126880b12be1c4c38786a7045a0a8c162828b0df21fb44b580e5122e1524238847f08f6249c05d88af1246264e1cd808b1c4525ae3f6828b11aa1524238847708fe11ec472839301762e54470839b146e3a5a4afc24d01ea042c1548432928f3f6c110896e920f0e6c40348a18332247c48d8057036e226686381d12285202e07a80790b9204f4002819910520d0c44c843f0c3e02a423c8718849b03d42b180790b9204f40028199049a5024414834311321a7421f861f01521804061904f07e207b45cc424d81ea158c03c813d0332202c1a1822d04521a74311824b049a401480b8f670516413c0e48917128a0224458480b901603d42b1810b033222841549027200a405c7b3889b008625bc4b8891b13020ca415a82df0b22144c66d81670f3a1e1408188d89143202c07a8079021604f42f187130e1e1a9c15182c5055a0a2c3f683f1122e235449f893928560b7c874489ba02e08847b348998bc61ca4115834b0d4d20a600280a708e602ba405c079000a04f437195848f53244c30b47158a2614444e7465f97b623da2b1c0f529e2158a2dec46d08e2184a2b1c681055201e4ac7810b027a00140cc8301050e247c2de856309a2) (ReplayFast.packedGroup 6 0x8ac07b80ab030d1fce2f186e7066e23e2065c06308fe11ec31e864908ee0e4c23880c50bae172403c83c5000a1bec0658361045602ac5359423115e1fca065c06308ee001423f860d00fe1c0432480c500f2178c11783370dda568c06b4063818a172403c81990196005c031847d121a19c4467860504ae07a40618a6b122b22bc06b48cf818a01e406580170bae233a486cd3f00c5242e13981a52186073487b48cf919e1b4a47cc5e3000a1b9c372812f0b76509c055836b0455233eb06880b2c5d018e20980629017178c30886e70dca0cdc0978aea80c7031406580170bae178c40586ab2c1a1b3a02fc05f00c62572405c0cb002e175c30b880b08de00c45c886052c1a1b4a405c079018a032c405833d0c2e244c2e48005033202ac0c288af0c26232633880d6915f178c09281230dd9203e18d80d69017189c312843f068211b43c546f5814a08b22dac6f5122a27e2126c005101d032e2f180c50d46563c03c80cb08fa11e42398601072618942da87ed0dfa254c4a789491732093237ec19904e61bf238ac0f70c02178c351894f11aa2e6437a8d1b209d1bf60cc8ba521ed16d62e481990cd6095c0f680f703d6030c5c740cb8bc6031435185c900f20664065866b01ee1bf401883e308de18942c485b5030e0d841b181ea8dfb17240cc81ed0c0211bc31285890b6a061c1b0836303d11bd649489fd0d0a268a335c33d2bfd16261a088ae8197001440580ca849b1a0c8eb40cb8fda0314065824d0a170ddc50285ed139d0dde2f585ef1399093606287ed019602ec30185e30d463aa412688e911e61a0c477424d8332397c73881c32b1e3a5c2f180c50d463aa45a0845700f2093450289f9119626a426c833d054a1c5469482210cd5093675480c5049a233c34188c4849b39c47548b4108ae01e412689f713460cf415482a501c234a4285822112f50936ac78e97018a172422b807912521364268833d0a163a7c04294230309032e30185e30d46254c4a788b1129223545cc89410d06008c75440c580f20f14002834501961a0438789df06ee1a6412686fd16b6547407083590dea180c3f6858908520314055822b12260dac0a9807f08ea22b44a788d51732230e1608b3a915b02ec0d2c1991cc2069473946f583322ab42da847d04ae4bda2dac005033202ac23786010b691626456808508ae001406286f5015616244a788b1129a34ec123850a8deb029437a4589810a115c00280ab08de346438a88cb119222f42c4824528e103160cc80bf018a569c9a84715857a090c05b850b0ee227e43c28715020522b60cc88e508de11cc300803103da23541398b94912311b430b47318bd651c237ec24d00f2001409295848deb278c47289e1128a0afc2f58b3a8cbf253c45888d51286252c29087308aaf001453d424d81960ddc34c89df049a326c145860107c60b145c88616849b155c4ef80cb0e1e01e41a28005049a197c48984230c260e4c36b86d908de04dc055951c8cbf09344ef84230c2d0fae010850a849b155c065837713be1c3c03c958f0332197c237847507d609343f6867583d6094430b406380be018c47c465f8196277c03c865f28464f4c5ad86d706b237740cc80d724da185232fc3770bae0f140cc865f098e037c1618c108cbf035c4ef865f01b219d430a465f8332155c1bb8079068a00c40f6865b01961a644ef870f2b1e001448986fb0b7a02ac32f951d020e243437a82731719155e2ab86d713be34fa2abc9df08f2184c2f1849b019611f423c839300f20d142eb83c5000a066436c813716b654741ac80c5045e1bf42638c1080bf017c02d855680bf22b402f890486ef00141bb86d72b09220e45c825f11751cc60c88b4e827f253449e893f12761cc409f4859872e22fc45e89db1185203e23c847307f91d5e2f181250ead155e45f80638aae018c45943778b7a0dda2aec8b30046235a1bbc9df1a7e01e4002834501961c3c4ef83770156242a1bbc9130c290d662f192e884ff093c115424d868a00141b8829f045602ac2e140cb80f21724afe863d00f20d142e495fd04fe032c1b885d7078a0934042951d0b8608a4a11862908da203a126c0cb002e0ddc502835906d20dc42f1824d12ce0dd4171c05305ad0936065801706ee28141ac8079068a1724afe82e3081a2764126847519364af44e7883723d22e62206c05f05ad0dde065835906ee218c3ba840d10b2021444885c900f257f43d3843f0806064400b858108ae220c4af805325b627842ae858d1115257e20188c7833237a2448c36906e206644fb92db00a6017c10c89629107144c29088e890b310342018079068a1724afe827f01960dc42eb83c52a3a170c11494230c52203e2378393098e178667380f6881b0ddc1ac80cb00f20d142e495fd05c60da41b885e3049a10344ae89d706ea184c02985e10dae0b5c042931d2a391036431877510b2204c00b845708da11d464d8629254602142068837101e252241bc1990b6910361b483710332090c05a80b700a6009410c895a849b218c3ba885910260d6403c85c92bfa032c00b83692b1e115c1e285e30332081411f840d08da11d464d86292546021405a80b700a6016c00a81ed0c2a1b5c24d8837049a05b40a988f7004a240a41bc9c9004a2522126c2a9033207b4126880f928a03ac4a047578246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c1e282a702ca265c4be86a70d020384286819911d206342948c1111ce196c33b86d711d6161424285590577136c256882b106106361a288ef0e5e23a4a8e83c5054e143429788e114ae13040c688610062118c02381e5120e054411782bb11ca366c46d858d103a23c444b856b11a1063647088ef033200d430388d50bde351c2bf8a231322236c141887101aa499c179822b0c9606324c8c19915c609bc1da91ba920f238400a803108c602742f388e508b6241a430c199252e07b412c8600831b23bc46c88e111a2235447688df031a119c190886092fb0d1434c8a16909b01e403d80c500c60f141538165132e0664949883b8a561ae238ac3bd12810596a7887150bc601e429c8b5b018a51f4376853103060cf435586e700c60f141538199107621340b285b4909b42c48a491c120aa4a3c8e7483ba302408c8b78bbb22251c5603c8539018a58e40c0453980f214e438a87570c22127a38ac063078a031415380d900f614e426081990e2749b406b45398a72031403c871302da018c20f871508aa05bc1e282a700f603dc15282750d391c5629c8063078a031461b82a68e2714e420f8063078a0314153807b0bc600140cc80d701b214ac2608713050621c41af8315026e1b9c9a6861d0c291c4e03d85e325261c4c15186a68a7301e4457834500f6048c092841f020e018c1e280c5054e14344c885290e2a170c4e280e101ee0e64598884d054a1a0438786f5107607d44db89b50a7226e241dc97b12fa25e429cc5850ab2137429c883b10611c5603183c5018a0a9c4c8852d00f222bc1a2807b0bc605b41518714932706444e5499180f222bc1a2807b132208bc3ab8123024a107c03183c5018a0a9c0cc83a9138a05b404e82a30062264c410852e93270d142f181990a564c7c394861d0c0207b44c949cb831e22aa4e2c0c500f6018c03c84550b862b844cbcf0301ed264e04e80a504b91ae635c8c1093230c6c3ab49638526158a494c005044a500248ac4c10a5d243607f88c30f06282ca568910919f0c5430a481b80c6031401b83c509820a9a3f9c55919fd09d629580d8818b01e400285a91b5501ee00b836900c601e41e2807b284e233c15380c50a5e295c13a46c5817622c436288d484eb01ec03c8369284e233c03183c5054e2c8413a4359833234e42d6894084eb01ec03c836106d2509c4678a170586005c48a8063078a0a9c062852f16d612741628607006a0ea40c18359030a0dc42f181990bba2434225872927de192c3778991017624a472f8ae30a963a9c74f8ea9026a334c4cb40c580f601e41b08369284e233c50b82c300c60f1440d407b80c601e41e2807b04ea1bec01b80c50a5216ac153427580f6508c0318079078a001413a8529054e131c2d494a484eb09d416180f70bc6005c353836100f2036445785ab0e5220242e1427580f609d400b806300f20f1416787f3103749f41534663844224e2096c8db11ce234433188f080f70da41b885e300f603dc161812d283a0dd2096c01700f603dc161891500c60f1403c8171054e14341b8827502da566c1b0822901c2181c01a83a91036192c4f4862d025a23544a48941128a24e44588023132504b648a810700f2066450a80bb13da258c1d485e30332182c36b83930fba27244e789c3139627142c6872f025927b61d481991d2e2b8c67449e980f2187424f860b0189206e1e282a70a1a0dc4acd80170c0e00d4156899101761f0c07e81030f0e217c90a8895125218ca03dc01704ea181c01a83a906e2018c03c83c5033201ec2d582a70a5e206c14282c305521c3c3258915283a295c0698991017624a42a58e0d1cbe4bec75349918c0e00d40cc88d5127625045cc88b100462b8a4b1c75701ad24562f186fb0cf1206e03c807b0b8616ac1b085e3002e1c5635388090e5101ee00b82750c0e00d41b8836100c601e42f180c50d4622bc37d82a90b6a206c11481872b3653a403d88ad0e29206e00b85e30d460aa406c85b50c0e00d41d4817514ae206c04e807b0e2a02ec4948ea880f7066403d481b8332005c2f186a3055216d4303837106c2206c04d822b0c4a01ee306860b00f6017c76f8f4d1e0a3c9c7aa924d1e2d206e00b8607006a0ea41b880050c5a02aca2886fd0e2909d603c82c9122a0b240318079078a16ac153927d04e92026225841e84eb01e42d583610bc6005c16286a70e5203dc2e19357010a0b241568369033258c40f6883728ee027404d955904ea23a447788e111ae236c47288dd11b21cbc343839b01d60bf419382351baa202213ac19906d2005c03c85ab06c2178c16286a70e5258c441b80f70b8607b4a3b95590136027403183c5054e14349ab80850592508c156818f12c60c0413a89a91336255c4b78987133e1cbc07582fd046a206c10f87ea84eb01e42d583610e52170c9ab830100c60f141538199050e039c98a903f04ea33a24b1c18f002a0b241628017055a27e44d1899112c625ec39782fd064e08d46f549db935226944ce872f169e267a4afc9f90bd627da494c603174a28dc5d1490d813a566a47cc2c301ad233e2f1859f0b561bb23f9c5e30b5605c435182a8825f0a1c18040cb9c064f6470040c586d20d842f186e70dca04bc173406380f20314031847108fe18f43f987010df619242e480050332032c14183610586) (q (ReplayFast.packedGroup 6 0x34f481e4145833207b446a893d129e2e64160823f1ce104d6256839500b6032c18982670062031403184c9078a066401b926705060b2469e814502a6568c08387570dde059432f80bb0a16152c7538e5f1d1e3a7c253813482cb14342eb80311326018c26480050c16192c387861d0c3e0e9c4ed80ab0902159c0b280bb148a212404588b082cb0e9c018843b168205947358e6f1cee39d42d88e6c82cb0a540e48cef02c9159e1ac8e7b1cfa39fc7028e851d02004425392c0890300c40cc84810ace0d6470f4567852a3e4c7cb8f951c3a3dfc7ce83b51b3d120601881991fca38b47e98fbd1f923e3405d8b9e828b169400280530292060c0c284eb010a1ca40d2861d02890bfe002860d0c1601fa0d2c0310cbe02ec2858b411ac5032e06580dc81fb180441b40cb80b60694457834501960c6c25680c500c6169452a881b01fa005c3e440fd8062066417f86010cbe02ec2858ae301fa265217fc1990c92191417f822e81fb00c40cc86010cbe02ec2a580fd15c639c42b38986834b032c25680630b4a0f142f181a501ba295424083450dda1bec02e448180c61694065805b063650d406e8a550a46069425683c50bc6060c0c2881b00ba105440994990dda1204263843f09ee57f240dc6fb0195202e46a9457129d032e02d84ad0062018c2d283c50bc606643ab80dd0a460a9c0658679002e069437383452a3a0ddc34b87510da207a46bf41a5866e15fa065c0630b4a0f1429182a70eae178c02e86e50dd60d142bf405d8a46032a02dc00500b601f403185a501b2148c20a405b895a018c2d283c50bc6017406b89691016475429182a700b61bac065c48f098e10441c9405b80c616941e2805d0332035c40591d50a460a9c2568031034a016c0628671062a181c1418361030a204c32f80bb0a16032c1058e5e90270014238863d04fe02aa405c0630b4a016c10281c485ff07b416741458c3e02aa02dc14500b6017425680c500c616944ab803105fe24dc0d280d685ff22cc4ad84690a3e0acc2ae8063078a090c8ea92e3020a148c02f8787054e217c23b91e912c9071603183c50df600dcb1a86150a4652220a2c05d028a035a02dc05d095a00c44c980c50bc6066446e88e11156234402d88d7028a236c15782ff038a0dd45b683690e02237c0f488f1063e235439695d3048650ba0e2c23304a2092412a88d519ae209447641458332018c2d283c5000a0c44a13821906c6499c1248255030a00dcac1960d01561304993405b91c222ac23488d10062264c02d80d7034a235405d82b1028906961e28199059221840f492670ce6475202ec05d085e035a0a2cccd0289017608384ad006203140e281a500ba49ac430456785260a544614307833239541058e02847f0a4c14a930e80bb00c44c9894f127a250446a88b111ee1cbc160802308d2051402e8936828b0c0c11f805b0172380c4808e0480bb183430789511286159c18395d300ba05120d2c1c5095a00c42f181c10176181c06581a5101617bc48188bd00ba016c4e1860f12b5202e465891100ba016c4ec860f12cd15ae4d485ef1335069625680310382181c05d80cb038a03140cc8e5f0416069445c88ff12ae0174307899c834b12b401881c10c0e02ec06285e316821a9438781a4838b12b401880c500c6055426481990c0215ac32f80bb0a16152c0658e711cbe0714105882b101647a4409885d11de2374440829503e5202e73880c51336256c5a081b710161c3c40d89729027147c8f4881310c622e43c48293020520ae73880c5134e25945a081b710161c3c4bf881b868a244a409c51f23d2218c3ba87890f7e040c1108aec8cbf00c40cc860103da24f44a088d511622e644a68023257a39c4740886305261e246fa40cb8332032a2b5c1990bc6184cb0686170e020dd493380d68a7314842c3888a895b00141e2806306ca16942928d35054d10be0cc8671002e018ca3c87c9033219cc338875701b10dde34b872882cb197c4a240f1868208aa062c0630d2a03c415486a1115e0cf447c82a280f725145fc865e80f310f41d34063878a066403c806300f6031415381650a560ddc19e86b9054905960b2807b00f21a74781837782ca14e4062807914d603dc22582fb96b62e240c1418d96420a9a0b2c07b018a018c1e282a703320594a9a881b1821059603c807b018a018c1e282a702ca265c34080e10a72143442683452a3a25f40c684ad0a52130417d86d706ee15ac4e743778332230c2f3846303da10bc1bb8b98885f001413f864b04b6182c71880aa85f714e403c884d068a01ec0628063078a0a9c0b2899712fa15fc0c684ad098214a4a8e868101c214340cc82fb0582230c08085e70f12118c0f68887085e27444a094a906ee262c933864a885f179c0cc85e90bde25344a8864b2952499c49d42fb810a27e44e789bd14160bec41581010f021e1c4098755085e1bd404e8981119611a40118d36885f273c4f18b7f08b61634217482b83320ae415e8995129e0354933886103d600542f3890c8aff0b9c186830901ad15ae0cc856b163e035a2b5c3c5063603541178153132a08cc05e80530d92232a256c0790a72178c03d80c500c60f141538165132e25f434080e10a1a0664608865b0cee1b5ca0882bb940227bc2ac89f90b0a121415d418d80f214e42f1807b018a) (ReplayFast.packedGroup 6 0x2d40a086070d8a085c73841a58062069430386c50b1639c20d2c031033210520a2c063010e149401885c70bae0dcc29385230a1a0164029805b033205140d2841583da2e44948860106c2183413f8983116a25cc4bc88d912da008c36041a5806208142f181990c0e1b142c58e5f1d1e004c20a8249122608b4325833b0686021435281a48b17181c17582490c9612ae2858b98828b018c04385250062149c02d8005016a05040a28217842e0bac285862101520dd20a2c063010e149401880b50d8a149c30385c70bae0dcc286805900a6081402d80050332397c7478013082a051422580a8828b092403180870a4a00c405a86c50b8e175c1b985270c0e3a3c0cc8e5f00263a04286805b0bc60dd4713815f2976188402187e701e6051437d83f115c6554a20ac1990c0e1b140188e5f000a029c45a897311b224e4713824300861b248fa414180c6021c2928527006202d4303805b000a10a40548375127212ac175814086eb178c0af87e70e2e183431242eb92e626042f78938842f251449c8621173102d60cc949303d9021e02c805b00c60f142f1800506ea183404380b5027e085c0af8343292e0cd42d08a6f0dd9085e03183c50c52189c934836505da4f7c236960c816b018c1ba860d010e0f1405a83650c021bec2df80170f9201642d082a7042e10e402d8063078a001411683470dbe28e205ac5dd00b1021e02c8063078a021c41b83650bb9021e05a8087005e07e205ac3750c1a016c03183c5000a02d409f815f0c4e1b5c51c413f8152114c3dd40b5810e0dd4306805900a6016c03183c50bc60c741b087170c4e189437d8611066a0cec1b285a10da61bb4352803319c6142c153850108ae123c42c89e5048602d4452875510be02e41758025139902d6a3f870912621a1448f408786ea183402c805300b6066425188b1129a091c04382490df618444a1887f05ae217c042815f254652ec19a926d027d021e4a6846b048e016c48b8939010e02d43b6927f0f32105436c86d7127e252c2c58117274d1056a3f895286eb0dd41e2878313be0a9a1bac78306ea01621bbc5e30dca22743734375882a184a02cc05b078a178c00283750c1e18443c1805906ee16ec15385bd015218a43f3815e8b7706640318523006e159c06c92672b4d159ea77806286ef066412995590e1a569c188856680b30dd430885bb06ee19cc01a80588ce70ddc1ba86110f06016c03183c50bc6001433983f30dca1bac19c87291226029c409437786ea18442f18b5524e60ddc3754673800a016c054822d06ea18442dd860f00c6178c30280c5002e149c36986d1006e1a5c33983770dc916ee03185250b75204e23684550eaf139c153437780c606641ba86110f061d5c40995a706c60ddc02d83172ab20924128860f0b960312409c3750c22178c3728be70dcd1e0e03185e30b3235423abc56706ea0f1439bc413054d1c361ba8611078a178c129847916da1cdc15345bb80c60f142f184750b963544153456780c6148c06f43758332018c2f183750c1a09545b48b6d2b4e0d7c37586e70b76159c23f86fd945a03622ddc61f1225159e2f186e70e6e016c03183c5000a029c1fe85bd0c3a0a9c22a84e70e51150625589271182021c4bb44ad94aa30421bac1992c1a178c309831906ea499c1e2849f02a6035a217c5411c5107e60cc890a828307e471340c58c0a00cc0cc80c50a1609cc87b40c58c0a00140538917116224e45cc8bd681830314309405b8ace016c03185a5078a001421784ad00c6148c060812501b104b6552812d01fe1e0c928880d0282240c48288671211030603185250a4e175c2b380c1095a16ec02d85a50bc600140c2951d06c20d8c37380d107fa118c32fc60b0c01159e02d81510aa612b602d80630b4a0f145d38473054e148c06c83c500c6169402d80c1174e11cc21d80751ab910ee06780cd04ae1732060c0c100c610ec291805b013a001406c807507f90306031843b0a46178c29380c10cee06642568369182112b6031843b0a46030406c83c50eae054a062c19906325562060c0c500c610ec06086d70db2148c0cc95831821031602d8063087616942eb83c50a460dc406994fb0b990306031843b0a4a16942938523078a03142e680c10c0253ec23140c180b6031406080630b4a10ec1e285cd013a026c31685d70a46066432581e7006e3042062c05b013a026c3168063087614942d285d706e6149c29180c5026a096c325848182ca037209ac5e30d4a18b41d381990c0204d221dc05b013a018c2d283c5000a10be14782a6826b07b437e8953127a253c5cc868523ad032e23f935080f31a5c284405b80c616941e285e30332016c065831301aa01e400b8527085e19c415389690dce0d141bb951d0ea208ba03cc1990196016c189807906c200dc1414079895a00c4065816500b60c4c06280630b4a0f142f18079115e1a944b48153030a1b9c029808505fe069203cc4ad0062032c0b2805b0626031403185a5078a01e467c943f054e054c0c1818500a652c404287290f4e187c0d24079895a00c40cc80cb02ca07b436280630b4a04d421d84810b4a0f141538ce300f257f427f81868903140438788ac88770e5403185a5078a0a9c21d819903da031400289410e1a27540a2443b833207b42a58e8112822e64a028d2a82cb))) (q (ReplayFast.packedGroup 6 0xa341489142833b255c0ce8986810f43440ea80868b7f066466c8d768a9300cc2a480c310b5162e31384710c59159e02e80590c7a224431245518bc62ce2217c07b00ba016c031819901e610bc60885230ace16842d185bb09ce1544316456780ba018c1e285e319c60a9c2848d7f0e1e5402273c783061e16ea256c31b06ed10be00b82ce85cb1884a2d407b80ba018c2f1819900f60d8438b833b06661b9c313862d0b7611c4256407b81ba018c29183c5000a035c03d8693098d021e51190e50f72430203dc06300ba01ec2f18a5f0726021c35083770c16108c9918624810f018c280934b0b4216642e9407b99c6139c27482a880bb018c02e80bd2a6219241b082e50b1619241b8836104560174162836900c602f42df805900b60f14002807b010e185c325860706ca184405785bb019e4d3c17340878456016402d8063078a001404380af26ea033cacd85cd00ea172caed85ba810f168452a80dc80f719241e2858b06e20d84115805d058a018c05e85bf00b2016c017807b0c16180c04385a10ace0a9a043c005014e06642a081f9010e3e2c7ef826f127501ee02d864906e20d841158005014e0174162802f0b160da403195310b7e01641e286170c96181c1b285250a820a9c2cc85bb05ce041c03d842f0169162e324837106c208ac02e82c5017a018c2df805900b606643f6828b105219cc06586ed0c2e11ec23886c50a8207e470d893b0b1624e2376c60b08ea0312339c64906c2018c02e95310ce51926031805d2a6216fc02c805b078a1bb41b1834b054a13f427582a706c6066432480cb0c2e11d464d803108da07b441980c48ddb017402c80630bc606643b6822f066616ec37386ed095a1f9c3e48825074e1b8e23686e2904b172c40dc47b0c2d1f9e0318199091e30423e4c5d729220a8428047bb8b2e05aa3b6c05d017a203c02e835f0ce702f4172c37701ad02f603185e30332499c16192f114520a0c35083150dcd017602c8063078a00140cc805d06ca1684172867300fe11cc1538523017a037460892670592566a05ec673078a018c02e83650b42016400282e500fe11cc1539477017a149c3b681652b02185a3b6c05d00b20014172867300fe018c2d083c508e61c4ea7782a68e1b027c11646738ce60f14031805d05ca168402c86e303491bf60cc824b03d20d8411546e388e2185a339c2e500b22a2c17283c50ce51b2615386c18a463042339c49f02a50b96031805d0b420f141b2805b000a066423682a70a46149c3398421288e0fcc09c82e5182203741b882c91a7a08ac32585cd01a60312339c06300ba16841e2846d0349017602c805b00c6178c002819900ba08b441980a906c20cd41a186ed019628b4608405d883e01722c5cb59285502d60cc8f8a810f06647c0942b1a4625b202ec00500b602bc03183c5033202d42dd805d010e150423f83ed04b61844153864b0a46149c30381e71821021e002805b015e01640cc80871f0250ac4aa820b0bba3b02043c0b5000a016c05780590b15017605a800500b602bc02c805d010e162e7bb82df12b207dc4b84087800a016c0578faa80bb02d42dd805b00c60f142a0861100ba021c00b85270f921b4c1a3860504ae08ba043c3c500c602d42dd805b0a82184402c81990c02021c12b81eb0592162c30b8dbb01ad162e02d806300b202d41e285bb0a82184402e808704ae18040cc81eb059207b42f186eb0b1603245b5458b945a0372043c60106ea150400280af033212ac2c5808724ce00d49ba405d80b2233c1b483c500c602d42dd805b0a8218441ba80590bc6021c33985270f920a9c37386ed00ba40ba339c36906d6066430081eb0956162a308c52508fa0a9a2ddc0630bc61664708458b843a06644b88d2304be434205ac00500b6018c2f188cd0d2610042a386e3016a104c5df40b58a4e1a94079945a810f25b44c7808d1239016602d8063078a178c002819900b2021c03b8073016a149423e82a70b32168c3c186ed0266183418c82e72c1a0d843894415852a0a5c8094375923e267c046896e816b01640438073016a0dd4231926b00690dd602c8087016a03240398063078a06641ba86010a4e0a9c464878286eb016404380b5019201cc03183c50c1a1e0c0d240b580b2021c05a930106ea02fc03980630bc6066420a891306c20cd41a187e70df61bb49368a2d01bd105605a808726020dd402c80bf00e6018c2f184150c1a187c37e86e4882b016404380bf00e6018c1e292ff0b4606921bac375045902d602c808704a6016c03184c9082a0fb406880b50282181423986290b1607e449c458b83f225140468916882b0164043807300b6018c1e28005105202bc2d081a5854e051629180d8816b01dc1c98253040a06641f680d108e60e9c31480b4828306640f68b91002e180205ace291f163e6c7dc8fc5038e0fa49b8937e810f016c03180870bae148c29385250062050405a8481043606640f68bcf018902d602d80050282086c0538063010e14940188527016a181c36281a5042e12ac0a2860f07f9085e1108e26834b018c0438525006202d436285270c0e016c00281410436029c7388e1d0a8212ac0a2c063010e149c29180590bc600140cc860d0c3a19dc30786e50dce01f444e83611821050603180870a4a00c429385230bae016c0028145034a) (q (ReplayFast.packedGroup 6 0x35a14ec29d05321dfc95a45cf8b9e4752376c22128dd1b7e00985ca8db30ed4b1346c19e9e1b0436c87b70f6a20043e783a10852107c77793e91e411b66b198f208d97014434946c989a2491a360c4c909a253c47a040ef82ae134c07746bf804a49c2254c0510aa604e21d8c4a907620e2a332c72d0e5e1992350d20718f919f61058d828ce7071c2e5464d9272001a2d9c2c90b6505a62ca816880ef01dc9fe46498a3e14545e6404d809a02ba22cc2c508b1191e23c80cc8c8719f430d849d15e518de2108b5c80930124a8f45d38086554a2e5c0430ee516feac283ff0b77107415345af88920a9a2c5c34b297515fe022803f1dd515c622382a68acf08040fd93688aa30a540e4920b2759069614981a48a3b3ee4110912085cf14ec153410f8d6e0b9c353833f021d143e012929e89cf13fca4e84c581ea16a453544ad8e4e194c39444a39d8e082c7c34459849607a20b0c57102c110c628d8e5a885f143c3f94111856604420c8c19114390dde26080dc86bb0a6439a434f869e1312041d319010509ce0cd827286b300345cd409180120242166c2cd0d7d00762e4801c831311a40c4434f81c2571a18ad4d5036904f64f9813c860b16ac5b143038a2a1e5a17fc52d14e10bf619887ba85cf1934ad442e5849e57e20e7c013039d0abe009838a852314a45a6427780162c0a12ec47d005a582a120d237037508f698580070062012ca2441c5807e000a0d2c2972249067e29382a6833b0d0419d80f281ab00c4231870d0c42180205ec0150046009c98088611161028602d88d311c2239c56e88f30d96238a043c2b3058226a202bc2a911a6015c46e406380ae248a02ec017296901662d085a30c590096012806300b21664a47405980b20714012405b8316063c4694025804a0174031819900b6021c29392330aa20d2c162949303d5021e04380a1033d021e02d80a1004a017403185a100f613f431685fb24a6154202dc19d01420354012805d00b6018c12080bd034a08f42c185a10b321e0c03d862d04b20cd4114860b010e0b9a06ac35f095902f603185250142009402e8199292607b405e862508c600c46858626817b00940cc806300ba524c291825912c10286012805d00b6018c1e285a30e2e1c3c0508371059202f2050c06300ba1c3c01285a303321b041e28199054e27c4050864303da092c06a86288483005c9d940bd817a1c4a11ec3c5000a0a9c11a81d50b1508d621f883d027d075619a92aa833b00940ce853701ad0676031819d028a06962dd819f878a159c153419d80b616ec012805d00c60f1438b870f034a0f140cc80bd06e2190c12589f10c5207b406ac36508c502f62eb95ff078a0014079819d19c61422050c19913e207aa012c05d00b6018c2f18199004a02f4050828310e20c5437586e70e1e03520adc72d0e5e282a06ac0f30e963042050c0250142066405e926700ba016402d8063078a00141b082ad002e154407985cd01aa067469e815b03aa255c49e856b11ba347c1f88e811ce2397c0cf87d683ab062c02c832900ae250449b894f11aa147439780e302021e240ea835d060a0bdc4a886d9127d07561208235129a187c49c405783320fc402b80e30b5a23bc4708297052623f20adc0f3122e056c48f419d86ca149430882a7015211eca60415b91a634f449183f1004e015a06ac02501420f1403185cd00b602f4079805d002e154415680d50b5e056c48b8931126a247c46986850b260cac384892711460d943c28a9d1245056e1e285950b2e279c4a989ad11e60d940718d3d04ed035601280a1078a018c2e6805d06c2066493380d5010a08a4313862d07da11c41538523028a0ddc17f860b093e511a06ac05d004a02f4156801701aa056c05083c500c6173402d80f306d20d8402c819d020e0b9c2b382a706f2143429281d512a626b447980e307e107560c5833128fe05ac451878503aa038c68f810483ab235446b88df047a0bdc3f440d5804a02841e280630b9a016c05e80f300ba005c2a882ad00b2178c48c8917126224d448f88d3047a1a14195818f0a421fa492a830505ee0c0c4518933124223d444087850dbe035458e810106f2126449782e5114106760ad81692aaa0ca44d6415b8f3a1e843c288a728fe28344d688f301c6148408040a18332499c02e805b00c6160c2d085990b461e0c2dd807b0c5a19c419a82290c1615fc043c085020e028449289dd1b5251fa012c05d00b2016c03183c5004a0d9404385830b32168c3c185bb09ce01ec3168335049e12ec305822f05ce08a40ad82ad020e0214050819d1319028605081d502d21e7c3d08817114e1c2c21889e68143249c496855b0862028440a41d583160d3c19889e7141a280c22c888b0a4223ca0cec92512ba27744a1818b05fa0cc4378408780c6009429283c500b20a9c23a881a804b0174217863f004a10bc1b8805d00c60f140cc86c900f716842d18624804b10bc1b8836300f6017402c805b00c613242f184570b92175c6bf85490c861d4467186d30956216c2a8825d0a02086c52f8087033a07544c3898b116e00945a041d583320bf4571864712b5067649d82fd126d021e44a8087127a24ec4a08917129e22c425182af065236d2043c4ab0b02021c15882bf1351021e44a81990f8618dc43285bf249e021c0ce8b4106b2) (ReplayFast.packedGroup 6 0x18a42fc48c38c5a17e237cc0f5294e03ca2fcc069004a0b7c859441b80d20b7c0128ff4826b1be44bd410f80d2009417783c50bc6001420088c30aaa311c2ce859f075603d408786ab026a0c044db89a305be0d3a09ac10f026a009400288c3188e10041e285550b3e03d4034883d0bf1043e09a8025000a230c6238401078a15542cf80f5075616742e385c907fa178c0cc82a906961a8ca5d80170c5a0a8c1af85d30a82033c20d8bbd021e23422fcc025000a311c1d58401078a15542ce85c70b920ff42f188d7045a4c5c9518625148e17e435588e58b6a417246bc62d11a7009482b48d1898e0a0c06e4797804a452a09ac00507fa1e5c0188401078a009446185550b9204d412b8aa8907b344c149843315651e5e09a8025000a230c20083c50aaa167c2ce85c903324a84316960b0a82174e0128fe2826b009400288c3188e10041e285550b3e03d42ce85c70b920ff42f180350ba603341f6883d2b36106c302837106961aac36881348ba700d401280051186311c20083c50aaa167c07a86c50ba618140128005188e0eac20083c50aaa167c29882f10c76234411685411c31174e3628035004a00144618c4708020f142aa859f01ea0eac2ce853100d2066417888d10bba38643cb8541039e08b498b92a30c4a2dac523826712d6174c5f548d180d2009494e8e8b1cd638dcab08e8c9187001420083fd0a86230c39b48cf8d8a385a461c00507fa0f142598b44918333dc4cf48bd964216ba0c6c479031922ce0029464915f4de40a24825800a06649d88031104922b6002836304b64ec2450d1e7054d17e62fc841907cd227e3429116913b180430386210dfa1c34018489792ea25e41bf89728e1f0014237870e912b178c0028a41093521c61e28395072e149458c437b804a2dda034c02503324364034800f00263ca48af800506f501a601280691e5221c42ee859b2bd121c6012887100d23ca41e285552bd121c601280691e52422c88c80050bba57a421084290a8621c47d8889f2052224c1e4918291271394445ca6b01e921c60128637230501a6012908b00d2457c4458393004a21c40229119033243641558e8907c245f4448d1f72711222e01280690832457a034c0252116222c2018199004a436443880450e7647d413380689117009488c819921b221c4845804505563a241e2800507fe0ff42cd855525ae009443891190332436400287ab034e4e240e0917d230658141f283c890e3066410590d890cf08549da4865863650d242cc3390e4d21361fd8571886e15c2424c47b242916be21c85ae8bab013c178439187221752415c47f015512c625a82e7054e1dfc24d43c987fa0ffc21b82e6872312c41e483908bab4f2441584410ba920f623c8b509063026ca21482da1460b7c8b544ed813a00c21d1c82d09da138440d8435074650341c8482d89da138440d882ba7920b9c1fd482586c207a23abc19903d90b2e16593b289f313e43ab40df975a037a1edc3db054d1ca614c87289037105ca4241158a62045240ac025112514f632b853d27c51fce0ca8419279228b41fd83a324291fa602882f08f07106455885dc8eff16642d083fa8daf013c9f545d59bde0a9a2b9d4a70cda03ca2acc42307b60e4a29dc559024d110e27482a6871f563c3c183a883df0f340f7411b888601641d584e909f60e9c9cd86d708f60a9c20e83fb289615cc06c405995ce0e3c2218abb02361dfc20083fb00a20e9c5928525099214ec81a873709f2016410d91ad21323efc0ab9349224d14ee221841907f51416008800d1bf9046e08d80510cfd046e2798483071e110c55d8b250992311c1d383ad0a4a001429d80390baa3fd47be94e10e8a209c3fb9353216a046c838945f08060fec59485990a09046e9a990b5161242dc8458489052e127408d45d58a760e3c0088ef68a770e3c279853b00223b840008f288a7713cc221853b164a0fec29884c926c114ee022844308061752279c4430efe1004025853b09e60e3cab584430efe0fec20083a70a760eb4201805109e60e3c55d83890fee42acaca8fd48eff13cc1c7867f00a22c942cc85550ae64a5236bc38f088618a4312877f1be515b60088ee085cf150c173453b89e614ec20c838f233914ee279838f08860fec5928599137e15b40ca919c89e70e3c22183a7164a149427984ed0e6e0fec29d86d7054d1cde20e87368daf11ec940438f88862aec1c783fb0a8e14fc1d38b250a4a0a9c23d86290c4a1c5c36b815f0c311f9e3f3800f001239623f3cefd0016381a3e4d5cf1cfd1f0e7d1822122151eee70f82211cd11e5e7198e6f000239222ddd345045d0e3e221841f15ce0e9c592852508ea0e3c2dd85c523a9177e1d383ab09f62c621c7c3a7071e177a33ec00b0cf91e4eae7908e8bbf0e9ca2085df052215d427685a328c2131a3c1c3d3054d1dfe03d8b248ee7416c25390488edb00d406947518582040a3a5c52701ed1cd629180f88e5b092c0f541d384a2377a084c52111021e1408481d30209050e2908143105a1e4c0e9940e8463013c5ae8061089615bc11880af02f61552394c15704422ba2387cb270a520a9a1e0c0411d7d09de3fb945c83a3211490283c103a209dc51d4413886a104a384c4a709aa4be2209c41307f91bc626493a4818f00c401a8257012e07ac1b082c9018e)))) (q (q (ReplayFast.packedGroup 6 0x57fc00b82c3127e00bc4de8269131200841a4826b1cc908fe01282ef017a26dc0028217025201740528971067a53fc4e0832f0b1e027445d82390b5202141e285e30d0252ac0eb89af08d2008c2e080b6842f045c01282ef017a26dc02e8085000a54e42c8821729fe270419882fd0f42229c6d782dc842f009417780bd136e0014a9c8591022e0174042831d067e05ac4e087a1114e1d020c6c2a90bc62d6c19e86a3002e0a8a0bcc005042e02ba08bc02505de01a408b8293133201741e2800502f2063420085550b3e22cc10bc33b10650636070802505de01a408b829313320aa405e85e32956005c151833d01c905e6070802505de01a408b829313320aa405e805d078a178c24b81790b5e14aca5541798bc6126c2a1805d078a00140c6411781c2009417780bd136e01741e28005022e05e410b818d87fa063409d4217817a178c0708179092e009417789b700ba0f1400285af0a5604a4a5580e7055226620bcc05d017a009417789b7022e58e41e285e3000a0664180855511ee1004153811d912652aa08bd6390bc6001422484010a86167c2ce88b306024abc41940bd804a0bbc05e8971022e16842d28833067626642d189c1000a54e4198858300ba0214034870b2296229c14987a105f9045e01282ef017a25c402e83c5022e0a9c08e847f08fa030c37e893f0c0a07e208ec02505de047405e897100ba02141e28005027602a445d81790b1209fc2e6893f025226ec0108de10bce07e208ec3c5022e16bc02e4117804a0bbc05e8971169627040348005033214342938525025226f44d782c1022e26641958111023a1c3437a889d117600c4a9c94d1004607b407184ab047e38ca08ec02505de001409480bd12e22d2c4e0811713320cac088805d027620c4419835f115e0ff208bc02505de02f44b8833b023902f602e8085004a0bbc002821b017a529c34a89c12a72043c2868527025226f416081170552038417e81518f2a1e7208bc0bd00ba086c0028695015e043c08e835f004a148c2d080a7078a045a08ec523023a339c151411d8a4613ac675411789c615541ff937901b1043e1e28005015e20a42d082a6817b009417788df004a0bbc4cc8327043601741e2810f01e636cc0bc95c91382044405e82a682230384034802505de143427484eb0a46149c2928871137a26bc3428111239246b415983b5076608fa088c111224a0ed4898410f804a0bbc4cc806911a60a4c3cb40bd800a1b5c21c84790155017601282ef000a017408b94c9023a04a4a9c81511332038c05e822d12e23d941109480817b00941778005023a04a402e8117299254e40a8899901c6043c1e28365135e16842f18437054e149c10b89712546558c06a80bd0d4a34047194217804a0bbc08e8117078a043c2d08437054e148c4da852706ca4c8c002867f02520174a64953902a2266407189af00d2085c283889b112a0a541f9900b06fe26c210bc9bd0bc61a04352861d137608ec2334151804a0bbc002811d0252043c1e2811706ca26bc28f805d299254e42d094a70b160aa434d89c112e21a044de832f0b2e0b040a8843724aa0a9c4518523110226d435885190cb61d4c534898882a3047401282ef00ba162c4b882a9021e0f1408b8365135e1684002881307fe0e4c4d88555091e14741bf89b4823b045c264805d021e10a40348025078a001420d82df042e23e41499355105a19fc21a84f9045a0b5208bc05d021e045c2d48447045a047447e841a823b043c08b8447045a16a402e802505de03944b88f6504421e5a08bc05d021e009417785e3000a29ac02d8151022e120c44a84970a620fcc3878393121626dca9c89b101ca26bc81a802505de0014094805d00d23fd40129041008a0e042308025076a48ec3a187d10f1a04742b48357241240621abc5910a2a136cad8883906ae4b3c181490b94d6017420d81850b1623f609a821780d2009416f88fc822f0544535805d004a0bbc1e288f70aaa0a9c10b84430b16242c09a80e5105a235c26989f51256045c47e48d780d2009446b40e5800a0394094490b80ba043c0a883c511ee0a9c10b84430b16009422a82ef083625c400281290d02178c48386a3137a187438e89bb054608ec1618467135e1c3c06e446788ce17a4a3849078332224e00b883a8887178c0cc931f0d4e005c35c4217804a0544535805d00d20bbc1548185083626644db8301052a41720c2cd13086623a20a8ca6b00ba043c01282ef078a178c0028b25075208b40eb94a30e420aa42da85f9025225c4689889a80bb043c262810f078a168402e84350885017608785a1078a05442e68365099210a4449847308e223dc362860509ee01742558e711d2e085c5a0935482a3043c2d0890701e606141b18361078a0d940cc81e902a200c2483c10f078a0d9426484291126175c2398471086a23dc01884f7120e0b1494b83632bfd241e01882850c0a1b14a2684ab1ce23a5c10b93549127043c2d083c5054e224c08785a1078a00942aa82a70a46241a484d2390379241e1e295e923a903964db80e52a71241609489af004622ea481c6c5120312ac75548fd91f208847be48f9804a420a47bc025078a00142e485552b0923d62f194f691e301a401282ef0bc61aac07d841b11e2268c1a7890f125523c6034802509a6235e16f90aa91a3) (q (ReplayFast.packedGroup 6 0x8fca2886a302d6181ca4f85290bc23c0a0b5c66b01ed04fe002805d02520084088841b015e0f1407280eb054e0094275866d118504a602e844b022f17e4010411180ba03ac0108025022e10a408896391059045e070802100ba001405782fb0bf1044609d8069052603841e2805d01ca03ac1538021000a044426484d311ae33b408b80af031a29f208bc05d01c222b405e80250bc6112ca5595810552181c0c2809d1049044609d839900d20a4c07083c500ba039407582a7017a008401280050252531c0e08155015e045c08884e319da4c8c15480350c0e4a744cd82df1c9904ee010806905be23e2094c2931211045e02e80e5017a03ac00280af022200941e282a70aaa148c5a283fe822300942f181110c3a52ac39041118042178c35180f508360426154818481d70174010800501d602bc22985f881d70084a7485f8817b008405e85f881cb0014238882a817b0174002811700ba1e9c01283c50bc653a4153852b0a4e125c09d402180ba009417783c50bc6001401080bd01ca042438d871d01d61e9c1538111137618740578b5b09d625f43bb411180420174075862f089618a2075c02501ca008405e81090e3a1c6c2f181110eee25f401282ef0042042431189b3022226dc2c680bd0e36178c072871d0eee266402e8085078a0014a9c832901d205ac3cf881701d626bc2969409054d044601282ef0042042431189b30c3e26ec22e80bd0e3603944cc868100ba02141e280050d2e26f415a81112a7202a42ca8611135e07cca33887c8223009408480210c4600141828c468213009417780e5133202f4340802100ba178c00289c10d4a1cac088832b002e25c41128227045e0bcc084809b014a22ec09489b30c4a495c2fd893f13260acc45482430fd5042601282ef138204444b880e50bc602f435286ab0a4e008402e83c5000a04fc11a809f054e13bc62340e5817a1a0402e8085004a0bbc00280e5069a0d540bc89bd0306529c34a89c12a7204442cb897124aa228c45387a105fa0384929893f021204a20bcc0bd004a0bbc34c81791381060e07280bd0042009417785e30d5a1a8c0c195630c3a25c411d89ba830702f401085e30d5a1a8c38e80e500ba009417780050306063415180af058a187c49f82451375060e01282ef136602f401085e30d5a1a8c4db851301ca1a0402e808501c20a7c10b89af0316060c07a418b846606644b88629046e24fc2fe81ea8307008402e802505de187c04d89bb048e22ea072c0bd0d02008401282ef000a06640c189c1294e1a644db89bd01ca2d6c094829f0316188c30f89b313761174a3885e70bd61cb449f418b96b6038428980bd00421c6c340805d010a009417783c50f4e0a9c0c589b3042e26bc6768230842f16341cd80eb106a13720c5c02108960172072c02505de02f40c189c1294e008438e88fb000a00941779539017a060c4e08699137a529c4db86810042017404282ad058a04a4072893f03160cb44b886230c3e26cc4dd845d0e61062e2c8816b0f3a1e144354183817a1a04010805d010a01a401282ef0bc60014383872b022225c41138179137a1a8c34a95390316165c19892551146229c93f88810f420bf407082a3055a0b0c3ef8129131209b43a641798042017401282ef022225c411380bd0d02021400280170d360a8c4db80e10b1e05e40bd9539066256d20bcc707004201741e285e3000a05e424d84970a5616bc1fe82e708ee18920bcc05d004200941e2813b8aaa0182088c70700421d6402e40bd8042017401280bd0cda18e405e802100ba01a401282ef0bc60d0408880e10552060c4cc85a50b3e0a4c4db935709360c02088c02505de02f402e80a51366026c45d845f010a00140888f030cd604a400b893f137a090c1f54111804a0bbc05e805d014a26cc04d866d138202141e28005133205e409d8217054e527c4d78111136e06bc2ec80ea8223009417780bd0cda27041958005022204a210bc025017a19b402e80a5004218940028d6882f336b405ec021004a0bbc00280bd138205e43118d571be505e6002802100ba045e22580ae817b001401282ef2a7201740428597066202f408b899905520384aba4117800a009417795390662165c02e808500d20a5caba40bd800a009417795390662165c02e808500d2495445387a105fa0384154899905264542010c05d004a0bbc05e89b7022e085c010827f0e4227041348179133203ec344905484d30094177802104fe1c844e080bd136e0b541348689002e3c0c4cc42d5804200948f1427f8042085c08b802505de02f44db805d04fe266416a89c10d120dfc0bd905c86ff009405e821704fe045c1abc0fb20ad0b5601280050b561c8c1a180ae8043085c05e805d0bc60014010827f0d5616ac38f8833015d09fe02e817902f60632010c681004a0bbc10b80bd00ba02142f18005033208fc35586a302f20cf409482d510622ab413f88bb127e00bc4dd80211ce639840e48de085ab0094177805d042e08fc4e080bd136e26cc2c68085078a00144b880ab065e4954452881701d626bc23e852d054d08fe01280050e4e2d2c5134217842e08fa135c72f04de09acae5423f804a02f408b80f720ad085e08b802505de02f44db805d00d200140cc8217014a027419e8971117653fc11c89c102521cac197823f054a) (ReplayFast.packedGroup 6 0x41c012805d12e225cc46c84ed0a3e043c48d852713020b0405e8463292621644c2955526121e7205ec0250221017604f8030805b02f402e843f08e211b421e84730726045c37e80eb0d8a00b208bc97312de22d4016802311b10176b1c805c82230d841b482e8813700940528af080bb0f142d082a70a46149c05e80c3013625c44cc809f00b9026e2f183c50b420a9c291809b0a0e1264010812b0289026e1e285a1054e148c2939323017a030c01285e309f21a94ab1897112e625bca18809b0c3a180468840bd804a0f14154869b017a13e4088833305d20da415140bd88e210f405e40c385a258e406182a90d3604240888471017b11cc371860102821b1405e411182120d2c154869b004a529c2d083c5054e14342918111022e04fc19d889d0d8a0b9405e411785521a04010800512e6260446c80a7116a0b040b9846900460a8c40382c505d504460428021020e001404f809d01a625cc4c2891b12f204c402980752aaa25d444b879b08c21584406840a82130d2c154869b0d020094a5380850042041c0cc84ed006a00c49649253058a07ac2398a2d130223644c2891b0bce271c160955511121aca061c3c5018616ba075c031033225bc4cd88dd11721bf4011893d0c0a1f7474b40c3ac7201a40cc85270a46026c4b7899b11ba027c44e8031117253440f68023017b12ac74b409b80ba027c04e88d901c6246a034c02520810176018802d0d8a12043ab402d9cfa0a4c71c4021804a0f14034805d004204ec05e821b005a10a404f809b08360a4c06180eb09924d54416843d09f20aa401888b913362374011811081d7030c09d80690042026c20d829300ba02f40168429043600941e283a9105a4d5426988bd11ad030e09d80690042026c20d8293017a017401680a50852086c01283c50bc60eb41b29231105a113c22881d72946042204dc0bd00ba00b405283c501360d9407a409b80ba02f4016809f085204a410d813b0042009467d882d0136132453a81c1038e00cc088409b80ba02f401680a501e900b605e8021004a026c01683a7105a030c19d80eb022e04f427e95ff054a00d400b81110c0e0ef4090413d80ba026c075817b01e9045e02e80c3013603ac0bd82850042009401683a7105a02f410d816b027503ae05e80c306760084012802d074e20b4094813b0546494c00b80350c0e044409081c70e29030e09d8021004a00b41d3882d013601a400280c308360a4c68288c08187009404d805d000a05ec07d84f1188d00b604d8129027600840348025075a00b40e481c7024204441f09549253a20b40618285052636cc20d40c3827604a400980bd043600140df920d0f6d00b604d80bd00ba00140cc80c3005a494c22c817b26b100b606180bd075a026c10d813b0042017404280691b66106c14981b911ba1ebc42280eb055a005c4d48521022e044408281e7005a1e1c09088b90eaa1efc2fa411781d604ec0348021018602f404d8db308360a4c10d81b90f6e1d841d6812900ba00540058ccf005602c46d340eb8252008406180bd0496026c6d9841b027601a4149821b03721ed43e78b0711ba0eb40128199252e07ac00a95490bfe20b44d494690f72144c3f040c3813604ec010805d010a01a44a280eb122e0c8c061828505260a54715841b0f4203ec45385a324ae254a061c09b01d6030c08b88cd075a171c05e821b0276008401283c5127a04f420d85df105a05aeab287b8827b02f410d813b004200942f180e105520a8c0dc95110e36005c3db882d1ba61a8a075c13b00420174034817b0b4a106c0c682931279030e05e802100ba089c2fc409b825202f410d813b00ba001408b8227013604845bd87b50f9e030c07583fc818704ec04d81210252072406180bd00ba045c1138021004a0e9c4a0882d07660ef46aa929d027a0442075c069078a11d414882a70a4a03ac9e680dc827b15241b9412986f60082090c02100d2009416f90ae82230084034802505be394a075c13b004203ac03440c3813602f402e8117044e089409d802100d206640f582c5018603ae50b811081870f1406182a7017a017408b8225013606640f582c929dd030e05e805d022e089404d819903d60b143ab81c1044e086c09d8021004a00141e880c3105a02a401881bb142e0eb46e987b6813702f402e8117044e086c09d8021004a0f1404d81c101d60a9c2db83cf0e4a20b40dd87b7100204a400b86990d2e285c09041298c8200942f1813d0c020b141d693e70eed03ae04d80bd00ba045c11380eb0c7604a209fc5e30d461a9427592528253009431286010d7a1c92075c0250bc6066429685fd07ca149431284590eed026e01283c5000a026c00b828b0c0e0a9c67685550801026e05e805d022e089c11283c5000a066411780eb01360bec09482a70c8235fc23a8b791bd104a605e805d044e04a430385270d7a0a9450b41298bc614b4a4f85250c063c0c30f86a281d702f402e8117044e0f1400280a902520a9c07582a5054613ac07a412988fa35fa075c13b004201a40758527022303d441e841a81d702f40108025078a180c303861f07a6184467688f1105902f601080bd0252234205ec02100ba00941e280e501d60a9c088841b027e02f45908230817b0084094813f000a0174055825b015e044420d83c501ca03ac15380bd0bc6))) (q (ReplayFast.packedGroup 6 0x582053c6c5021e021401a802d004200941e285e3000a06640858111014e05cc0ba81350d4e1aac00b94ff0f4e121a09ac6c5006a02ec49e896f1336237411b82bd0a3e11a41a84111821e00d401680250bc6558c05294d10d56061405d81111c79043e01a802d004a178c08786c5026a08b4ab1858b0c421aac30280bb0222040a09ac035021e1b140168025026a11c409e81510c0e058c0b5c1851c89058e00b83c5033216a40b0c4cb054d054609e813508e200d408786c5005a0ea41e28199020604fc0b18185017616a449e856b13360a9c29583950fb904fe362803517d638cc3318e16827b04d4238802d07520f142f18199055203ac03182a708aa187444986a2826b00d408786c5005a0ea401286050242040c00b8151027e175c23686d1072605840b182a3067a04f409a41638bc61aac2e1818482c31b1401a8beb1c7251ac71b4151802e178c2e385a700c61b4407586aa827f00d408786c50c0a040c090802d075200941e282a708aa189c55e844301760442087c02d075200941e28473260203441f6836306d60d2c1748063054e115431384430e49018e01080050b3616a409c4047804a178c22a87770c4d00b601083c50b4200b408782a70a46011c0168063078a168408782a7006a149c3038a8d0d8a0484a68810305d6009409ece790f7606641108e171c360db471041218d8a00d43038120821f175c08741218956040a087c3c50b420a9c0108005086a28e42a78502821319c42de40638b420f1403182a708e211b423980310282185a031c02d0b4200841e285d70a4e148c64a80dd08760b24018886080bb00840028131068e042202bc97311b2008c45a4047992a10ea016c021004a0664016821b00ae0aa41a594a70d3603ac340805d058a07a400a804709da043c964850d0a460fcc608865b01421f845068931139e27bc5e589d880bb015c154869b069600b410d85a100420f14002805d054e148ca7782c3054605cc0538c950ed90176303803508e211cc25586c50205015e2d083c500c61734031801500ae1a0402e802d043602142d08021004a0f142f18199024203942fd8a8f054e1a942f3850d0a461874276943125920fcc608865b027a238446e88ef11ce0ad4359888711c62044204413d8042041c3f08931013626a2090c06300ba16841e28121054e149c30084628243018c02b805d005a086c0108025033210fc236843d292220a40b994ff0cea178c352846d0042079435b822f029604841e38616824300840128005026e123c0b085bc80c70f1403185270b5d04464cd893d0bda269a031c05700ba00b410d80250bc61a94430860700c6240401280e50c3a192c1b18b7482070094755406380ba21843038057005a086c54683c50d8a04ec239809d09f2018c0818941122e038c35d8d108207009c1f880e31245018e30388e111de335c46a85ef223e0ed4895405780ba00b404285a1078a0444153850d0a4e040c4308607024204a409d832700c6015c46a406390c204ec3038021020e021c031891701c605440b14063804e018a09dcd1f11b904a63038025017624f42b58eaa824301741e285a102220a9c293810310c200b4042809d0d8a04841cc80bb127a08dc09440bb9a0202ec7344129933626a449e81891171048629180210bc6141c24c8125028904260a6822e82070f142d08111054e149c02e802d0436009423184ed0c02040c0848347022f18743904109878a0a9c29384630c0200d42f380150a4614340428021020e178c19c81090a6e196c33b860b0142021c08287810f121e6444386b5141a55544984109878a1c4a081c03500ba118c0f284ed004200141178109061a04cc2a78102821301741e285a102220a9c01a846303ca08bc2f384ed002a148c293850d005a086c0428021020e001409887470636040c2418a81010e042404d89a913422e4c4d54109800a24c4aa88b931265040eb1c850680bb16841e28361002e01740818111054e148ca7d803480bb005c1b48371005a086c2d08021004a0f142f18005033201741678607021204441538523028a325413d876d0432029c09284990a0e1144a9594d2822316842eb843d0a11042600b8361020700942f186a5089653fa05dcd010faa38ca02ec017005a086c2d083c50eae0b2430080e50e2500b601285e300ba25cc01680bb11b204244b781030eae04441b08017059202f44c0860112da25c45ba825f130a1a9444f410392e616841e280050c9a040c0138527054e11c44bf86050bda39c2088c025033207a412b88b5004639e2084c19905520d2c34d8d7b020725cc002864d0c0e0bac0138e7081d702f4aae40bb80ba25cc0428021020e0054276803511b2246c28f809b12de0424199883e81370ca40718de50cc100b601685a1099210a41e28a75038217342648429005a29d40e0935500ba25cc2d083c511b2026c239809d054e246c29380e30c0e0fc204dc0270a3e0ac40428025116a11a412180b70ee21e1408182931d11017601685a1099210a401283c50bc6558c04f805d26aa29d414281c1006602ec68086a50a4e0a9c23886050a960a4c1f8405d813614c404f802d099210a4010805d01861b142a7922d1cdd030e0cc87570496227400b81e881370294010809b259100b601680252c7244ca016c02d002a030c04285a10042) (q (ReplayFast.packedGroup 6 0xb415485e300460d94075806303ae1a8c19f82a308de0a9c2948ce6805b0f1401183650bc600b435586a70b4e075a016c02308de0f141b28021004a001402b81c100ba00b42e3852d0b6a1c9408b87210cda0ce43018185026204e41f883f3089600bc9a38616805b00b4011846f078a0d9415385a908660f14011846f05da0d9402e85b5002e370c15380630b5200942cd8af10c4e49ec47a8057005a27ac8228b0b09a240ea02ec02d00460f141b2802500ba005c0eb8dc30b3616a42d3806315e2189c219905680bb015c01683c500460d940cc805d013e171c676810f01aa0e3c1ea835d113202ea087c199202e401405281c907ca413a04fc02308de0f141b28025054e16a404ec18520b90176011846f078a043c02e809f054d017602b81c1005a008c1d684290b8e33b41f283d5005e0c0404e805d246240fa04ec02d0602015c1e2802306ca06642199287013a07245b78946821f015c4d482bf0e5e00b4011846f078a0d940108107004a23740c7809f054e14a467689a1014a10cc33689ad01862664192810f134a0fcc092856511fe0be40a19472821f12148e940c38042048c06c40a58332405c80281c71c85027e1e2802306ca00942cd85a900c60614578805d12dd015e011846f078a0d9404f893d00ae030c2da810b014a0a9c2d48184814b0f140118365013e24f402b80c30b6a042c4d6802d1352144c0cc85c719da012446e8433031e021c0c38085013a029445c896f04720cbc087801507ca0f5418092870ac609ac4c3826105921f3454791ed134e4844a36410f84721d5c66785e7134e11aca3840c388de00941e285a705da0124392409f805a008c23783c506ca009404f85a90cda0a9c061810b19da0f140cc80e711aa03541c783d503d903564b18300813f00b41e2802306ca009404f80d52ac6030c0c2810b804a417206ac025000a19343c8805713021a1c82e409f805a0f140118365013e169c0c2805d018716d4344805712a5027e016802308de0f141b2802503ae0a9c219805d0b6a1a1c3928049129d017644d844b20a901260cc836106c60172016c02308de0f141b280250bc606644d1802d13fa169cab182ed03ae25ec353877711d2045c336836106c6344c024894900bb07a41f281ea809307040db895f0c064042016c3c500460d944d180250bc61c1c355802d00ba252402485b5002e075c6e185a900c62bc44bd8627036e404c14b911280930f140118365009101762f183c500460d9438386ab00ae16d40244057802e56da024c5e30e0e1aac4d1802523124544023c29320b900b61e2802306ca1c1c237859b03ae0a9c2da852901b2178c38386ab004204ac09289b7030a24ac16c9026804700b40cc809f0046011c239825703d6015c02e85a70672012202ec3c500ba171c2d7805d0b52166c00280210266011c04f846500ea0ffa02ec057005a008c04f8199008e095c0f5847307520f14153805d08aa0754af7405d80ae03ac2f1802d0d56008c04f8199008e095c0f581e9004a13b40c285f711c9015e011809f0332011c12b81eb03d211cc0168021078a001403182a700ae035415480c3045e0174276813902620fcc3a38a8a80bb018c12b818708ca08a402e40d58bc62bda061c35f00ae0f14023847300c60a9c011809f0332095c0f581e9005a008415480c301aa1804297834702e64b14260802103320a0ca0e40c3878a011c2398063054e008c04f819904ae132c0f54057878a011c2398063054e008c04f819904ae07ac016802500920cfc221811709961802024c0250bc60a8c3bb81110e49011e011809f005a00942f180310eae4a5c430836306d60d2c1748063008e1aac08884370e4d011e011809f00624a5c1b1802506d60ba4031834b04b208cc3ab85e710c22e44061802d03321c9402380fd0ce21852023c031000a011c05d8057120a00c405d899305ea01240fa855c8093274c3bc89c8808f264c4b7899b11ba266445c89a708d20ae419082f5249d008e04f802d004a178c1b08017058a02f416486a700c61c942da804705ca012401888370bce03f475b80570216266c46e80231171042e4c9810b11d222ac47788df0472043a085c5e30d4e042c01182391392273c4d7810f85ea4ada085c8c51106039c81340fd8062261c4c588db116e008c05d4049813e0b24010804903ce507414d4049808e02f4031809f014e0d841b880210c96112c0c380492589011e0168017017a018c04f80a7058a00941b085e30d4e1c942da83a9033218040f688371a16189c02384ed030a4152053c01708e211cc07e409f805a043c04f82a9004a0f142f181990b5e112c08e409f821e021401a802d0042041c1e285e3014e11cc04e8185013e0fc446a893d122e192404d810b0d56110c176410b805a25244a083a902161a1c4a78135025d042e82783bd207d027e016810f014e02740c2805b013e11cc04280350752008408381990c0e0444085813b026a04f41808cd7111e0a1c15985151a8240fc8139005099e0a340e38941122e0ee499e9306827b25244748027139104d61e285e311ea2282085c1851c7238cc0858cd682230f142f186ab0d7a0bb2085ce330042041c05d8e43127a25bc4d1891f09ae0af410f8a2f0605029e0878035005a009436280a70c0e18140b58471002e00841e2819902ea) (ReplayFast.packedGroup 6 0x1c142f1867b013a1494286865b004603cc023805b010e01a401389e30d0a279a013c023004e021404680a104522e04116406992621a1449a4027863e01a4010810702d222240134087937a1a144e04069939e1a144e9402780460e9c010810700d223bc04d8015004e05943ab894e80d300840838685056a1ad447980e301360ef4034405b80b60f14012800500420354098831b0e0a196c0118107133e23744d48999135a247c4d0899b0b26021c397845b011236343ce879911021f9435a85610bd20422044c91f0046267c042808906ea54b445c404781e6178c35283c5004a001401080d502620c6c38280230cb60414023899f11ba26a44cc89ad0e9a0c9443e927f24ad04264ce860b134d04160129150808f00948c48025008d027601285e30d460b7407d85b5013903560128b7c81a300840128005026604e418d82e880930f1402480a6818b1a2c14b8f64814b255c1058eca814326144c0868512dd01261e2802506be1c14260850d01a20f14012835f0e0a196c1b18361005a008c01085e3033219ec64a80490a5e0284067803103d2059436280a50686529c2a08a1f12d502960cc836106c600c40f486c50046029419d862d0c960312052c5e301e61a9409440a180420d7c1b0802d078a00943828c9501a2196c1b1831d0046041c002808501520134069833b0686005423185e70cbe028404381050f021e243cc88870d6a278c0b489308093008c01085e30a4a012407a80a5009a0cec1a186ab030a16d4087880a814b03d40118363004a033c97e80a506860cfc2a081851ed1029607a85e30d460aa40c285b5014a202a068c3c506c600840bb8173054e034406a85290092325497e40d5805a03541e2802506be00840bb82a7122a1c1206ac0d1078a00840bb82a702e60d8c2928a550062325406740d1878a0d140108177054e0cf4016816f02e60d8c1b080d1033207a42f186a50046008400280d50a52040e06c812508010356362812881770f1429680a7854e018e0118021000a0462016c02d0cde0664410405f80460e9c05d88c11c7100b60cc8671004200941e280050e0a0c6c1878131026e167c15b4023804600b40cc88c90b7a008c02f802d078a017613a82a680470f1401185a1005a149c153805d078a008c2d0802d0a4e0a9c0cc810901b9008e0168017004600841e28005033203d407b8171024a3c0cac2883b054d017e0118021000a05c42cd813280bb11b4238802d004a16f4337923e805b00b402f850d0b8e175c02e802301c200840838025078a178c0538015006a018c1b482c5059203cc07b816d0a4610ec33d8053084257a438281250259018e02f8023014e017401a8063005a096c010802501aa05bc0b68b75045e11940a68103028a03da081c5e329d61a8c33540d580c600b412d802300ba029c01a819903d6179c02f80150a1a03840108025000a03d4079852309d6529caff8367063a04e41f980dd0042041c0cc92f10cb6028407f88750f02283449887990b2e059a053c02d00c6017c011802107da16e45888523192902061628860805b017c02e8199005a148c018808103da218469e80dc8103008c02f802d09d6009403185c7022e017401884e90a462a3428680e10332181c36294d101ba2f1c04081031cce009405340818d8a181c01881991282253c46a88b11272254c5fc88410ea211a411c832f0f0e0d243aa80b900a608345af8936805b018c02f850d0b8e175c02e802301c200842f183a900622c4407a80f708aa05bc016861d0d4619ac78186c50586181c0128eab03320bac3dd8081017b386c1108e548103009404080a7839239e2040c949129e235449d895304de1a0ca08406381020174031408180be008c01280bd010213ac2b94081817a017c2e38023004a0204a89866d01f5020602e8025014e017c2eb80230042178c00286a729560a8422580352b3603d4066836b04a60ba404083f300ea04da040c021000a0ffc0928080817b017c01185e3017a13ac35140bd80ba029c25586010046008405e92ff19f600d45888a8d03f23a948cf844d237102f6011805d00be029c05e86010b8e175c231959b26020d8c31382a508aa13a407b40bd8bae0dc4acd40a780ba180402f85c70bae008c0108025033207b4922803108c6342c16280f301ee05b427584550cda189a02fc05d004600841e2805f02e20a9c238847300c7180401280310eae240a02fc05d078a017c05e8063054e11c423980a70241017e02e83c500be018c153847108e61804090805d08c6218202fc05d00460f1406a85a1054e11c4236847300be03ca075c36306d60ba202fc601004a0ccc01882e90eae0c341858a7f09561b1402f8e0c81ab008c01283c50bc603ec199836705d21a8c18785bd05d901760118021078a0d94237805d054e05c407a405d878a0d9401180e1004200942f1850d0a52527c58880f502de017416295ff04ba1a043518b75013f16044c980210332036460881250cb60354a0888e911da23ac473809f115503562c089f913de281450088cb013f11ac217405d804600841e2836501ea05bca4f85290a1a038401285e3033249f416182a50d021a8c5ba8bc7045e0a0c11980d90cb6049440582bb057e1ac4a08888511da217c2f5863280af009418482e8805b00942f1956325461a8c1524023878a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a02dc24d0039011e00e8023000a086c02380e5015602fc02d40478436007401180731ab6018c02b8087008e013400e85c9004601d4040854100be061a040c01d08fe095c3008017252d01d600e80750c09018e00e807307c60204039806300e64ae400e40878046086c00e80731ab6174a040c47f006101ce039801d0093012423a8479006101ce00e8023000a34d4039819903da007402484790d8901d623f86c480e7086c00e802300ae277c314404d803a277c00e8023000a0a3c0264063803a11f40cc86050c02095c00b81e90192016e065801d08f20302026c04d003a008c010800526e6016c0318d35006205043024063845a008c0028199008e00c40f681f90d8a22c44a2864d011638a202dc04d00b6018a034c20b001e1e92031c025008e00c4758405f803a06641b08363252e4ae40f5405b8332016c00a81ed003a185c64d801703d20dac01283c5033218543388d330e09016e00e805b00bb00b4362405b803a1fb40268057804a3ac2026c023004218943148343009a015c0b6878a80af008c012801d0b9218943148021033211d423c937300624a8430286c500ae03dc55e890080af007423c8475004600849b981990c5200c495086c50c0a189401285c91be61a5c480404d804a1be2024c0231199011e00280231a6a0072016c4750c2d009e0268023066a03c4419401d878a06640168017003a009c2fd804d03d601240238160809306640168017004e007402681e903d617fc0188021078a01242938073019e0a9c2d28df68093009c01680170332007402681eb0bfe015c011802d004e17ec00e81d50c52005c0cc804d03d601241e283370666018c07a8185054e1b0c8294057803a01340cc802d002e009c0f48031019e00941748057029d013601280ea804f0074016801700460f14002819900c60a9c29580c3009a02bc35c8026809b030c010802517722bc2013c02d078a018c1538527003a005c1b380f70a56009c01a802119ba061402f8b570d89011e0118021004a00140ba80a9009a0cd457888330b3a4bfa013c0bb005900760118005080200b401083c5003a04942cf805c803b0f140168073002e008c01085e3000a04c407a80270546011c02d859d0d5618b431285fb049e370c01a822f00d2053400e405b808e0f14016807301ea005c01382a3030a008c01282a70a5a241c392862d0c4a17dc2fd824f08c60fc42ee80d312d5011e1e2802d00e6008407a8017004e0a8c0c280050262008c41980af00c60a9c29685f707fa118c3ab813f00ea191a013c021000a04c4011836300b601341138063004600140548047078a00b400b8027054e17dca66405b86c60f14016807301ea008c012805b0b3a0cfc1a182a7030a14b448387210c5217ecacd80350a82233a02dc363078a00b403980f50046016c19d822d00d21892039c599033d01a601685fb002e178c35581851b86566c01a86c500bd016e1b18005004204c4011805b0a820524067405b804618b42e94049805a0f14024852b014d012632d802d002e0664608404783320c5c0399558805b009c0108025078a178c0cc802d00920494023805b0cee037460882c306c203cc03481850d4e042ca7985b480d316646f1405b808e0f1429480a6808f00840168049024a052401380230bc60014023803500b602a436280690a824a8c40e80dd0cf228b407a858b0d4e0e1a034c0251c5d016e0118021019a50dc0264047804200b402481250292009c01185e30332011c12b80cf009a016c516867701ba0b24608405b804a178c07a9253030a1a9c08585b50b3a37ca023c021005a012409280470292052c01185e3000a0664054803101024a8443081ed01e615041b882c90bce086406e8a2d030a1a9c7af8f5b0aae09bc07e4049800a008c2004047804200b40a4814b004600942f180050332048c09582e915e20d8c19c8333015e18b410c86a501e6033c2a080b5014a03147d78f9f05263d9a016c3c5014e036406b8267004600942f180050332171c0a295350a52130425984bf005a4bc407b804906c234f41648777006a16d408283fd008e100c54c404983324bc401285e305060d7c3bb85b5020a4174023c023008e45748c981a51181011e002802307fa100c0239173230a45a43799332808f008c1498223118246d2016c19924ce14a428685c7093a099c013815b004200942f180050d464c7c19f8a2905861c9c09882a3050649b4070816d05e64c5c002802307fa100c31485e3033258c42ee846315464b144c986c5005a0bac05e802d05d62a0407f8785008e0c1c4028207043e0b0498940478332256c9698a19126d00b60cc8e0d1cbe3a3c10592d2804f009401380d726860362013c3c50092009c02382a7004a0c6c38284c1005a0f140248027008e0a9c012872506361c1428687270bc619ec03485252926021c02d822e810f00940248027008e1c9c016802300420dc4494863f08c632543ab80cd024101a634080230042178c35382c3054608bc0708b1101ea18fc314952d013d016e2f186c6808f16ac2ce80d0804f011c0118027004200140814047804a4d0c1e28063008e203c3824047878a0ddc1534027809203540168021004a0f142f1800502620c6c3828063054e027452a867b004e0b0c15284eb0545009e1e28025000a008406a81310636) (q (ReplayFast.packedGroup 6 0x1f1c3e887f701960354071865301ca07249c492d901923b32072cfa91d920b7c3ec820b04ca06dc10140e3808a004c001880324761eac06c9389271a3b3a06ccfa903963f6a06ac6bf019601b402280130006209c91d87c70f6e541c11081c901aa1344b0e95cf26a6127401b917881ab45ec7a682df0416080a065c0cb0d7e143c022801301a202842019227094e3f940e58fac81a33f840e58faa8197011403680130006209c91d87b7005a194ca8381c10196028453b96048197004c0688af9094e58748c04033819600ca069c3e5019f175c00240cba58a182204ac4e9111501b6011806d023658e404a8013001e002c06580cf081e383a067c045019d032e08d83cb019502560369639008a025408d850f01a63f7c57c8faa81a7034457c8f230cfa3a0a04ac06d081e025403695910fee209c08d850f01a6469457c915881a7143cb1c811b15de3f7c068c50f0d7e477cae7917e8197004c06540cf8a3a467c5bd87b72476032e0078f2e8193004c022923b000647e43d587f704ce069c10286fb0c8501b6036800f0026032404f804f05e23caa064c02300da003c76280c90d7e3cf2060c41925dd02e613795d680db028c03640b1961a06aa04bc26f2b5901b604b806d0d7e196c05c40978a1e1afc04b406d8d7e01b40588094816f129c65240b18096143c01695e90842151c36d87830c36184c102863b237e4594137937703560a543d68b17232501b635f806c812f025c8b3406d8a1e00b403680b1009e18ec225962880db143c04a80b70142100c20c806d1f66464cae7915280db01b404b84a701960302050c63b1bd20282065c7d32b2a2c8c7e44097a38a573c7e3406d81963c748b38fa529c2172c33e87f7162e070473e806d012d0326ae78f1c817302e406440cd9046122a065c1070afd02e602280b91f863f242a88fc6817348ec3e880b927d246f2064d16301723e92061d16d1e3e01a47d340b98392172a05bd1652382573c7e240b1a2ca3ce48e091bf052a4bea04ac095102a02c408d96391f9e1afc8e795cf22dd02c68d880b11f820184225802d0dc212ea058c6bf236a573c8b040958186025408d9639016e3f3c0e4822100d22dec7a187b70f5e012c3b59205084217749e38429233248f41f480b1040a01fa05bd639023607242a680b729e24c84af684c901723f847b28ecb0532003c1059240818f0a64ade40b980d23d443948edc812b030c40a86bf236a02540518fc0812b01146e38dcb039208840348b7b1e6a1edc3d785dd278e143c3b59205108a10a48c591b3012a024c1f481a90be607440ae824708d602e410482712779031625a884c8187030c40a91ae8187046cb1c91cb1fae153405b904b29e2055caf684c923ae08749a440c18fee35f205fc4d1258d02f631d861481771abc9d140b78cae011a05ac25f1aa6353c170402588520eb401240af852e4e4a054c3ad28b90016002823c814f001417f40a5800a4b92051c0052615028600295f2813f00148f9409d893a129c01b906c813758149ee96308133081404bd60515be4ed2046c1c91ddd001e0028006809b13d4026408b899203da044c4d126fd021eb02928d06f1021614092a68103533ca034063879a018a03cd62b00f101f626883bd299e4e8203ccba100eb4eaca034073894e2e82038c1e32a922a249fd83d701324b12035d51b006b1344b0e9397103e0eb48f692590069018e018803500c6095c16281ea80c7001400380f701e613ec063405f89a21b6202ec655005900be00280f5000e03dc19e802f25e20a9404b80d706e201ac97e405b876a0aba02bc6510059013632887db0f450126257936728dd011e27a87db23dd00b600285e4804f13fca4e84e7014603d2012d63109761ab49884023800a4b9a010c3df07b500760028b28802f15f40388152800b0074024801d000a18f40134005804e00742e48457004600840128005033218a43128df30d0200b43ab92a10496179c0429297002e326c300847d2812264c023805300fa049402680570c620b5c42e88ab281e232a02bc581003a115c01188ed13c2281429c89fe809b275c16b88be808f007464d88c6805b008c01386250c520d0c00e8199005a11e438c885a805b008c01386250c520d0c026801d0b92011c5b7858b02be016c02b88d5005a2a4a02dc0230c520074312834302be017202bc023004e18943148343008e057c00e802d00ad011e00e8023000a011c1fe84750d8a015e01180270c4a0134012860507e23aac01183a7009a00742eb85c9004a142c02b8079157a23b44d380e713ed015e01183a7009a00742eb85c9004a142c2f68079157a23844cd80e71391011e00e8027010a008c3148457129a22c41238047016e1dd44318634808f22c44a6801d03321b1423a82e31bd1009e00e802300420014013805b00be181423e8475008e08b405481730f51011e00e802700b6017c302847d008e24e46b8805680bf016c01385e7003a1bf402f847d0101017e023897f009a00742e480230042041c012800500be22d405581870e4e246c2a08d751309016e01386450039009e00e8023000a35a40cc81ed008e013400e85c900460084012800500b607e432688b1128a25341168027169602140548173127e254c0788913064a0d2c49b893d081a0bdc46a8943056611d40c886c5082a) (ReplayFast.packedGroup 6 0x2a400e906925b241b204bc0a5006a005c832811b20d501d602793f525de15d425f85af1036151c20040638f5a0d4a01ac0a3014a018c01a80171d76025c021822119b637fc0608eef16f61edc400921d0d7e01d477a4097802e018c77480131d76010c91d87b727761afc77a82951dcd018e0528063002e003c105803f0206143c04b8f7880c7029400b8f6f00b3003c01f923b0f8e1edc10582210b964eec10181c3016a4efa01ac05901d6005c3f4803500c60414007800b1da637fc1e581ef1dde49347794105820a3b4c1448eba80c700d4031803502363bc4082c03502363ddc081c03f0416522c11087b70f8e06fc101825f23e9018e007800b0796018c6ff4059814a040c00b810b020a040c00b80130fae3fbc02c8ff0820b040c082810f22a601648ac410f883e10a402885530026044402c841f0aa601442148f230416043c7d541119f4a3c74105810f807e522c11080ff0f8e055416d8202820b040c082410ba11a01648494105802e421402c90868207005c08180a501f1040e07580170026001c02881031dd6046c7784103806a046c7bb84e7291642c43db9632806b00d4137850f213d03fe02182210ed103e6846811b212503ae00b80d9800e0144035d0850236421a01ad3bf1dd5005e24180a3004603e407580d9020601a408380351d7a002470d80070d7e005c7c6403581b20e640818069020e0b7cae794af050a0a4c35f900501e603dc2d28d1d1506173a00bc29509a200d40358a79093a0c4c00b839681f3008c08180d9022601a4082923b0fa2072c08182df04ca01a407580d90d7e0a14802841901164e62075c023020601a407580f92b9e1afc08540f99f06004475e40eb82060b7c034810501b2000c91d81cb10061f44132828501f203ac7c18f8b1f1a03fc7c440eba4761f1c00187f71006088410182050d7e03aa07fc6f10ded03ae86f8f0501d643ea07cc10500061fdc0e580ff0b96070407c80a98d7e4404287960501524412085d0df00223c1206cc10300d20364ae7810b02361afc880410b8d7e43aa082c03d00823af2065c3b301962992081c0a301a503c600680d481b33e1408d8f8a81a7008c03480d901a603c40818f871e0204140048e5d21e2038c86d40df9582156406f410580d243bc0208069020a436a084c1cd01660902082d215075a10642e5943d039a10a472e83fb0a7e151c010410381e2036403490cb01fa1afc86b40ff8d7e3e3207ec4d108324e6207cc6bf21bd03c603490cf01a6036403490d11f023bec1d9804100224d9499f87f709a24b6486b801d21a903ae0088a65271a4b6420196352209034e03490cf01d6011406c839900d23e0477d90cb0d7e435c26880bf0e521d3c0018ff92776002414280d31cad03ae06c8069219e3bec9b288270d7e435c268961d26a6127401b90d481c7156420c8ac101bf03c41cb40d980d2036408d90cc81b301a486940d5876a0d64065d48d2879032624e848501bd01a601180688187055407c40a1852a4e4a036c0eb080101a605180c900da028403480c301963b240e480d527c23b1a06acec101fe1afc76740cb808a003c91d800f0f564e247d480d915f200747ec40c3808a3edc7619389001e47da034c0a1008a032403680cb01fa088403480d503922dec3d987b50f8a1f3c110804519b6172c0858e050186195c24840d581c6194c06a4069841601a4007822129161f1c10182df27c245b207ec04501fa3c6c79695cf05be153479894af156a0a4c27b8ed68197028402280c900da032c1108103020a2dec3da874f0f9e02fc35f810882170b7c10181a304c5042679382df0a1e480c7aa41058d7e038a081c221001e01a4105948b00061f1c401882704060b7c03a86bf22f503fea16874f017d032e02280cb01fb088400780690416522c8ab87c71571035606a8f4081e3130c52b80e78a8e2132071c6c11e9903562a6877a81a3045424540bf904e200c03ac0752c39028606480bf01aa03440508eca81a3032405f800f01aa1afc05080d081ab3b0c7d1800f03962be47de801d1f7502fe05f86bf0442011466d80d501823814ae78e1281ab08840228cdb017e003c105948b0f8e080c16f80c101423a0a05fc0c9019601b40648045017e082c007822129161f1c10182df102a455205fc0bf01973c6cae786bf1e6102fe1108cdb001e082ca4585cb0e861f1c0e087650406339416f8e7b017e1afc8ae40a18832028205fc003100648ec43c84d1017e4be4a03935b0a6a14cc1d6851708b64e8c35680328193039c03680450196032407180ff01a9038e02280130206038c00980f081c73a7c0348e0a81970114073801300da032c07180fd0207039471240fd80da039c06580e3008a03561da801306b250f406a80fc81c71afc07180ff838e1b7a071c0450026038c3e48ea081fb128c1558e2481d7100c214922709264d6a073c6bf01ce0324009806d01d603c602280e481d7011400980eb01860884ae78d6503924732073c6bf01920114009806d01ce03ac072d4f12936132424e80e481d73e9c0e58fd281cf0114009806d01c60324036839904420114009923b0f6e4eec14280e701a6223a073d363278245ca069c0f701e6034c68e40e5a6b6035491340e3a9e2526c264849d26b6556c06ac42908062cda064c045002601b491d80030f56))) (q (ReplayFast.packedGroup 6 0x55f20d7d49b035e53c210bc73d28b9073e0e78036841b393c1da908e84134684364919683df00ec00781ee83f300ec0fc41d5893a129c0ea42078916130c298884c83ff14f442641f98166365a0fad4e1162d07ce1b58b6a83df361409a41ed8026003c79941eb876641420f2d1f726f5075601b91668337151c0cd41d382622f3c90c406380c64dea0e8c0030d91073e24e805a82ef05dc30241c38bb6185a0ddc429034106e609f90ba834300ec0d041a589ee069407a854314d506be264849d25bd06a620f849f0852100c8fd41a589ee2ad20d1d25f0125068600480b328c61cfa0cfc4d125f1066e02785af0801066620c92f2832742f40c7c01721d901f60e6807c831b42e400b90d883131cdc1e44185a186005c881409f813e3bfa0c1c04f0b5e060639b83fc82ff03749d480d682f71f3c9c04175a9da1ccc9c9408b850a022a0abd38504c5054e3e9940a8193570c447900e816b02d40648a8525f904fe00980111df104de0068152815f09bc8a0406ba92a37cc25d404d80221cfa023cde90af61852020d6390236010402384f529e23f8a023c0470082046c0bd8f76808f0634020811b1f56010408d8f9b1eca3f8c08d8fb926423b2c00895fa808306340238041031e01340c1854f00a204da023c041031e01ac32a8047030901ae035818f0236460a035c06b09ea063c08382ef023608b4020848307320b7c0579149044252bc61a8285246a19b461c858f09be206445381ae815f573c0c4406b831e046c020902920aa573c809404d82f63fd2020c857031e010408d91e280830e6408d818f01c205ec0ba8041009a01ac1449082809b00440118ef68083046c020804d24761edc05793c3222502be0208164809b055c02683990236063c070817b02ea004405780c780463ca2057c0e1055205ec1778297015e064c381866d030205fc6348c6f0b8e0d843418ddd0d9e31b2057c04b05be2dc40c08b8508821002026c18f023603840bd94c909920e640268175055258f4063908b01c205ec026963d0236063c154839902ea1324a6480c700863bdc008923b0f6e02bc13381b30382509484140c782ae064c008813f018e444a0c9c2ef0e0630ec5b841758a3a0384154822d05de05d494e866d299230e46188689186905ee08d805102f505d6116851d0d0245640ba80f8832321ec9b5418f8cae4924026c04d031b0e8c1c883a9075611041d2418ba1c2004478341898236452a0c3c11b2351061608d90568307046c859404d823601320bdc54f1bf2212cac28441253615f450982a709c212520bcd5cf2359013640a804d230505de9928602809b05dc026900109ea563c961800708820fe46c484b7142501360bb8815014a008c82b90b31ea6013416f800f041602c48f04177902a215c05280070072440c8d491e32166004c0b2c2df2bcd057e0b2815e82eb06940ab8b6082e742ec0078f0a82e3054c0048ee882db053473580091e15052e9d7814a82d7004476f4169852a31c20b3ce3300123b520b2c00d002238120b1ce8100123c820b0ce6900123c220afce7b00123c6a0aec15d1d26004470a415d80120034799415b8ca212f49ca41539c9600446ff415182a23a440088e1282a300240068f30829f39240048ee4829b00340088e0282974fdc85d414983664e440da4143a83e172a0a0d38f036904fe14b95bc80e301c40034069807601a209ec5c7012904ee20c923e82730b2c06b413783424b0a09ac0110d1d04cea8292148263106430d412f839e1f9a096c24b0b6504ae0cd8016825311bc0c94125801e00fc4484027804e001a050c5670141047608e81ff03f64f5a08fc0372c6a127408f409980060262091c0370df6127408f861282431b941e186ea823b0aac0fb8cda816309bc058411789a2134c8194115885610b428b853a8227086c6ce4111a7c23f32087c29510ee58ca085d3e12369041602181038e9258ca075c1c10b95039eac183c328c1021e958808681cb4c94b024099a3ea47e43fb80988197408ca129180819307ac97e40b586d6499c5b540998382026203ac26701910166b0281d32c61005e40a8059002e02d403a863721e101d600b805901d6016400b8f0100ea397400480e501cd01d600b805900ea43bc05a804f1e0200fc08190e30196175486d40cb8022032a081cabb21e101d600b805900ea03ae8338059002e02d440490f080eb016400b80b501d601d486d40eb81ce016400b8f01002203960e580e481cf016400b90ce8183073412040b5802e016405a80c100b2005c7c395cf01cb1afc87940d3802250e2060c059002e034c05ac0a520cd01a600480b3077a07346cb40598146008c052801700d202d402c408d801e040a02cc0c100b24f847b840598cae153411080591dd2126c24c8693083213241d18523213a2cdc2588429157e023453a40b5814a01a400b80b5002603040738ebb007e0392073c01300860392060ceed00b23dd205ac815213613cc853409d89e63f3a04bd16109e645ba01ad4f1166e13942788736802f008c0518035002e025c04e8ee30153106424f409d814a025c01a8017013a00247238419072e485456084c30042039c835409d802e00d47b5803f24761edc83096330d7e41ba04bc0a5006a005c7b59063006a005c7718011012e53842e588270fee070404e961d20de) (q (ReplayFast.packedGroup 6 0x54c3648051212501f600c91a68043078cb1e8084803f00340088e992c1e3ce200cc08d102a006400b808c8033023403c801f004200642ea808d278e3c748b18fa522ca038c90a8e7d075a07340b84019811a4f1c010801f0796092c8b08f1d0b8a03ec00c8fa51cfa010c0048003104e081c8b240218042023403cc38d2792065420c8a570a8e0fea02acded1d523f6c6f881151e9900862ea80550042080c03c808c80ab080c010808d003e01f43f4921508322b042bf810b072e0fbc088849d08de209c11940218406007c046813304b6015412385c70042175420c8547109a050c14a8c711b9a374474c8f391f8a0814076410b82163f04ae7909a828f06ec25d41439bb237547e48e9b1e7a0456004814301d904460a980031d36002479e40fb8b8e066a00fc0a3003d03be14c8c848197070412040b983820216aa381b081070a4c9dd807781de1eda00fc7e9011a04ac081801f0732020c046812b0206007c03b807d884e08540a3950b0c2e09640f84077811a007c095810300432aac2138866803f023405c812b020601dc04295090042038c2e3822d0da601f400f802c80fb151c3298711043d01de03b808d017204ac08180850d7e4fb40b1807d27da058c0658e7f00d23c7a065c0fd02f901de046812b0206032c05c807700f3038c016822d003f00842a395090832074c1fd877f0e021b7436a85a901ea0aa41a381c3003e08ba03bc08d0256040c05c8085019601dc07d811102f601e471281151fa501e6046812b020601e47168ecf047643fa0bdcfe100f23f3a088c12b0206044403c8fda80ef023409581030172032c1cc817b031604cc20c8ac1242a213403b854704ce54f4445834f25aa4eea0c5d0b100f2429a0bdc08d0256040c05c80cb0086062c1cc92bb05be573c0bd813308322b0490a8397109a01dc24e85310a8e099c90f953d1116411a0bdd5cf02f63aba0c5c18b00f2573c852418b9d5247340c58f4c843f561c37284190e021dfc93186a88407492c046417b85be1bb43da817b00ed062e004823480fb3e9c7d68e1f00fa3eba0becf2700d23a1a0b1d16d22f6058c05f411584863f4207dcf7b00f23dd2065c08d0256492c08140b9811a04ac08181b904961afc2e285c70a8e48541d6841905e20fec1cb877f109a00e421485a70b5208b41ce87fd0ffe200c3e287cf0e9e02e4374870101ea0aa41a385db0b7502e616894450172498c07d80d704ce098c08a8205273e032a08ad429040502e61af827d03c1023610e808c816b05f434f40a7a92a169caf7408d8266023404282530316106456085d5242a0e5c18a923f041e212412e82a7088e21343bf859d014e087a046c41915824f1c90a839725e648fc08a8849011a02d41f740a78c5a52ec11480a70d51023620c92f30baa0bc401c93c703ca08c4977918323c23f8c05c808d1c1d011e98b9589008d09760e9950506d61c1205ac19901461fa405a4257814638ba0c5c18b010a106490a8231072e0eb424e91c320ae48a48e8418b84ae02140998419158248541cb8315247e083ca828849109a0a9c2cf818a84b7108c55042578372106412583150efe176c0be80f48497092c1c9839707b2295a129c41903f34bcc08a41e58baa040a03bc1b3150a0522010c07707260e5c261802080ef105c208802119e9006697795e500ee0062062c041018905ce00581e482e300240fc413782e20df409b413f827e05ca0f0ca1b037307849ff41938ade02942aa41298a5204a204cc0130131062e2cc80f48207062c08180171efd062e7c781038206030c85e811b2185040e00b8102826710942618396822b046c0ca87f302764edc09981d306d648aa081d1030186046c87640c38326030c85f801721e9030e061850f2192005c08a81b921b2040caf485dd0a6210a491791088207010c0c58103221106e600e80c2822b0664061c1930186095c12980c3022a010c85d90c5094e1afc86384d106de4be421485dd0371094e061819304a6095e00b90be84a7045412980fd218d094e35f80c2822b005c06140ef89a620043be921d199232640778489022a1232061c19321ea43240c680c30046061402190e1220e062c00181030fee442496c90fd036f093401640c3832643d4864818d08321fa49cc84c909a6401c83882df191e52ba047c4c9050a1cec3ae874324b602cc129839b005606dc061808e84a70a140618090849b48ec3db824d085212eca4a86910436093ea098378849b1cfc31d943d075a50ecb18821b0d2257ba0ebc4470c760de4b02852d03ae1cdc9fc85be834700ec6b080b30345092e2088417048f295c1ee82a6846310641184243877a49da0c9c18500ba01040c988152192442486c95cf2c6641c43db854f111a01444008429088e4db40c49577200d02ee1dd80bb251108fe1f78849247d074e90c884903a508f626c933728350096401887b004908ee90d82079582081a062c559018908e601181ec846f222c95894e8818b031411b40bf800602fa068c003287a209c06840c5a42a2b0420c8de705ce031211bd3e109724854560841903a6379c2bb870502760dac099420788320e5c24e8206846b000c4138803242a10641d68397093a122c298948307f508ce956848a846349d41cb421f8cb200b2012c4d128660094a034135826a2eac9bd421d8832) (ReplayFast.packedGroup 6 0x3c848bd84a70022067a02fc027003e06e4b1e805f1f4a3c74110802122ca39f431d802d022a051a02fc02100bd01f6b02932506f1017e28786bf037200640af805f0c7600b408a95ef0976086c07d8093068210a4254943b27da1cfa02fd17f1d06017c8c04027804e007c00c811b22b1009e051801f0d7e00648a9915d0f863e8c268963d22b2009ca8480210222455c366915b0d5e01f480d82a90a0e03ba03ed50909a200640b7808504fa07040ed8a75010208bc21483ad0e2e0674018862b0009009e78d91531cf6057c0138d39016603048ab402782be53840129158803f008c051801f2496009c03e809d0086029408d91cf052a042cae78eec80fb006408d919880e700440068e0a804f007c01380830046046c11180a300fa492c052808d002201ca046ceb91da6573c76f4083803e009cb1c8019014a046c1cc851d20620a4c3d882df01f101f6021803f1d7101ce91d87b720aa58cc7b24071808600fc76140278046007c00380190146046c0528071004e04f403982671ea20a54a0a87cd23da4eec7654071803e01c403e80a50236028c00380190022009c09e807304ce0a040418105282a1f2c4238fd7273a3f7a041c0110106522c7f040838fa2098c16f90b080fb007c00380190146046c0528027027a01cc13391a7052a50543e691ed27763ee2039c06f01ba035c2bc885080e3007c038801900fa01cc35f80a302360294287808d0106129ca5b94e11d95023609b81512b9e1412039c071000e00e400886bf0146046c2878083094e52dc03994e11c51020e8ef81051fbd01f692580a500e201f484b8137014604147b8407d8146046c28e82df0f620a548d34055801a334200fc01f0032015435f81110106462c8da91af23660a54952807d1d2a40dc01181408107007c35f811100aa0064041808d044640fc14a963d01463b647b080b9807e042a046d18d2322464c815829509aa058a041c01f0d7e044402a808301720064051963d019205bc04281c1035a05a479e808d1f9103260a182952b9a0324952800d020a3f1a064ce230216382205cd1bd052a028c7e1963d0086042c79b40838032464c14a801901463eccb1e81051e5605040048e8a80fb1f5c3e080111e6901ce004800280ab007c35f811100aa01cc03e83b30106032463895cd042a02e40a984d9047a07f43dc4153a08a3b6c532810b08062d747b140b99e8e04b4823408380e601f41d980a32c7a020c14a814101724a9400681cd1af23d140598fd08283028c00c816f010a06b463840b99c16389400896332b9e1edc0a08e4e8107028c7a38fd3002200fc1108d65038207340d895471d4101f68e6963d1e8200440e580a5214901ce00c919b0032028c7da80a50f25015600f86bf0222020c02a80732c5a088c82c963d02d6044a039c223209e01cc8264055803e044402a962d014658f403e8fe51eaa010c11080690022359405c8eb280fb028c1d98019094e589c264807d04f209f40898151010a076c07b875b01e9044e25383b325b22c4c08987f680fb04440d9816f0292054454291fd16250156051807d2c7a015203ecba100fa129c0288fd92b9e42b202acfdb00aa3d3408bc085002203aa041c01f0d7e044400c817d014658f40bf811702a636fc6de8fbd010640ca0a9c29502a60b4c03e887b0f9a01449b593e9212905fe051817f04ce062c16987cd2829062e00c8f311f7a01a47488085014a070484b950705be1ef20bfc0a3022200640d9816f02921dbc542805102fe107c06e807d0e6a10a47de815102aa03fa0b7d50902dd05f600c91a102a6028c1048fb700a2573c848417b8e7250620b7c1b52a96035c06e82130bb62dac2bc84c70a4605bc07a416382a606420a0c051241904b600887d6822710a452180028223193c54382810df600dc33c84c103be0b32046c0110b95021e01f80110005013600892ec803f143c00f8111009a007c0dc86bf005a18ecb1e8115097657bc214821b01f6024c1a084a90032021c04681131d8a3dcc00881ca82270a542bf95cf02163baa046cfc91e7a00840d08e9a810f3ecc8c995cf2119013600f8111009a023400f81b900321afc016863b2c7a045425d95ef0852086c07d8093010e50ec1a087cd02260a549f49231075a12a4b0281e30419044e7a380110fae03cc823404d803e0444046801f03721afc016863b2c7a045425d95ef0852086c07d8093287636741a0881f10d212a40898fe51eaa010c0264113894e122c29886e90dde2194334826701ad024e2ed93450451023600f8019011a04449ea8fb500861afc8cd96332b9e1edc847876b00a2107c24f842903ae108404981e31e5a02cc746408d811a04460dc81110e2e176c0d881b503ba4e3a046c1b90d7e00b431d963d022a189c25d8429022600647de8f31044206840468e90822b1c5c36a85db0c29044607695ee821700440ba40fb83720cd40f0812d06b606c2076c1b9044e08942ed8140811b57940f19546803f028c00f407d82a61b2200fc0190d7e01f47e2918f2382007c082407d8d7e006403e8fb91f9e3f845d084a71fbd01f635f807d011a473cae780a5214d02360218221011a0a545d084d1020a0e0c3dc408d8d7e477c253808d14da0084757408d8852107c2ee90b11ea200449b28217104e0e6c9a9407d8032466400c807d2b9e)))) (q (q (ReplayFast.packedGroup 6 0x489c066838b080614c41d683fb013e1314809409f8992134c1d4912c813b1274253809e80db4d4c04e84888067452c02093e10d96153432b912d224241f4af48f13002201b47cd93d30932132424e80ad227e1afc0738121035e451c43283ad027200cc0f180c315f2444a036d14b27c244842a695e91e260044365907d008a01048968657009e01b4a5e41098d7e39da07dc019235103e60e481c71d5503be0958013001603b600c8e92807700ec11a40eb888e014408c408d80260232072c01f031d013635783b31b26363c003803900963c3c02680d314ca101c2028853099a135c42185f12832217c122887e81bb0b7c131920304ce01bc85d40d99e2216c478b40cba25e446c0518f950086331c73680a520ee0b7c0ab826702dd032600f90f90256476a060c0c1201a4f849e38ed5007e403c20c9013046a037c0b340c18236404a05cc3ff2a420ff204fc037228d02760ac9146812f025c7b6803b1dc9025e01e83c08127112c1128628811f129c0278a32811b040c008809e80f718eca49807b0a01022e00187f723d64f3c6a291ae810b0eb42af4083808a00fc776408181463b4203bc045007e3ba202ad495292e024c1b88228809310645608231242a08fc1cb4031805a112c030961b0976086c2ce8df30d22093a013c44b00d5007e013801f0032457c01380a300a9009eb1e80770062010400f916b014601dc05280310092009ca84801f2306017402f917d076602048148fb121160a748c44081803e009ca8491830062017402f917d076602140e08081230e50648c4408190a62154400874f274a022c0de4077ac7a01dc0188041003e0204820812d1e7d020600f80310082028c05281a5011901deb1e803100ee02040518083011e00c403b801f012e1f5c0088ed11eb23d3c7ab84d9021d025e018801f20a20ecc7b4905d04420a54ae7923125963fd2047c0272a12017c00f90571fc60a4c05c8f52810701740184081804e00c4051801f010a02940e081a5010200447688f592b9e3bda040c5cb010501de996854f0091009e05180268093505c996804904265682013c027003e00648af802700ab00c400f801900ba029484c81791f7d009e03b8055003e3ec400f804322fa009c744407780aa00c4020801f22d6007c02a8fb103720154018801f003208848c1805d2c7a3a240ae8f292afe020202ac03100ee056c052801f011e01547ee8fe71c5e01749528fe880ab088402195cf012e015402e8eb6812f01748ee408fa15e42d4729805d254a42da03bc0a5006201dca0b932d00920c5c01195a080ef02940188041003e01dc02e808da1463f2cae791c880ef06e4018801f00320174b1e815d00ee020e7be81cb1fd101de11080832b9e172c03b91e281073bdc72990b3010302cc1da80cb00f901de0e0807c80e709e454281b280df01a40da403180620204018801f00de046c8e8406f806201bc00f917480df028c039806f0062007c04e90490fae0044b1e8f4880e700c400f9175014600c400f91b72c7a00c400f8fd5006201cc00f87d71d460ed4110804324764cfc3db8f492092023c0df4031806201be140941700d3001c028806e8063007c00c8083030e46a4b1e915f232a00c481a82930fae31c40ae820f04265424117806916ba018422582270326167c9124069a06a0a4c6e28dc11f7e01dc0464031803e0064799803f014600c47df815d1d2601a408291a3036e46b2046d03525a23efa041c01f0032020c051808d2306461c7d8963d0236010c794916b002200c4814882327050236051801f0446030482b87731ed2416cb1e811b00863b84046904100221fdc5d0945d20ba06dc04b40c18146027600f80190063008c0108030812f07ac820408d8ada5382043c4c723a9020e00f80832306461c744811b2c7a00348b580871e51020e00f80190446023482b8e4520b6046cb1e800d2082025c089808320a10236051808d2c7a028c0ae809d01823aac758811302363a72060c4a70446025c08d91d91fc6010c663409d894e028c111809d012e385412b8e9d1d6200fc082802d049a3ada04ec11b29c63f8a04bc0971f963b44043c3b5010e09da04bc4a7008653840829227104e1fdc43793530916517433285110b0a156c1df83b51bb620ba046d1e11fce3ad408d963d008600348e38f57076a05d4047933e8063028c003816f010a014493994d3258a00c46e7847b02360f9c9ed85ce810703b4b0d4081803e00648ce4049897a2aba013c22100a9007e40a8027003e025c0518027003e45bcb1e8fa704421afc8b9801922aa3c7c0248e7f2a1202048b68111076645c404281c102f6541a040c6bf0a1e017e31d81e301ca180a024c01922aa00441da81a3016610a412081c1039a06cc0d8916d04f2525c2ed40278092009c00f80a32496143c1cc808101b2017c08d8e832c7a045c791408182363eaa02fc00d008a1d14427921b0e7e47b42e593bb038206cc133811b22fe4604253866726a501260518027003e017cb1e808103aa3e948b18f1d044200440248e7d01d60212040d63d01020074088408181023ea47d683b30d7e589c2688fae8103006411080430d7e02041d980832a120234792918509a2034a046d3312c4e13242688f3b204d020e1d9815f01063c940848e8481070ecc2539627009213447434081a2f2) (q (ReplayFast.packedGroup 6 0x9e002801502da01dc88d80272239011e10c830b06320c441b4835f2b4e001400a81e9009a151c29f80470306175cacb8049045602ac1f980572b02184a02bc6bf054a527c3a5860680932d74225860f2c5200b2023c53f0a8e00440528005002a004c04b80470826025415340478206151c102800523ea48ec3d581a726f6011c02486bf269a1b9c32781770c1e191405c404780220014023850f015e16b2026c0a508020ffcac286e90dd610742d382ed0ca612b4152844b2a3a1cd406d4049800a005413940478c76581430181d70a5a060201dc11d000900ce028801101525454011403181e20012017c11b2c7a001400a801f05e205b408386bf0a1e0094010803b00e2009e0e89124804b1b2c00281a922523e540fa912e80471b2c002801502da448489b809d1e2607143f14017822a189a009c2f1025d004600f8016800b001400f80170022008c00980251d2612e475a402580da015c8d54013800a004401280130046028c02e8057230e3f9c08291e4804b010400f8026804700440208005003e008c0128027a206040c072863716ba009c783840328aa43f2012c013004a00bc0518fe2805f00bc214888d21662be48c1402f808601048e1923b0f6e4eec14280ff26b6055426480e906ad0096009865b0082007c012805d004e00bc03584290062010c10081fb01623ec2018c63b00261cfc04c826f1f6245ac110943a805f009c31d8543014e57a4023402780ba01842a18026804b004c58780a31fba0884021873f0ece00949df91f51e9e081402585dd084201fc214926e804b09bc8be402380220014076801f00da438411c806d004601748d6402380da007c870915f04de0282008c005003e00bc008802303ca4382011c01101f6004400c803102363efc8ce91950046010c0f68f3329c204948d1802d004a09348d640318c6e17540f68f33024a00fc8d1923b0f6e00c2008c01f0022440c00980231ea600fc91d87ab014602940264011803e0124019805f002245d202fc02d0026046c051801122d63ec4a708043004a09348c440118022099c0118069014a035c43280bc8093028c0814033806645f409280c68067004c0118033010204940518fdc8067172c08281c91e9e47749df801d04de0322017c005003e3ac473380ef1d1203b40178eab01f204942e58e150c6e38ba017c01f1cce03bc008826f1d6a007475b810504ad00462b38098801f046c024400580660014007802f002100ee36580a9223900be052881520f1004608d8e79227a44cc841806d00a222342a78df901d6449c0c484290896100c0569453228a18eca4983e50c0214ac24a400f800a00cc008800f224e1fa4841400f80660014008800f1cd602a4724400f8066046c0028011001e008688d80a920ed003e0198005002202940079074802300841be811b004600bc008813f1e1a3c64995924b2a123c5402f80d8805f00ec8418f19007e014408d9133005e0744029c01d22a100be08d9133229e00bc0478fa08077046c287803b20ee44bc028880903ea3e5201dc50f0076023c404907e807700bc0528f6c805f00bc052907e805f53843fb8827008648ec43684a703ea19949a983b128ba03349138051099e0ebc2ad8d49024d00861be8e791c92143c02888092a2a39d470e816d03e90016019802f00760df40028021029a58f40a54021805e00ec01980051cf2143c73a84a7023639b40478e1d2b2a209cb0e8108800b046c0029133014602b4003802100963c62010c0a31f42565402287450f1e2adc3d587f7020e01348648021228a44641d980d305be2e0c03a838a800b001c0378053009e004428780051f3a565440186bf229a00949c69140800b004402284a7042e033491383ad0a62100c1fd8437000901be029850f000e012c78a84a70d7e036478b80850135014e287811b225e028c7ca80531e1a012cb1e808d03e9014e08d84830a1e44bc253837d008a004402990bd2496542402f9131221a44ac38486af01964032029c10700a64034000910c80a7004402980a306fa120c02687ab0fea48741c58087075a033a026c20b00a61f640d581c104ce07cc97e403b806600bc08d803b0a1e0074893913301fa454201dc033005e00ec05191230236446c89386bf224a13448858f931b0e362c06e87cd0fa21f4c8f88873243a00941cf83a1091a587488f83b7085a14cc05d403b806601340198419005e041c0078e791a960422007c41916ba4f1c016855907260e5c1d6849d2452038c78c8fa1203200ec007855f0206454452b831500e602d42ed404d8832046c73680df226500be019802f009a087440a9126809b447489e80e31cdd00be019809f00de44f473780a3005e44d489e850f2272443ca9f81032496013489d402f8a1e041c08d86bf00f6443c89d82df01360eb411e900f01ee03d40108237005d026eb0296310136078c0f3852b182101be40a80a300ae453c88c806f015b004c0088c4f020501be5c18af904ce01bc081409f823644cc40a912880db106497780c48067028c739803300da4482043c4890916132429880f5111616ac2e29461010d00ce01991372296103c2ac8419072644b41cb83ad093a48a452b90130a8e1dfc07a85a907f501b603680130022040cb1e8f1280db02948a58033226e02747cd804329c2209c3fb806d0992) (ReplayFast.packedGroup 6 0x6a4009911d08524d7c8054019802202948394003800a004400380032012446485c800b0e7e47c428791150032442c6b08359032e10a42018b37221d0066008802b2225000e0028011000e00647fb82df001640649f88003018240543fb81cf20150066008801905be43240088005278a1f449f8941b00a6453a00cc2df000a004400c818500164fc400191470fee00dc24e805b194644849f09136803300ac0028011002a052c91d873f0fa247c4a0d8265050a00641da8d6100020d6499f84290806132459b86f72b8500660088005002a052c85d912515f200748914017802e00440218045007e006475f8ee510123c4a00cc0112a2a177483e844b1ed9005e008914b0086005c31b8fa0802f004401f8f18802300ec0028015003e040c0c28637009e112ca52812f00221f5c00f818c8023007c0038011200d001e0028015002e001c20c839715820e4c013803107de00d41188019229500d60cc8006806310642e885c9109211bc09d84b9137d009e0038419002e07e2003c0070096013c00b8005004e046c7f18031006a040c339914a806b005c013811b003e452a013c03d006a001c0278026806b001400a8007009600f40978017224e005c003804f009600e40708034807b005c003804f009600e40708005002a007c0b69127006b3c646d28da11f4244cc014c00501660ed439f800306b205c4a1e875f0fee1014203842d00520e2c28d82bd2605009e01d8102802f005c00880a5004e41f401e8039009e012c7cd8f13006a10a41fa9635228e011c02491370082526c24e804c8093448400280090166129c3a181a1012203343b2810d03ee0192023c005001200449f08393072e44dc1d6849d00f2011a01ac0050022009c01e804b1e26002401c8017006a44dc024912108320e5c30b83fb109251ea024c011023e451c25380cd259a489a006d121000a0034024403d8d26009c00b80a500aa04c402b8059000a0044890800d20fa44dc789803d01aa44b404e84450fc656547cd4059800a0044890800d226e02746524055802244dc00280150df6451c02a85dd294a05b405b912080ab004437d914720fa44dc002801500b257a41ff959302da3c4c2019121007a0d6458b912d2b2a11147cd4027802e009c02a83fd07fe016602f802c80ab009c00b80552ba200b202ac0a500962d741fd84470c361bfc432884d028a222a013c0270842107405291d4804f00ac00b80550a1e016405280610a8e14fc2638523004e2d744454027802e015428780a500b2018429f84c70a5214acb1885230d3a14c42ee849d0236004420183f7000a00540b6802729be020c04540618a1e01841fd841d098e171c291888a80b3046c00b8055088e10dc02c844b014a222a02fc3f32ba101665168a8314aa2e2a02ac54d0cae00d49e984990a8a111c21b8a55168e186200bc011002e01049f0854d293653c42788035093a139439b842903fe0136002912114da44b2018c005001a002479740178062012c01c8011000a005c20c9215072e0eb424e802b226e3c4c0048047019a0f2c298812907f5011e068912c805710641cb8ac1005a04cc42685710a8e1b8452b88490c49005e018804b009e00e4102801101c2001400a816d002e363c787911d1b263e5c0599137013e0ed4023849d00560e24201804d0ff21d8c57a8064809b00141da8031009e02946b0839f085213241fd8547111500ae00283b501661fbc3f891f10ebe1d946b0802b00520194215842d057a10c2023c005076a02cc1c58a6d0fde1fc4215842d23e21d7c3b2839f005600a40338515057a577c0804017800a00540088031009605b401c8047002e448439f91f12656492c8a3804d070a44b2026c005224202248a4401780220294023820f000a0054018804b02da00e408d86bf0e7e1d148f887cf00e6176c38b804d0292099c00b80f3050a0cec130862d22164f4488640178bb61c5c0168341066e005c316860d07f21ba2026c11b009e029431d805500f6189c22394bb257d011e0028015002200c4025816d009e00e410280a50206011c026863b0a1e1cec90281a726f616b41638af920f501368fa850f03b1011e018804f0206001400a8011009605b401c8205014a011c10c835f06d24c5c0f48059009a41f488982df0d42048c0ec404d814a49a431382a52a3a03ca023c04b009e00e41028011000a0d8c1b58371049209440238f6d20ea3b9483e813524d241ec2878176808f001400a801102da081402c8047009a046c7894059800a448493481730a1e01f488f404d80220014023811b1f3607bc091913f0d7e05da023c205000a048c91d95910f561fdc9bd8047013a129c934807d2281011e00282af00b60eb48968059225500c60528693008e083c128824904aa084410282f106e2004400280150296017c018907d009a4482018c3710022046c04992690a1e040c03e8027012e00140188f0d225604d47ca405f8022001485f9137223a046c934850f225201f40319134808f1a4c1028011014a001400a80472c7a1774af493c7085214c40a580a30206015c08d850f00be41e488e91392a7e443a02fc0a5000a017c83a907f20ee129c536405f808a47d406682672a35015e34980a5002258f40028015278e052c83e9121226e0136ac8809d0fc5011e93280468093001489080d52259))) (q (ReplayFast.packedGroup 4 0x44dc02e914880170014b1e8011002a1afc015816d004648ec83b800b2261008e0028011002a05b491d87d1004241d49f9912480431cfc8f88011000e00141da83591ac24cfc2018429166e0c0200dc011102a443a000c0170012000cb1e8011000a005400d8001221a058435f87fb222e0ed405f910a8037001c0088005002a34c4696900d0182402c76a816701aa00a40278bb680031afc0038483002e0024001801105520c04283801b21024524000802b2249006e002963d00220054016850f003641dc6a48d4d029e41fc96392f90ff64d7c25284a10b0e116c093401b852e001400882df283656e463487cd0f9e1b7443990ff190e1a3432e8f14803300440028f1320fa4f2c005c2df00350026001963d0022001c002811b22963c4c9258009001641f4809911302ca4522005c11b0022452c02880a90045000e00880030236452c01980110006046c83e80110006046c8a58041226e001c8099113000201e489040038022001c0028003201a443485e800b24761f44009907705be2be4a0d912f003a44c2009c011226644b408380511012008428780248007000c00c8013003e0144002801101e20bc4893401f8022420a009c0050022004c82f800b24761eac287907f04de53f49f840138022001c002801500a202a4365841f2a2a) (q (ReplayFast.packedGroup 2 0x54b1e801100a20bc40b68013001a03c48938051101200ba000c0170012000cb1e8011000e001400a80012296446400f91331e32406416f93cb0fa2506c8a8801d00ba453c007913d032e449a000c0170012000cb1e8011000e001400a80010036002c80680c12016059c35f8020801758f4008800b0032) (ReplayFast.packedGroup 0 0x2e000c0048001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42085 : (runProg 6 (evenMask 217) (s42085,get4 s42085 0) p42085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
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
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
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
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h76 h83 h85 h89 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s42085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7316 u55 55),(R u1 Z4 1)⟩,⟨(R u53 (R u21 Z1062 21) 53),Z4698,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z5442,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6717,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z298 u66 66),Z3860,(R Z7421 u83 83),(R Z298 u66 66)⟩,⟨(R u74 Z1353 74),(R Z4926 u76 76),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2079,Z5693,Z2079,Z2079⟩,⟨Z2999,(R Z6833 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u10 10),Z4146,(R Z7562 u55 55),(R Z588 u10 10)⟩,⟨(R u32 Z1532 32),Z5082,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R u118 Z3193 118),Z6952,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z772,Z4410,(R (R Z7728 u55 55) u89 89),Z772⟩,⟨Z1725,Z5258,Z1725,Z1725⟩,⟨Z2399,Z6393,Z2399,Z2399⟩,⟨Z3432,(R Z7084 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3701,(R Z7347 u89 89),Z158⟩,⟨(R u21 Z1160 21),(R Z4743 u76 76),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5476,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2823,Z6738,Z2823,Z2823⟩⟩,⟨⟨Z340,Z3882,Z7459,Z340⟩,⟨Z1405,(R Z4973 u76 76),Z1405,Z1405⟩,⟨Z2139,Z5742,Z2139,Z2139⟩,⟨Z3044,Z6867,Z3044,Z3044⟩⟩,⟨⟨Z646,Z4210,(R (R Z7593 u55 55) u83 83),Z646⟩,⟨(R u32 Z1574 32),Z5143,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),(R Z6153 u55 55),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3258,(R Z6986 u89 89),Z3258,Z3258⟩⟩,⟨⟨Z897,Z4486,Z7757,Z897⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5293,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R (R Z6445 u61 61) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R (R Z7106 u61 61) u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3758,(R Z7369 u61 61),(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),Z4778,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z2014 101),Z5582,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2872,Z6776,Z2872,Z2872⟩⟩,⟨⟨Z385,Z4018,(R Z7495 u83 83),Z385⟩,⟨(R u32 Z1432 32),(R Z5011 u76 76),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),Z5848,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3088,(R Z6890 u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z693 u10 10),Z4274,(R Z7620 u83 83),(R Z693 u10 10)⟩,⟨(R u96 Z1606 96),Z5173,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u101 Z2330 101),Z6287,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3320,Z7016,Z3320,Z3320⟩⟩,⟨⟨Z989,Z4550,(R Z7792 u55 55),Z989⟩,⟨Z1834,Z5353,Z1834,Z1834⟩,⟨(R u48 Z2469 48),(R Z6565 u61 61),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3514,Z7138,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z265,Z3830,(R Z7400 u89 89),Z265⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4864,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z5646,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R Z6802 u55 55),Z2962,Z2962⟩⟩,⟨⟨Z512,(R Z4082 u76 76),(R Z7530 u61 61),Z512⟩,⟨(R Z1489 u61 61),Z5058,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨Z3143,(R Z6931 u61 61),Z3143,Z3143⟩⟩,⟨⟨Z740,Z4342,(R Z7698 u89 89),Z740⟩,⟨(R u96 Z1644 96),Z5223,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6338,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,Z7059,Z3357,Z3357⟩⟩,⟨⟨Z1030,Z4634,(R (R Z7850 u55 55) u61 61),Z1030⟩,⟨Z1860,Z5393,Z1860,Z1860⟩,⟨(R u112 Z2487 112),(R Z6640 u55 55),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7168 u55 55),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3658,(R (R Z7321 u83 83) u89 89),(R u1 Z36 1)⟩,⟨(R u21 Z1100 21),Z4718,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5449,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R Z2679 u115 115),Z6722,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z309,Z3864,(R Z7442 u89 89),Z309⟩,⟨Z1363,(R Z4933 u76 76),Z1363,Z1363⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5697,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R Z6838 u61 61) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z620,Z4162,(R Z7566 u61 61),Z620⟩,⟨(R u96 Z1546 96),Z5097,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨(R (R Z3233 u55 55) u61 61),(R (R Z6960 u83 83) u89 89),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z777,Z4426,(R (R Z7732 u61 61) u89 89),Z777⟩,⟨(R (R Z1735 u33 33) u50 50),Z5262,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z6410 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,Z7089,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3707,(R (R Z7352 u61 61) u89 89),(R Z163 u3 3)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4751,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6744 u55 55),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z3886,Z7472,(R Z348 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z4982 u76 76),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2150,Z5746,Z2150,Z2150⟩,⟨(R Z3050 u115 115),Z6872,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z653,Z4226,(R Z7598 u83 83),Z653⟩,⟨(R u32 Z1578 32),Z5147,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z6234,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3262,(R (R Z6991 u61 61) u89 89),Z3262,Z3262⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4502,(R (R Z7765 u55 55) u61 61),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5304,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2436 112),(R Z6498 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R Z7122 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R Z7382 u61 61),(R u65 Z225 65)⟩,⟨(R u96 Z1229 96),Z4789,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u101 Z2018 101),Z5597,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u118 Z2882 118),(R Z6780 u83 83),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z392,Z4034,(R (R Z7500 u61 61) u83 83),Z392⟩,⟨(R u96 Z1450 96),(R Z5016 u76 76),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,(R Z5951 u61 61),Z2189,Z2189⟩,⟨Z3098,Z6895,Z3098,Z3098⟩⟩,⟨⟨(R u74 Z702 74),Z4290,(R (R Z7628 u55 55) u83 83),(R u74 Z702 74)⟩,⟨(R u32 Z1627 32),Z5179,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u101 Z2336 101),(R Z6297 u83 83),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3325,(R Z7021 u61 61),Z3325,Z3325⟩⟩,⟨⟨Z993,Z4566,(R Z7796 u61 61),Z993⟩,⟨Z1846,Z5374,Z1846,Z1846⟩,⟨(R u112 Z2474 112),Z6574,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3536,Z7143,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z272,Z3843,Z7405,Z272⟩,⟨Z1309,(R Z4904 u76 76),Z1309,Z1309⟩,⟨(R u48 Z2048 48),Z5657,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6807 u83 83) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z531,(R Z4098 u76 76),Z7536,Z531⟩,⟨(R (R Z1514 u85 85) u89 89),Z5064,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2224,(R Z6014 u55 55),Z2224,Z2224⟩,⟨(R Z3155 u117 117),Z6936,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z748,Z4362,(R Z7703 u89 89),Z748⟩,⟨(R u96 Z1648 96),Z5229,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R Z6358 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,(R Z7067 u61 61),Z3385,Z3385⟩⟩,⟨⟨(R Z1036 u83 83),Z4650,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1866,Z5401,Z1866,Z1866⟩,⟨Z2645,(R Z6658 u55 55),Z2645,Z2645⟩,⟨Z3619,(R Z7172 u61 61),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3677,(R Z7326 u83 83),(R u1 Z42 1)⟩,⟨(R u118 Z1137 118),(R Z4733 u76 76),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1951 101),Z5459,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u118 Z2780 118),Z6728,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3874,Z7447,(R Z322 u3 3)⟩,⟨Z1373,(R Z4944 u76 76),Z1373,Z1373⟩,⟨Z2112,Z5716,Z2112,Z2112⟩,⟨Z3026,Z6846,Z3026,Z3026⟩⟩,⟨⟨Z628,Z4178,(R (R Z7582 u83 83) u89 89),Z628⟩,⟨(R u96 Z1556 96),Z5122,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2247 48),(R Z6098 u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3249,(R Z6965 u83 83),Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4446,Z7738,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5266,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2408 48),(R Z6422 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,(R (R Z7096 u83 83) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z3718,(R Z7358 u55 55),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4758,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R Z2001 u37 37) u55 55),Z5521,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R (R Z2861 u54 54) u55 55),Z6765,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z353,Z3986,(R Z7484 u55 55),Z353⟩,⟨(R u32 Z1418 32),(R Z4995 u76 76),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z5770,Z2164,Z2164⟩,⟨Z3075,(R (R Z6880 u55 55) u61 61),Z3075,Z3075⟩⟩,⟨⟨(R Z665 u73 73),Z4242,(R Z7603 u83 83),(R Z665 u73 73)⟩,⟨(R u32 Z1582 32),Z5152,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,(R Z6243 u83 83),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6999,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4518,(R Z7778 u55 55),(R (R Z932 u66 66) u114 114)⟩,⟨Z1820,Z5330,Z1820,Z1820⟩,⟨(R u48 Z2458 48),(R Z6525 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R (R Z7127 u61 61) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3794,(R Z7387 u61 61),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u96 Z1238 96),Z4816,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z5607,Z2022,Z2022⟩,⟨(R u113 Z2927 113),Z6787,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z404,(R Z4050 u76 76),(R Z7516 u89 89),Z404⟩,⟨Z1466,(R Z5032 u76 76),Z1466,Z1466⟩,⟨Z2203,Z5966,Z2203,Z2203⟩,⟨Z3103,(R Z6900 u61 61),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z715 74),Z4306,(R (R Z7632 u61 61) u83 83),(R u74 Z715 74)⟩,⟨(R u32 Z1632 32),Z5186,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2340,(R Z6306 u89 89),Z2340,Z2340⟩,⟨Z3331,(R Z7032 u55 55),Z3331,Z3331⟩⟩,⟨⟨Z1005,Z4582,(R (R Z7829 u55 55) u61 61),Z1005⟩,⟨Z1851,Z5378,Z1851,Z1851⟩,⟨(R u112 Z2478 112),(R Z6587 u55 55),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3560,Z7155,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z282,Z3850,(R Z7410 u61 61),Z282⟩,⟨Z1322,(R Z4910 u76 76),Z1322,Z1322⟩,⟨(R u112 Z2064 112),Z5663,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z6812 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z557,(R Z4114 u76 76),(R Z7548 u55 55),Z557⟩,⟨(R (R Z1518 u85 85) u89 89),Z5069,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2228,(R Z6026 u61 61),Z2228,Z2228⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z6942 u55 55),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z763,Z4378,(R Z7715 u89 89),Z763⟩,⟨(R u96 Z1652 96),Z5247,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6366,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7072,Z3394,Z3394⟩⟩,⟨⟨(R Z1040 u83 83),Z4666,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1870,Z5406,Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),Z6667,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3635,(R Z7303 u55 55),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3686,(R (R Z7331 u61 61) u83 83),Z153⟩,⟨(R Z1142 u85 85),(R Z4738 u76 76),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5468,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6733,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z330,Z3878,(R Z7452 u61 61),Z330⟩,⟨Z1380,(R Z4954 u76 76),Z1380,Z1380⟩,⟨(R (R Z2134 u73 73) u97 97),Z5727,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3032,(R Z6852 u55 55),Z3032,Z3032⟩⟩,⟨⟨Z638,Z4194,(R (R (R Z7587 u61 61) u83 83) u89 89),Z638⟩,⟨(R u96 Z1560 96),Z5138,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),(R Z6126 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3253,(R (R Z6970 u61 61) u83 83),Z3253,Z3253⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R Z7750 u55 55),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5271,Z1765,Z1765⟩,⟨(R u112 Z2428 112),(R (R Z6433 u55 55) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R Z7101 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3724,Z7364,Z194⟩,⟨(R u32 Z1209 32),Z4772,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2007 101),Z5541,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2866 u54 54),Z6770,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z379,Z4002,(R (R Z7490 u83 83) u89 89),Z379⟩,⟨(R u32 Z1425 32),(R Z4999 u76 76),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,Z5800,Z2170,Z2170⟩,⟨Z3081,Z6885,Z3081,Z3081⟩⟩,⟨⟨(R Z670 u73 73),Z4258,(R Z7615 u83 83),(R Z670 u73 73)⟩,⟨(R u96 Z1602 96),Z5160,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2319 u37 37) u61 61),Z6266,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7005 u55 55),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4534,(R Z7783 u55 55),(R (R Z958 u17 17) u51 51)⟩,⟨Z1825,Z5343,Z1825,Z1825⟩,⟨(R u48 Z2462 48),Z6543,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,(R Z7133 u55 55),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z260,Z3826,Z7395,Z260⟩,⟨(R u96 Z1245 96),Z4860,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z5624,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2942 u89 89),Z6796,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R Z4066 u76 76),(R (R Z7521 u61 61) u89 89),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76)⟩,⟨(R u21 Z1477 21),(R Z5043 u76 76),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2209,(R Z5977 u83 83),Z2209,Z2209⟩,⟨Z3135,Z6923,Z3135,Z3135⟩⟩,⟨⟨Z736,Z4326,(R (R Z7693 u55 55) u89 89),Z736⟩,⟨(R u32 Z1639 32),Z5203,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),Z6322,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7036 u61 61),Z3339,Z3339⟩⟩,⟨⟨Z1015,Z4610,(R (R Z7839 u55 55) u61 61),Z1015⟩,⟨Z1856,Z5383,Z1856,Z1856⟩,⟨(R u112 Z2482 112),Z6595,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z293,Z3856,(R Z7416 u83 83),Z293⟩,⟨(R u74 Z1347 74),(R Z4921 u76 76),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2071 112),Z5671,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),(R (R Z6817 u61 61) u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4130,Z7554,(R (R Z563 u67 67) u76 76)⟩,⟨(R u32 Z1522 32),Z5077,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2232,Z6046,Z2232,Z2232⟩,⟨(R Z3184 u54 54),(R Z6946 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z767,Z4394,(R Z7720 u89 89),Z767⟩,⟨(R u96 Z1656 96),Z5253,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6378,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3424,Z7079,Z3424,Z3424⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z4682,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u101 Z1912 101),Z5416,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2671,(R (R Z6700 u55 55) u61 61),Z2671,Z2671⟩,⟨Z3642,(R Z7309 u89 89),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3651,Z7317,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4706,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1924,Z5444,Z1924,Z1924⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6718 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R Z299 u66 66),Z3861,(R (R Z7422 u61 61) u83 83),(R Z299 u66 66)⟩,⟨(R Z1355 u89 89),(R Z4927 u76 76),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨Z3005,(R (R Z6835 u55 55) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z590,Z4150,(R (R Z7563 u55 55) u61 61),Z590⟩,⟨(R u32 Z1533 32),Z5083,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2237,Z6066,Z2237,Z2237⟩,⟨(R u118 Z3201 118),(R Z6955 u55 55),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z773,Z4414,(R (R (R Z7729 u55 55) u61 61) u89 89),Z773⟩,⟨Z1727,Z5259,Z1727,Z1727⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3433,Z7085,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R (R Z7349 u55 55) u89 89),Z159⟩,⟨(R Z1173 u55 55),(R Z4744 u76 76),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u118 Z1962 118),Z5480,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2833,Z6739,Z2833,Z2833⟩⟩,⟨⟨Z341,Z3883,(R Z7460 u61 61),Z341⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z4979 u76 76),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2141,Z5743,Z2141,Z2141⟩,⟨(R Z3046 u115 115),(R Z6868 u61 61),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z647,Z4214,(R Z7594 u83 83),Z647⟩,⟨(R u32 Z1575 32),Z5144,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R Z6154 u55 55),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3259,(R (R Z6988 u55 55) u89 89),Z3259,Z3259⟩⟩,⟨⟨Z900,Z4490,(R Z7758 u61 61),Z900⟩,⟨Z1796,Z5298,Z1796,Z1796⟩,⟨(R u112 Z2433 112),(R (R Z6446 u61 61) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R Z7118 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3759,Z7377,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1218 32),Z4779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z2015 101),Z5587,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2876,Z6777,Z2876,Z2876⟩⟩,⟨⟨Z386,Z4022,(R (R Z7497 u55 55) u83 83),Z386⟩,⟨(R u96 Z1440 96),(R Z5013 u76 76),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z5858,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3092,Z6891,Z3092,Z3092⟩⟩,⟨⟨(R Z694 u10 10),Z4278,(R Z7621 u83 83),(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),Z5174,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u101 Z2332 101),(R Z6289 u61 61),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3321,(R Z7018 u55 55),Z3321,Z3321⟩⟩,⟨⟨Z990,Z4554,(R (R Z7793 u55 55) u61 61),Z990⟩,⟨Z1843,Z5357,Z1843,Z1843⟩,⟨(R u48 Z2471 48),(R Z6566 u61 61),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,Z7139,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z267,Z3831,Z7401,Z267⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4885,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5653,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z6803,Z2965,Z2965⟩⟩,⟨⟨Z518,(R Z4086 u76 76),Z7532,Z518⟩,⟨Z1502,Z5061,Z1502,Z1502⟩,⟨Z2218,Z6002,Z2218,Z2218⟩,⟨Z3147,Z6932,Z3147,Z3147⟩⟩,⟨⟨Z745,Z4346,(R Z7699 u89 89),Z745⟩,⟨(R u96 Z1645 96),Z5224,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6346 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,Z7061,Z3372,Z3372⟩⟩,⟨⟨Z1031,Z4638,(R (R Z7851 u55 55) u61 61),Z1031⟩,⟨Z1863,Z5395,Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z6646,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R (R Z7169 u55 55) u61 61),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3660,(R Z7322 u83 83),(R u1 Z38 1)⟩,⟨(R u21 Z1101 21),Z4722,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1946 u37 37),Z5453,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u118 Z2774 118),Z6724,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z310,Z3866,(R (R Z7443 u61 61) u89 89),Z310⟩,⟨Z1369,(R Z4934 u76 76),Z1369,Z1369⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5701,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6839,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4166,(R (R Z7578 u83 83) u89 89),Z621⟩,⟨(R u96 Z1547 96),Z5100,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2241,(R Z6088 u55 55),Z2241,Z2241⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z6961 u83 83),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4430,Z7734,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5263,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6411 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,(R Z7091 u55 55),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3708,Z7353,(R Z164 u3 3)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4752,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1984,Z5494,Z1984,Z1984⟩,⟨(R Z2837 u117 117),Z6745,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z349 u67 67),(R Z3974 u76 76),(R Z7473 u61 61),(R Z349 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z4984 u76 76),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2158 u10 10),Z5761,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3051 u115 115),(R Z6873 u61 61),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z654,Z4230,(R Z7599 u83 83),Z654⟩,⟨(R u32 Z1579 32),Z5149,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z6238,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6992,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4506,(R Z7767 u61 61),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5305,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2437 112),(R Z6506 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7124 u55 55) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3763,(R Z7384 u55 55),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1232 96),Z4791,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u101 Z2019 101),Z5598,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2891,Z6783,Z2891,Z2891⟩⟩,⟨⟨Z398,Z4038,(R Z7512 u89 89),Z398⟩,⟨(R u96 Z1452 96),(R Z5017 u76 76),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨Z3099,(R Z6897 u55 55),Z3099,Z3099⟩⟩,⟨⟨(R u74 Z703 74),Z4294,(R (R (R Z7629 u55 55) u61 61) u83 83),(R u74 Z703 74)⟩,⟨(R u32 Z1628 32),Z5183,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2337,(R Z6298 u83 83),Z2337,Z2337⟩,⟨Z3326,(R Z7023 u55 55),Z3326,Z3326⟩⟩,⟨⟨Z995,Z4570,(R Z7819 u55 55),Z995⟩,⟨Z1847,Z5375,Z1847,Z1847⟩,⟨(R u112 Z2475 112),Z6575,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3553,(R Z7144 u61 61),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z275,Z3847,(R Z7407 u55 55),Z275⟩,⟨Z1312,(R Z4906 u76 76),Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z5658,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2973,(R Z6808 u83 83),Z2973,Z2973⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4102 u76 76),Z7537,(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5065,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨(R Z3156 u117 117),Z6937,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z749,Z4366,(R (R Z7704 u61 61) u89 89),Z749⟩,⟨(R u96 Z1649 96),Z5235,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z6359 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7068,Z3388,Z3388⟩⟩,⟨⟨(R Z1037 u83 83),Z4654,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1867,Z5402,Z1867,Z1867⟩,⟨Z2646,(R Z6660 u55 55),Z2646,Z2646⟩,⟨Z3620,(R Z7294 u83 83),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3680,(R (R Z7328 u55 55) u83 83),(R u1 Z45 1)⟩,⟨(R u118 Z1139 118),(R Z4734 u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5463,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6729,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3875,(R Z7449 u55 55),(R Z323 u3 3)⟩,⟨Z1374,(R Z4945 u76 76),Z1374,Z1374⟩,⟨(R Z2130 u97 97),Z5719,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3028,(R Z6847 u61 61),Z3028,Z3028⟩⟩,⟨⟨Z632,Z4182,(R (R (R Z7584 u55 55) u83 83) u89 89),Z632⟩,⟨(R u96 Z1557 96),Z5127,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),Z6106,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3250,(R (R Z6967 u55 55) u83 83),Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4454,Z7739,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5267,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2409 48),(R Z6423 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3454,(R Z7097 u83 83),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3719,Z7360,(R (R Z190 u66 66) u67 67)⟩,⟨Z1201,Z4763,Z1201,Z1201⟩,⟨(R Z2002 u55 55),Z5525,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z6766 u83 83),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨Z354,Z3990,(R (R Z7485 u55 55) u61 61),Z354⟩,⟨(R u32 Z1419 32),(R Z4996 u76 76),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z5772,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3077,Z6881,Z3077,Z3077⟩⟩,⟨⟨(R Z666 u73 73),Z4246,(R (R Z7604 u61 61) u83 83),(R Z666 u73 73)⟩,⟨(R u96 Z1599 96),Z5153,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2302,(R Z6250 u89 89),Z2302,Z2302⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7000 u61 61),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4522,Z7779,(R (R Z933 u66 66) u114 114)⟩,⟨Z1821,Z5331,Z1821,Z1821⟩,⟨(R u48 Z2459 48),(R (R Z6530 u61 61) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z247,Z3799,(R Z7392 u55 55),Z247⟩,⟨(R u96 Z1241 96),Z4819,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,Z5611,Z2023,Z2023⟩,⟨(R u113 Z2930 113),(R Z6792 u61 61),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z405,(R Z4054 u76 76),(R (R Z7518 u55 55) u89 89),Z405⟩,⟨(R u21 Z1471 21),(R Z5036 u76 76),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨Z3104,Z6917,Z3104,Z3104⟩⟩,⟨⟨Z721,Z4310,(R Z7688 u89 89),Z721⟩,⟨(R u32 Z1633 32),Z5188,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u101 Z2341 101),(R Z6307 u89 89),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3333,(R (R Z7033 u55 55) u61 61),Z3333,Z3333⟩⟩,⟨⟨Z1008,Z4586,(R Z7832 u61 61),Z1008⟩,⟨Z1852,Z5380,Z1852,Z1852⟩,⟨(R u112 Z2479 112),(R Z6588 u55 55),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3561,Z7156,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z287,Z3852,(R (R Z7412 u83 83) u89 89),Z287⟩,⟨(R Z1328 u10 10),(R Z4914 u76 76),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2065 112),Z5665,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R (R Z6814 u55 55) u83 83),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z4118 u76 76),Z7550,(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨Z1519,Z5070,Z1519,Z1519⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨(R (R Z3180 u54 54) u61 61),Z6943,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z764,Z4382,(R Z7716 u89 89),Z764⟩,⟨(R u96 Z1653 96),Z5248,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z6373,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7073,Z3395,Z3395⟩⟩,⟨⟨Z1041,Z4670,Z1041,Z1041⟩,⟨(R u101 Z1899 101),Z5407,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6692 u55 55),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3637,Z7305,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3688,(R Z7343 u89 89),Z154⟩,⟨Z1148,(R Z4739 u76 76),Z1148,Z1148⟩,⟨(R u101 Z1957 101),Z5472,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6734,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z334,Z3879,Z7454,Z334⟩,⟨Z1383,(R Z4959 u76 76),Z1383,Z1383⟩,⟨(R (R Z2135 u73 73) u97 97),Z5733,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3035,Z6854,Z3035,Z3035⟩⟩,⟨⟨(R Z639 u9 9),Z4198,(R Z7588 u83 83),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5139,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),Z6130,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3254,(R Z6982 u89 89),Z3254,Z3254⟩⟩,⟨⟨Z883,Z4474,Z7752,Z883⟩,⟨Z1770,Z5272,Z1770,Z1770⟩,⟨(R u112 Z2429 112),(R (R Z6434 u55 55) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,(R (R Z7103 u55 55) u83 83),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,(R Z7366 u55 55),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z4773,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5543,Z2009,Z2009⟩,⟨(R u118 Z2867 118),Z6772,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z380,Z4006,(R Z7491 u83 83),Z380⟩,⟨(R u32 Z1426 32),(R Z5001 u76 76),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2171 74),Z5819,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3082,Z6886,Z3082,Z3082⟩⟩,⟨⟨Z671,Z4262,(R Z7616 u83 83),Z671⟩,⟨(R u96 Z1603 96),Z5163,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2326 101),(R Z6278 u55 55),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4538,Z7784,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1826,Z5347,Z1826,Z1826⟩,⟨(R u48 Z2464 48),(R Z6556 u55 55),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3509,Z7134,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z261,Z3827,(R Z7396 u61 61),Z261⟩,⟨(R u96 Z1247 96),Z4861,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z5637,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z6797,Z2946,Z2946⟩⟩,⟨⟨(R (R u74 (R Z508 u73 73) 74) u76 76),(R Z4070 u76 76),Z7524,(R (R u74 (R Z508 u73 73) 74) u76 76)⟩,⟨Z1478,(R Z5052 u76 76),Z1478,Z1478⟩,⟨Z2212,(R Z5978 u83 83),Z2212,Z2212⟩,⟨Z3137,Z6925,Z3137,Z3137⟩⟩,⟨⟨Z737,Z4330,(R Z7694 u89 89),Z737⟩,⟨(R u32 Z1640 32),Z5211,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6324,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨Z1027,Z4614,(R Z7841 u61 61),Z1027⟩,⟨Z1857,Z5384,Z1857,Z1857⟩,⟨(R u112 Z2483 112),(R Z6597 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,Z7161,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3857,(R Z7417 u83 83),(R Z294 u66 66)⟩,⟨(R u74 Z1349 74),(R Z4922 u76 76),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2073 112),Z5679,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u114 114),(R Z6829 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4134,Z7555,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z5078,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2233,Z6048,Z2233,Z2233⟩,⟨(R u118 Z3189 118),(R Z6948 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z768,Z4398,(R Z7721 u89 89),Z768⟩,⟨(R u96 Z1658 96),Z5254,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),(R Z6386 u55 55),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,Z7080,Z3427,Z3427⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z4686,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5433,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2672,Z6701,Z2672,Z2672⟩,⟨Z3644,Z7311,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3654,Z7318,(R u65 Z29 65)⟩,⟨Z1095,Z4710,Z1095,Z1095⟩,⟨Z1937,Z5445,Z1937,Z1937⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6720 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z300,Z3862,(R Z7435 u89 89),Z300⟩,⟨Z1360,(R Z4931 u76 76),Z1360,Z1360⟩,⟨Z2084,Z5695,Z2084,Z2084⟩,⟨Z3006,(R Z6836 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z591 u10 10),Z4154,Z7564,(R Z591 u10 10)⟩,⟨(R u32 Z1534 32),Z5086,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z3207,Z6957,Z3207,Z3207⟩⟩,⟨⟨Z774,Z4418,(R Z7730 u89 89),Z774⟩,⟨Z1730,Z5260,Z1730,Z1730⟩,⟨(R u48 Z2402 48),(R (R Z6406 u83 83) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7086,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3704,(R Z7350 u89 89),Z160⟩,⟨Z1184,(R Z4745 u76 76),Z1184,Z1184⟩,⟨(R u118 Z1967 118),Z5488,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6741,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z346,Z3884,Z7468,Z346⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z4980 u76 76),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2142,Z5744,Z2142,Z2142⟩,⟨(R Z3047 u115 115),(R Z6870 u55 55),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z648,Z4218,(R Z7595 u83 83),Z648⟩,⟨(R u32 Z1576 32),Z5145,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6155 u55 55),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R Z6989 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4494,(R Z7763 u55 55),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5299,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2434 112),(R (R Z6447 u61 61) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7119 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3760,(R Z7379 u55 55),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1219 32),Z4785,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z2016 101),Z5588,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u118 Z2878 118),(R Z6778 u61 61),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z389,Z4026,(R Z7498 u83 83),Z389⟩,⟨(R u96 Z1444 96),(R Z5014 u76 76),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z5879,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3093,Z6892,Z3093,Z3093⟩⟩,⟨⟨Z695,Z4282,(R (R Z7622 u61 61) u83 83),Z695⟩,⟨(R u96 Z1608 96),Z5176,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,(R Z6290 u61 61),Z2333,Z2333⟩,⟨Z3323,Z7019,Z3323,Z3323⟩⟩,⟨⟨Z991,Z4558,Z7794,Z991⟩,⟨Z1844,Z5363,Z1844,Z1844⟩,⟨(R u112 Z2472 112),(R Z6567 u61 61),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3521,(R Z7141 u55 55),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z268,Z3832,Z7402,Z268⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4889,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5654,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6804,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z519,(R Z4090 u76 76),Z7533,Z519⟩,⟨Z1508,Z5062,Z1508,Z1508⟩,⟨Z2219,Z6005,Z2219,Z2219⟩,⟨(R Z3152 u117 117),(R Z6933 u83 83),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z746,Z4354,(R (R Z7701 u55 55) u89 89),Z746⟩,⟨(R u96 Z1646 96),Z5225,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6350 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,(R Z7064 u55 55),Z3375,Z3375⟩⟩,⟨⟨Z1034,Z4642,(R Z7852 u61 61),Z1034⟩,⟨Z1864,Z5397,Z1864,Z1864⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z6650 u61 61),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3617,Z7170,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7323 u83 83),(R u1 Z39 1)⟩,⟨Z1112,Z4726,Z1112,Z1112⟩,⟨(R (R Z1948 u37 37) u54 54),Z5454,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2775 118),Z6725,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z320,Z3868,Z7444,Z320⟩,⟨Z1371,(R Z4938 u76 76),Z1371,Z1371⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5711,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6841,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4170,(R (R Z7579 u83 83) u89 89),Z622⟩,⟨(R u96 Z1548 96),Z5110,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨(R Z3236 u55 55),(R Z6962 u83 83),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4434,Z7735,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5264,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6414 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,Z7093,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z186,Z3710,Z7355,Z186⟩,⟨(R (R Z1197 u83 83) u85 85),Z4756,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1995,Z5498,Z1995,Z1995⟩,⟨(R (R Z2839 u115 115) u117 117),Z6746,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z351 u67 67),Z3978,Z7476,(R Z351 u67 67)⟩,⟨Z1413,(R Z4985 u76 76),Z1413,Z1413⟩,⟨(R Z2159 u10 10),Z5764,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,(R Z6878 u55 55),Z3052,Z3052⟩⟩,⟨⟨Z658,Z4234,(R (R Z7601 u55 55) u83 83),Z658⟩,⟨(R u32 Z1580 32),Z5150,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),(R Z6241 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6994,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z4510,(R Z7768 u61 61),Z920⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u48 Z2456 48),(R (R Z6518 u55 55) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R Z7125 u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3764,Z7385,(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z4793,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z5602,Z2020,Z2020⟩,⟨(R u113 Z2921 113),Z6784,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z401,Z4042,(R Z7513 u89 89),Z401⟩,⟨(R u96 Z1457 96),(R Z5019 u76 76),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2197,Z5955,Z2197,Z2197⟩,⟨Z3100,Z6898,Z3100,Z3100⟩⟩,⟨⟨Z705,Z4298,(R Z7630 u83 83),Z705⟩,⟨(R u32 Z1629 32),Z5184,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u101 Z2338 101),(R Z6299 u83 83),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3327,Z7025,Z3327,Z3327⟩⟩,⟨⟨Z999,Z4574,Z7821,Z999⟩,⟨Z1848,Z5376,Z1848,Z1848⟩,⟨(R u112 Z2476 112),(R Z6585 u55 55),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3555,Z7152,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z276,Z3848,Z7408,Z276⟩,⟨Z1314,(R Z4907 u76 76),Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z5660,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2979,(R Z6809 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4106 u76 76),(R Z7538 u61 61),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5067,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2226,Z6022,Z2226,Z2226⟩,⟨(R Z3157 u117 117),Z6939,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z761,Z4370,(R Z7712 u89 89),Z761⟩,⟨(R u96 Z1650 96),Z5241,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6362,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,(R Z7069 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R Z1038 u83 83),Z4658,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1868,Z5403,Z1868,Z1868⟩,⟨Z2647,Z6665,Z2647,Z2647⟩,⟨Z3632,(R Z7296 u89 89),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3682,(R Z7329 u83 83),Z141⟩,⟨(R u118 Z1140 118),(R Z4736 u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1954 101),Z5466,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6730 u61 61),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3876,Z7450,(R Z326 u3 3)⟩,⟨Z1375,(R Z4946 u76 76),Z1375,Z1375⟩,⟨(R (R Z2131 u73 73) u97 97),Z5720,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3029,Z6849,Z3029,Z3029⟩⟩,⟨⟨Z633,Z4186,(R (R Z7585 u83 83) u89 89),Z633⟩,⟨(R u96 Z1558 96),Z5132,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),Z6110,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,(R Z6968 u83 83),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4458,(R Z7740 u61 61),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5269,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2410 48),(R Z6425 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,(R Z7098 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z3721,(R Z7361 u61 61),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R u32 Z1203 32),Z4768,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2004 101),Z5536,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6768 u89 89),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z377,Z3994,(R Z7487 u61 61),Z377⟩,⟨(R u32 Z1420 32),(R Z4997 u76 76),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z5775,Z2167,Z2167⟩,⟨Z3078,(R Z6882 u61 61),Z3078,Z3078⟩⟩,⟨⟨(R Z667 u73 73),Z4250,(R Z7612 u83 83),(R Z667 u73 73)⟩,⟨(R u96 Z1600 96),Z5155,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,Z6254,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7002,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4526,Z7780,(R (R Z934 u66 66) u114 114)⟩,⟨Z1822,Z5333,Z1822,Z1822⟩,⟨(R u48 Z2460 48),Z6534,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3503,Z7130,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z249,Z3800,(R Z7393 u55 55),Z249⟩,⟨(R u96 Z1242 96),Z4843,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z5616,Z2028,Z2028⟩,⟨(R u113 Z2933 113),(R Z6793 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4058 u76 76),(R Z7519 u89 89),(R u74 Z504 74)⟩,⟨Z1472,(R Z5038 u76 76),Z1472,Z1472⟩,⟨Z2205,Z5973,Z2205,Z2205⟩,⟨Z3132,(R Z6919 u83 83),Z3132,Z3132⟩⟩,⟨⟨Z724,Z4314,(R Z7690 u89 89),Z724⟩,⟨(R u32 Z1636 32),Z5197,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,Z6310,Z2344,Z2344⟩,⟨Z3335,Z7034,Z3335,Z3335⟩⟩,⟨⟨Z1011,Z4598,(R Z7837 u55 55),Z1011⟩,⟨Z1853,Z5381,Z1853,Z1853⟩,⟨(R u112 Z2480 112),Z6593,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3564,(R Z7157 u61 61),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z288,Z3854,(R Z7413 u83 83),Z288⟩,⟨(R Z1330 u10 10),(R Z4915 u76 76),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),Z5666,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z6815 u83 83),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z4122,(R Z7551 u61 61),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u32 Z1520 32),Z5071,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,⟨(R Z3181 u61 61),Z6944,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z765,Z4386,(R (R Z7717 u61 61) u89 89),Z765⟩,⟨(R u96 Z1654 96),Z5249,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z6374,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7075,Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1044 21),Z4674,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z5411,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6694 u55 55),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3639,(R Z7306 u61 61),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3697,(R Z7344 u89 89),Z155⟩,⟨(R u21 Z1149 21),(R Z4740 u76 76),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5474,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2821,(R Z6735 u83 83),Z2821,Z2821⟩⟩,⟨⟨Z335,Z3880,Z7455,Z335⟩,⟨Z1385,(R Z4960 u76 76),Z1385,Z1385⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨Z3037,(R Z6855 u61 61),Z3037,Z3037⟩⟩,⟨⟨(R Z643 u9 9),Z4202,(R Z7590 u83 83),(R Z643 u9 9)⟩,⟨Z1572,Z5140,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z6134,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3255,(R Z6983 u89 89),Z3255,Z3255⟩⟩,⟨⟨Z894,Z4478,(R Z7753 u61 61),Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5273,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z6436 u55 55) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,(R Z7104 u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3737,Z7367,(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z4774,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5544,Z2010,Z2010⟩,⟨(R u118 Z2869 118),Z6773,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z382,Z4010,(R Z7492 u83 83),Z382⟩,⟨(R u32 Z1430 32),(R Z5006 u76 76),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2172 74),Z5833,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3086,Z6887,Z3086,Z3086⟩⟩,⟨⟨Z679,Z4266,(R (R Z7617 u61 61) u83 83),Z679⟩,⟨(R u96 Z1604 96),Z5167,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R Z6280 u55 55),Z2327,Z2327⟩,⟨Z3318,Z7007,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4542,Z7785,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5351,Z1828,Z1828⟩,⟨(R u48 Z2466 48),Z6561,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,Z7135,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z262,Z3828,(R Z7397 u61 61),Z262⟩,⟨Z1250,Z4862,Z1250,Z1250⟩,⟨(R u48 Z2038 48),Z5638,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z6799,Z2958,Z2958⟩⟩,⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R Z4074 u76 76),Z7525,(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76)⟩,⟨(R u21 Z1480 21),(R Z5055 u76 76),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2214,(R Z5979 u83 83),Z2214,Z2214⟩,⟨Z3138,(R Z6928 u55 55),Z3138,Z3138⟩⟩,⟨⟨Z738,Z4334,(R Z7695 u89 89),Z738⟩,⟨(R u32 Z1642 32),Z5213,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6326,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7055 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z1028,Z4618,(R Z7842 u61 61),Z1028⟩,⟨Z1858,Z5385,Z1858,Z1858⟩,⟨(R u112 Z2484 112),(R Z6598 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,(R Z7162 u61 61),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3858,(R (R Z7419 u55 55) u83 83),(R Z295 u66 66)⟩,⟨(R u74 Z1350 74),(R Z4923 u76 76),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2074 112),Z5690,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u114 114),(R Z6830 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z586 u10 10),Z4138,(R Z7556 u61 61),(R Z586 u10 10)⟩,⟨(R u32 Z1530 32),Z5080,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2234,(R Z6050 u83 83),Z2234,Z2234⟩,⟨Z3191,Z6949,Z3191,Z3191⟩⟩,⟨⟨Z769,Z4402,(R (R Z7722 u61 61) u89 89),Z769⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨(R u112 Z2389 112),(R Z6388 u55 55),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3428,(R Z7081 u61 61),Z3428,Z3428⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z4690,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z5434,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨Z2673,Z6713,Z2673,Z2673⟩,⟨Z3645,Z7313,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3656,(R Z7319 u61 61),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u21 Z1096 21),Z4714,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1942,Z5447,Z1942,Z1942⟩,⟨(R (R Z2678 u114 114) u115 115),Z6721,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z308,Z3863,(R (R Z7440 u55 55) u89 89),Z308⟩,⟨Z1362,(R Z4932 u76 76),Z1362,Z1362⟩,⟨(R (R Z2105 u9 9) u33 33),Z5696,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,(R Z6837 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z618,Z4158,(R Z7565 u61 61),Z618⟩,⟨(R u32 Z1535 32),Z5091,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2239,Z6076,Z2239,Z2239⟩,⟨Z3211,(R Z6958 u61 61),Z3211,Z3211⟩⟩,⟨⟨Z775,Z4422,(R (R Z7731 u61 61) u89 89),Z775⟩,⟨(R (R Z1733 u33 33) u50 50),Z5261,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6409 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,Z7088,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R Z7351 u89 89),Z161⟩,⟨Z1194,(R Z4749 u76 76),Z1194,Z1194⟩,⟨(R u118 Z1969 118),Z5489,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6742,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z3885,(R Z7470 u55 55),(R Z347 u67 67)⟩,⟨(R Z1409 u89 89),(R Z4981 u76 76),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2144,Z5745,Z2144,Z2144⟩,⟨(R Z3049 u115 115),Z6871,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z652,Z4222,(R (R Z7596 u61 61) u83 83),Z652⟩,⟨(R u32 Z1577 32),Z5146,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z6162,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3261,(R Z6990 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4498,(R Z7764 u55 55),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5303,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),(R Z6494 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,(R Z7121 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,Z7381,(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),Z4787,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u101 Z2017 101),Z5592,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u118 Z2879 118),Z6779,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z391,Z4030,(R Z7499 u83 83),Z391⟩,⟨(R u96 Z1446 96),(R Z5015 u76 76),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,Z5943,Z2183,Z2183⟩,⟨Z3094,Z6894,Z3094,Z3094⟩⟩,⟨⟨(R Z697 u10 10),Z4286,(R (R Z7627 u55 55) u83 83),(R Z697 u10 10)⟩,⟨Z1624,Z5178,Z1624,Z1624⟩,⟨(R u101 Z2335 101),Z6294,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3324,Z7020,Z3324,Z3324⟩⟩,⟨⟨Z992,Z4562,(R Z7795 u61 61),Z992⟩,⟨Z1845,Z5368,Z1845,Z1845⟩,⟨(R u112 Z2473 112),Z6573,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,Z7142,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z270,Z3842,Z7404,Z270⟩,⟨Z1307,Z4899,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z5656,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6805 u61 61),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z522,(R Z4094 u76 76),(R Z7535 u55 55),Z522⟩,⟨(R (R Z1513 u85 85) u89 89),Z5063,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R Z3153 u117 117),(R Z6935 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z747,Z4358,(R Z7702 u89 89),Z747⟩,⟨(R u96 Z1647 96),Z5228,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6357 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7066,Z3384,Z3384⟩⟩,⟨⟨Z1035,Z4646,Z1035,Z1035⟩,⟨Z1865,Z5398,Z1865,Z1865⟩,⟨Z2628,(R Z6657 u55 55),Z2628,Z2628⟩,⟨Z3618,(R Z7171 u61 61),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3675,(R Z7325 u83 83),(R u1 Z41 1)⟩,⟨(R u118 Z1134 118),Z4730,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1950 u54 54),Z5455,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2776 118),(R Z6727 u55 55),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z321 u3 3),Z3873,Z7446,(R Z321 u3 3)⟩,⟨Z1372,(R Z4940 u76 76),Z1372,Z1372⟩,⟨Z2110,Z5712,Z2110,Z2110⟩,⟨(R (R Z3025 u51 51) u57 57),Z6842,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z627,Z4174,(R (R Z7581 u83 83) u89 89),Z627⟩,⟨(R u96 Z1549 96),Z5116,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2243 48),Z6094,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3248,(R Z6964 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4438,(R Z7737 u55 55),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5265,Z1749,Z1749⟩,⟨(R u48 Z2407 48),(R Z6421 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,(R Z7094 u61 61),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z3716,Z7356,(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨(R Z1198 u85 85),Z4757,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1999 u37 37),Z5502,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2840,(R Z6747 u61 61),Z2840,Z2840⟩⟩,⟨⟨(R Z352 u67 67),Z3982,(R Z7478 u61 61),(R Z352 u67 67)⟩,⟨(R u32 Z1414 32),(R Z4990 u76 76),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u10 10),Z5768,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3054,(R Z6879 u55 55),Z3054,Z3054⟩⟩,⟨⟨Z660,Z4238,(R Z7602 u83 83),Z660⟩,⟨(R u32 Z1581 32),Z5151,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2292 u76 76),(R Z6242 u83 83),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6997 u55 55),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z931 u114 114),Z4514,Z7776,(R Z931 u114 114)⟩,⟨Z1819,Z5321,Z1819,Z1819⟩,⟨(R u48 Z2457 48),(R (R Z6520 u55 55) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,(R Z7126 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3793,Z7386,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1236 96),Z4797,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5603,Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z6786,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z403,Z4046,(R Z7515 u89 89),Z403⟩,⟨(R Z1463 u76 76),(R Z5029 u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2200,Z5958,Z2200,Z2200⟩,⟨Z3101,Z6899,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z714 74),Z4302,(R (R Z7631 u61 61) u83 83),(R u74 Z714 74)⟩,⟨(R u32 Z1631 32),Z5185,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u101 Z2339 101),(R Z6305 u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3328,(R Z7026 u61 61),Z3328,Z3328⟩⟩,⟨⟨Z1001,Z4578,(R Z7828 u55 55),Z1001⟩,⟨Z1850,Z5377,Z1850,Z1850⟩,⟨(R u112 Z2477 112),(R Z6586 u55 55),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3559,(R Z7154 u55 55),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z281,Z3849,Z7409,Z281⟩,⟨Z1316,(R Z4909 u76 76),Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z5662,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z6811 u83 83),Z2984,Z2984⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4110 u76 76),Z7546,(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5068,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2227,Z6023,Z2227,Z2227⟩,⟨Z3158,Z6940,Z3158,Z3158⟩⟩,⟨⟨Z762,Z4374,(R (R Z7714 u55 55) u89 89),Z762⟩,⟨(R u96 Z1651 96),Z5242,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6365,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,(R Z7071 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R Z1039 u83 83),Z4662,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1869,Z5404,Z1869,Z1869⟩,⟨Z2648,Z6666,Z2648,Z2648⟩,⟨Z3633,Z7298,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3684,(R Z7330 u83 83),Z152⟩,⟨(R u118 Z1141 118),(R Z4737 u76 76),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1955 101),Z5467,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6732,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z328,Z3877,Z7451,Z328⟩,⟨Z1376,(R Z4951 u76 76),Z1376,Z1376⟩,⟨(R (R Z2133 u73 73) u97 97),Z5724,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3031,Z6850,Z3031,Z3031⟩⟩,⟨⟨Z634,Z4190,(R (R Z7586 u83 83) u89 89),Z634⟩,⟨(R u96 Z1559 96),Z5133,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2253 48),Z6114,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3252,(R Z6969 u83 83),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4466,Z7748,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5270,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R Z6426 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,(R Z7100 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z3722,Z7363,(R (R Z192 u67 67) u76 76)⟩,⟨(R u32 Z1206 32),Z4769,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z2006 101),Z5537,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2865 u55 55),Z6769,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z378,Z3998,(R Z7488 u61 61),Z378⟩,⟨(R u32 Z1424 32),(R Z4998 u76 76),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2169 74),Z5784,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3080,(R Z6883 u61 61),Z3080,Z3080⟩⟩,⟨⟨(R Z669 u73 73),Z4254,(R (R Z7614 u55 55) u83 83),(R Z669 u73 73)⟩,⟨(R u96 Z1601 96),Z5158,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2318 u61 61),Z6258,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7003,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z941,Z4530,(R Z7781 u61 61),Z941⟩,⟨Z1824,Z5342,Z1824,Z1824⟩,⟨(R u48 Z2461 48),Z6542,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z258,Z3823,(R (R Z7394 u55 55) u61 61),Z258⟩,⟨(R u96 Z1244 96),Z4854,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,Z5619,Z2030,Z2030⟩,⟨(R u113 Z2936 113),(R Z6795 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R Z4062 u76 76),(R Z7520 u89 89),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76)⟩,⟨(R u21 Z1474 21),(R Z5040 u76 76),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2206,Z5974,Z2206,Z2206⟩,⟨Z3134,Z6922,Z3134,Z3134⟩⟩,⟨⟨Z735,Z4322,(R Z7691 u89 89),Z735⟩,⟨(R u32 Z1638 32),Z5202,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,Z6314,Z2348,Z2348⟩,⟨Z3337,(R Z7035 u61 61),Z3337,Z3337⟩⟩,⟨⟨Z1014,Z4606,(R Z7838 u55 55),Z1014⟩,⟨Z1854,Z5382,Z1854,Z1854⟩,⟨(R u112 Z2481 112),Z6594,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,(R Z7159 u55 55),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z289,Z3855,(R Z7414 u83 83),Z289⟩,⟨(R Z1333 u10 10),(R Z4916 u76 76),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z5667,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),(R Z6816 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z4126,(R Z7553 u55 55),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u32 Z1521 32),Z5072,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2231,Z6042,Z2231,Z2231⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z6945 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z766,Z4390,(R (R Z7719 u55 55) u89 89),Z766⟩,⟨(R u96 Z1655 96),Z5252,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6377,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7078 u55 55),Z3399,Z3399⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z4678,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u101 Z1906 101),Z5413,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6696 u55 55),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3641,(R Z7307 u83 83),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3699,(R Z7346 u89 89),Z156⟩,⟨(R u21 Z1159 21),(R Z4741 u76 76),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 Z1959 101),Z5475,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2822,(R Z6737 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z336,Z3881,Z7458,Z336⟩,⟨Z1396,(R Z4972 u76 76),Z1396,Z1396⟩,⟨Z2138,Z5738,Z2138,Z2138⟩,⟨Z3041,Z6863,Z3041,Z3041⟩⟩,⟨⟨(R Z644 u9 9),Z4206,(R Z7591 u83 83),(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z5141,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z6142,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3256,(R Z6985 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z895,Z4482,(R Z7755 u55 55),Z895⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5280,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),(R Z6442 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,(R Z7105 u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3756,Z7368,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1215 32),Z4775,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2013,Z5547,Z2013,Z2013⟩,⟨(R u118 Z2870 118),(R Z6775 u55 55),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z383,Z4014,(R Z7494 u83 83),Z383⟩,⟨(R u32 Z1431 32),(R Z5007 u76 76),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z5839,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3087,(R Z6888 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z680,Z4270,(R (R Z7619 u55 55) u83 83),Z680⟩,⟨(R u96 Z1605 96),Z5168,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u101 Z2329 101),Z6286,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3319,(R Z7008 u61 61),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4546,(R Z7791 u55 55),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1831,Z5352,Z1831,Z1831⟩,⟨(R u48 Z2468 48),Z6563,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3512,(R Z7136 u61 61),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z263,Z3829,(R Z7398 u83 83),Z263⟩,⟨Z1255,Z4863,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z5642,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z6800,Z2959,Z2959⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z4078 u76 76),Z7529,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1483 21),Z5057,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2215,(R Z5986 u89 89),Z2215,Z2215⟩,⟨Z3141,Z6930,Z3141,Z3141⟩⟩,⟨⟨Z739,Z4338,(R (R Z7696 u61 61) u89 89),Z739⟩,⟨(R u96 Z1643 96),Z5217,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6334 u55 55),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R Z7057 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1029,Z4626,(R Z7849 u55 55),Z1029⟩,⟨Z1859,Z5389,Z1859,Z1859⟩,⟨(R u112 Z2485 112),(R Z6638 u55 55),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R Z7167 u55 55),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3859,(R Z7420 u83 83),(R Z296 u66 66)⟩,⟨(R u74 Z1352 74),(R Z4924 u76 76),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2076 112),Z5692,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),(R Z6832 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z587 u10 10),Z4142,(R Z7561 u55 55),(R Z587 u10 10)⟩,⟨(R u32 Z1531 32),Z5081,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,(R Z6058 u89 89),Z2235,Z2235⟩,⟨(R u118 Z3192 118),Z6950,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z771,Z4406,(R (R Z7727 u55 55) u89 89),Z771⟩,⟨Z1723,Z5257,Z1723,Z1723⟩,⟨(R u112 Z2390 112),Z6390,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3430,(R Z7082 u83 83),Z3430,Z3430⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z4694,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z5437,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨Z2674,Z6716,Z2674,Z2674⟩,⟨Z3647,Z7314,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42085 ok42085)
