import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 3288719401) (lf 7600743184681767469072) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158341) (lf 8707745985290935238668) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 13288128550) (lf 16577650871) (lf 16577650871))) (node (node (lf 9961593105863934074890) (lf 954852741401444376) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639145) (lf 6862999530218191224862) (lf 12416639145) (lf 12416639145)) (node (lf 2040025) (lf 1062927584633176078) (lf 2040025) (lf 2040025)) (node (lf 137455464202462) (lf 127556637229126) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 84628054252200188107210760) (lf 918826688061136936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516153) (lf 13153894433) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 1071939182068645910) (lf 1056849) (lf 1056849)) (lf 3473695)) (node (node (lf 30239724216359) (lf 1116992774085738550) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 8707754990291166740488) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 16778215450) (lf 16040943823) (lf 16040943823)) (lf 3162451))) (node (node (node (lf 1122313) (lf 98966985793588) (lf 1122313) (lf 1122313)) (node (lf 11879653521) (lf 7600842268271616311320) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206597) (lf 137448349712396) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238745) (lf 1108013059601661990) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82208726765350394861289480) (lf 819744752848519196) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3959840795) (lf 8043744273325080887326) (lf 3959840795) (lf 3959840795)) (node (lf 137453853442267) (lf 130851414065166) (lf 137453853442267) (lf 137453853442267)) (node (lf 3293443) (lf 129757942218856) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 837764099630121004) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548449) (lf 5534662808028219293704) (lf 1548449) (lf 1548449)) (node (lf 1925283) (lf 135249997512726) (lf 1925283) (lf 1925283)) (lf 3522857)) (node (node (lf 128104984289417) (lf 927853686511222860) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472097415308) (lf 9076842994153359736840) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192074417) (lf 115454224154660) (lf 132507192074417) (lf 132507192074417)) (lf 3539291))) (node (node (node (lf 221195) (lf 819744752043212816) (lf 221195) (lf 221195)) (node (lf 134153036562613) (lf 8043537106642709839900) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748119) (lf 82472901722126) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067163867) (lf 15972810802) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7674638256168252833928) (lf 1134996726765027356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 10066542614) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 9076861049233799479378) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870935) (lf 918829992434565166) (lf 34636696870935) (lf 34636696870935)) (node (lf 14295867589) (lf 8559964864919107715080) (lf 14295867589) (lf 14295867589)) (node (lf 16846266603) (lf 134148203511834) (lf 16846266603) (lf 16846266603)) (lf 3391797)) (node (node (lf 1417261) (lf 1080977173353726030) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200782) (lf 82472767504396) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846315731) (lf 13288128548) (lf 16846315731) (lf 16846315731)) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 1116971880478695440) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682408119) (lf 9297996768450533867548) (lf 135252682408119) (lf 135252682408119)) (node (lf 9076770979996205891734) (lf 9529753614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067245757) (lf 9002902928456405270596) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47832447000599) (lf 981871586225709086) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1044923634303172630) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 1107967979624366102) (lf 14967070935) (lf 14967070935)) (lf 3408153)) (node (node (lf 270367) (lf 963869287243235380) (lf 270367) (lf 270367)) (node (lf 15637995657) (lf 945830694041731080) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091565) (lf 134148203626522) (lf 139104396091565) (lf 139104396091565)) (lf 3293509)) (node (node (lf 3288719399) (lf 1135024764781297750) (lf 3288719399) (lf 3288719399)) (node (lf 1974481) (lf 945832893064970252) (lf 1974481) (lf 1974481)) (node (lf 139104664330421) (lf 1126015363751493668) (lf 139104664330421) (lf 139104664330421)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3244411) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 6198817656675055681552) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262711230532) (lf 9224254819355742208012) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393817) (lf 1126008766681628710) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 113810124972175) (lf 981891931351760920) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622745) (lf 8043600158137004769310) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 107761669537806) (lf 51133398278171) (lf 51133398278171)) (node (lf 135255903944894) (lf 135253218738246) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14563877015) (lf 963862690173468712) (lf 14563877015) (lf 14563877015)) (node (lf 499761) (lf 14093533217) (lf 499761) (lf 499761)) (node (lf 1827025) (lf 107762206408726) (lf 1827025) (lf 1827025)) (lf 3195173)) (node (node (lf 161631833538599) (lf 954865386523361338) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249124504285802504204) (lf 127552476479496) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1974385) (lf 1126027458379579418) (lf 1974385) (lf 1974385)) (lf 3293523))) (node (node (node (lf 1188972293469052932) (lf 117658683621443) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 168228903354419) (lf 6346391615862070296604) (lf 168228903354419) (lf 168228903354419)) (node (lf 9003002018649834406084) (lf 9003056020057410568204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 891820483057057842) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 82209907429036952849055752) (lf 918823944650850332) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665754) (lf 8043618178033072422952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 8781596013080202592270) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 137454523727976) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 954857689941966892) (lf 1286173) (lf 1286173)) (node (lf 855787295642878112) (lf 639585917232857096) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 133056612024482) (lf 8781596017478249103382) (lf 133056612024482) (lf 133056612024482)) (lf 3260715)) (node (node (lf 127555161366664) (lf 981896882039767116) (lf 127555161366664) (lf 127555161366664)) (node (lf 12322848423588720590862) (lf 9224479997138087886856) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057660081) (lf 409636) (lf 132507057660081) (lf 132507057660081)) (lf 3440993))) (node (node (node (lf 24740152582155) (lf 927831143100301328) (lf 24740152582155) (lf 24740152582155)) (node (lf 34638307680295) (lf 6862972507520915324956) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068499) (lf 9076473702282449567758) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 1044950569250865202) (lf 2072701) (lf 2072701))) (node (node (lf 12147990681) (lf 783715955963707422) (lf 12147990681) (lf 12147990681)) (node (lf 8389107741) (lf 137449759055994) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 1071939182068449302) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 9224444021117626990696) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431771) (lf 963877534318641198) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167271490) (lf 9127018504) (lf 179226167271490) (lf 179226167271490)) (node (lf 68727060930637) (lf 311322) (lf 68727060930637) (lf 68727060930637)) (lf 3391803)) (node (node (lf 7315234853) (lf 1135020364117164099) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 882782497342177292) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 1107994367903711268) (lf 68727597867061) (lf 68727597867061)) (lf 3342697))) (node (node (node (lf 774704907479523466) (lf 878287699444989976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1107963581577854990) (lf 5973401685) (lf 5973401685)) (node (lf 1139548161054572732) (lf 127556503011396) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 100615985504407) (lf 1116982328389730334) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 1125988427595989014) (lf 4228309023) (lf 4228309023)) (node (lf 14967038159) (lf 891795194289373206) (lf 14967038159) (lf 14967038159)) (lf 3522841)) (node (node (lf 1319071) (lf 1116991674574110772) (lf 1319071) (lf 1319071)) (node (lf 14564237449) (lf 1107960283042988040) (lf 14564237449) (lf 14564237449)) (node (lf 1135039063399415980) (lf 13153894426) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227975)) (node (node (lf 7449468967) (lf 1117012567442522202) (lf 7449468967) (lf 7449468967)) (node (lf 50033618231379) (lf 1125976880844144652) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513849524) (lf 409638) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 7583703057) (lf 8043618164838932889616) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206611) (lf 9002902897670079692812) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 15972810790) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927828394321764490) (lf 1135014318682636312) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622809) (lf 7896044219945569435678) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 9224254820455253835790) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 9224416980828165046342) (lf 3162371) (lf 3162371))) (node (node (lf 17044376608779) (lf 981891932425502760) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056817) (lf 1108013059601661985) (lf 1056817) (lf 1056817)) (node (lf 1810593) (lf 108861718052886) (lf 1810593) (lf 1810593)) (lf 3326245)) (node (node (lf 22542605918217) (lf 981891933633462330) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 135249057988616) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991999184944) (lf 1099009158747635738) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3539285))) (node (node (node (lf 11342651529) (lf 734170311808974864) (lf 11342651529) (lf 11342651529)) (node (lf 64325255864371) (lf 7526983236581629083676) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 9224434963340837355532) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 1107993268392067122) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559503) (lf 963859940924637212) (lf 114910844559503) (lf 114910844559503)) (node (lf 16778756283) (lf 8043618184630142189620) (lf 16778756283) (lf 16778756283)) (node (lf 6241820749) (lf 9076842997451894620174) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 137454792163436) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 1080958479508570156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 8559928836122088685576) (lf 680003) (lf 680003)) (node (lf 197919610052648) (lf 9076870023447705403414) (lf 197919610052648) (lf 197919610052648)) (lf 3457327)) (node (node (lf 3154485259) (lf 1135019267223158860) (lf 3154485259) (lf 3154485259)) (node (lf 131405666967695) (lf 639588116256112652) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919390896) (lf 130849266090020) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539297))) (node (node (node (lf 42333143965709) (lf 963849490866397200) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258007) (lf 8043600157037493141532) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 9529671694) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 1108013059601662002) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 98966516727954) (lf 837756396606275614) (lf 98966516727954) (lf 98966516727954)) (node (lf 16980091067) (lf 88520081571852) (lf 16980091067) (lf 16980091067)) (node (lf 9298154428528259072156) (lf 82465922514966) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3457297)) (node (node (lf 105014031999119) (lf 1116988373153112110) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027382981) (lf 9127100424) (lf 14027382981) (lf 14027382981)) (node (lf 1639371844329504812) (lf 134148203528218) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3440961)) (node (node (lf 130304812884109) (lf 981901280086278228) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965201) (lf 1062926485121351692) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 15838576676) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244399))) (node (node (node (lf 918828892453732493) (lf 783715955561054232) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639543) (lf 6420223629252828135454) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 945833992576614414) (lf 5973385241) (lf 5973385241)) (node (lf 16846348511) (lf 135253084520516) (lf 16846348511) (lf 16846348511))) (node (node (lf 819742003801809042) (lf 774711505823563816) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564859) (lf 1056794) (lf 1564859) (lf 1564859)) (node (lf 14966972575) (lf 1062931982679588886) (lf 14966972575) (lf 14966972575)) (lf 3375389)) (node (node (lf 29140078370853) (lf 837769590745808950) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766020804) (lf 945830694041829384) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1957999) (lf 13288128538) (lf 1957999) (lf 1957999)) (lf 3391821)) (node (node (lf 91277957943850287122137102) (lf 1117024657037197379) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 882782497342373900) (lf 120410953392339) (lf 120410953392339)) (node (lf 205616728432726) (lf 130849266090022) (lf 205616728432726) (lf 205616728432726)) (lf 3277175)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 6420178589958019465240) (lf 16174686383) (lf 16174686383)) (node (lf 16443416787) (lf 129751768203276) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554777) (lf 1071972167417741350) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1187857) (lf 774708756574732316) (lf 1187857) (lf 1187857)) (node (lf 4228341811) (lf 9297996769550045495326) (lf 4228341811) (lf 4228341811)) (node (lf 138003542139091) (lf 9224263827654508593166) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 130855977467986) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442059) (lf 1134999476013858856) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 76974940848136) (lf 1564849) (lf 1564849)) (node (lf 999920078052524192) (lf 127553416003606) (lf 999920078052524192) (lf 999920078052524192)) (lf 3260711)) (node (node (lf 57727112241161) (lf 1116994970222878778) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815684) (lf 9002956938666584981512) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192107241) (lf 1126035154961088538) (lf 132507192107241) (lf 132507192107241)) (lf 3539287))) (node (node (node (lf 1812045835) (lf 756683906732064784) (lf 1812045835) (lf 1812045835)) (node (lf 11363716799950966136882) (lf 8855148809891132719132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215151126) (lf 675618011981463566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 1126008766681628722) (lf 16980599027) (lf 16980599027))) (node (node (lf 6493974569610265067656) (lf 1080953531236483100) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094124077) (lf 8043735281518988918842) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 9003083042754686468110) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 137455329034356) (lf 3293449) (lf 3293449))) (node (node (lf 14832607389) (lf 1135001672419401772) (lf 14832607389) (lf 14832607389)) (node (lf 1613893) (lf 675614713312362504) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 3355738138) (lf 16175145129) (lf 16175145129)) (lf 3227955)) (node (node (lf 163831125229612) (lf 963883583041880142) (lf 163831125229612) (lf 163831125229612)) (node (lf 131406606491791) (lf 8781289767206029213708) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846332147) (lf 13153894436) (lf 16846332147) (lf 16846332147)) (lf 3260771))) (node (node (node (lf 81000833945388945089052676) (lf 981891930814890000) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 7896044218846057807900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1125977980355690510) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 1126034055449444402) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116560313417880) (lf 954849988058832926) (lf 116560313417880) (lf 116560313417880)) (node (lf 12684992669) (lf 1062938032275816462) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 1044917583901655062) (lf 6376087583) (lf 6376087583)) (lf 3277079)) (node (node (lf 999903581619609750) (lf 837768497676632116) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15638077639) (lf 1125974681820889096) (lf 15638077639) (lf 15638077639)) (node (lf 139104127639757) (lf 108856349179930) (lf 139104127639757) (lf 139104127639757)) (lf 3547567)) (node (node (lf 1062952877965025420) (lf 1135023662652096579) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448465) (lf 76969169682444) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 16778215460) (lf 139104664576181) (lf 139104664576181)) (lf 3408241))) (node (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 8043555122140730982430) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 1098956382188912654) (lf 16711885015) (lf 16711885015)) (node (lf 16846151871) (lf 9224434994127162933316) (lf 16846151871) (lf 16846151871))) (node (node (lf 963870386419851410) (lf 810740302842593320) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 127550328455201) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 882787994900512790) (lf 778321) (lf 778321)) (lf 3490077)) (node (node (lf 1315079681447624741) (lf 963870386754863158) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1044953874766020744) (lf 107761266884616) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16175194347) (lf 15838576666) (lf 16175194347) (lf 16175194347)) (lf 3408207)) (node (node (lf 130853696299150) (lf 1135043453861691459) (lf 130853696299150) (lf 130853696299150)) (node (lf 8929206032956583854226) (lf 1098955282677383180) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775538359) (lf 13153894438) (lf 136905775538359) (lf 136905775538359)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 3288719377) (lf 5829873768000938803216) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632900) (lf 8781532961585907662860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117028513516011702) (lf 945864778902454310) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 9961593105864873598986) (lf 963859940656201752) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 8043591150937750011934) (lf 12416639129) (lf 12416639129)) (node (lf 1777817) (lf 1071934784022134798) (lf 1777817) (lf 1777817)) (node (lf 137455464202430) (lf 129755660517446) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10330573028833030774792) (lf 927833893154439208) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 13154656324) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 1098960780235522070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490079)) (node (node (lf 1324087980348211239) (lf 1135007172595253302) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551661581) (lf 9076689871766028861448) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 1062964968028782618) (lf 16040943791) (lf 16040943791)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 100066497421366) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686377) (lf 7896026202248525037592) (lf 16174686377) (lf 16174686377)) (node (lf 14832804037) (lf 8560235083095773691916) (lf 14832804037) (lf 14832804037)) (node (lf 136905641238713) (lf 1099009158747635750) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82209907356971112272592904) (lf 837759151358033948) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8254873651) (lf 8855419026968287068190) (lf 8254873651) (lf 8254873651)) (node (lf 137453719216338) (lf 134149948997646) (lf 137453719216338) (lf 137453719216338)) (node (lf 3318163) (lf 130857453863016) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707979) (lf 918828892922937388) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515697) (lf 639585915622244360) (lf 1515697) (lf 1515697)) (node (lf 1990851) (lf 137449020801046) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 128105521160329) (lf 954875282128011340) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 9224434961141814099976) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 127550328455204) (lf 132507191877809) (lf 132507191877809)) (lf 3318163))) (node (node (node (lf 9597722763) (lf 819734301515366416) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 6862963500321660567580) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7748308128972945932302) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 16375513138) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237139) (lf 1135014318951071772) (lf 1237139) (lf 1237139)) (node (lf 8389107765) (lf 88520082333708) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 945838390623027222) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 9224435001823744327762) (lf 3162383) (lf 3162383))) (node (node (lf 52228882915351) (lf 927837191689322542) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561924366530) (lf 8781325793804024987656) (lf 116561924366530) (lf 116561924366530)) (node (lf 16846282987) (lf 137447141048346) (lf 16846282987) (lf 16846282987)) (lf 3424565)) (node (node (lf 3288703013) (lf 1117005968225271886) (lf 3288703013) (lf 3288703013)) (node (lf 1071978770998018190) (lf 8707538819708075819020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1126035163149394130) (lf 945864778902454308) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3228009))) (node (node (node (lf 112710479126669) (lf 1134996725959720976) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287310998) (lf 8043699236229295472668) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061472918) (lf 1044913185855143950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527069) (lf 9076689904751377694788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47832447049751) (lf 981891931754414110) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 1062938032812687382) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 1125982378402283542) (lf 14967070927) (lf 14967070927)) (lf 3424537)) (node (node (lf 270365) (lf 981883685752750132) (lf 270365) (lf 270365)) (node (lf 15638077637) (lf 1044909887320277000) (lf 15638077637) (lf 15638077637)) (node (lf 132507057627309) (lf 135247849472026) (lf 132507057627309) (lf 132507057627309)) (lf 3342661)) (node (node (lf 3288719375) (lf 1080983768276009050) (lf 3288719375) (lf 3288719375)) (node (lf 1712273) (lf 1062926485121433612) (lf 1712273) (lf 1712273)) (node (lf 1135043461982863572) (lf 1071984262045827108) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3277179) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 6862900443329807499280) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 108861046964236) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393785) (lf 14093533222) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 113810124955787) (lf 1080953530968047640) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 7527109338470707314718) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 8560172033800502018062) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 137452242026566) (lf 1056893) (lf 1056893))) (node (node (lf 101715094462601) (lf 963862685005930536) (lf 101715094462601) (lf 101715094462601)) (node (lf 499745) (lf 14094180434) (lf 499745) (lf 499745)) (node (lf 1826977) (lf 8781532967083465801750) (lf 1826977) (lf 1826977)) (lf 3227941)) (node (node (lf 1384489) (lf 963872585778118714) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 129751499767816) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 1071986461069115418) (lf 62129856946281) (lf 62129856946281)) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 131952334995523) (lf 92919001391241) (lf 92919001391241)) (node (lf 168229171789875) (lf 6420178592157042720796) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 8781713105571002810380) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 13153894450) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 79724190736521) (lf 79724190736521)) (node (lf 12752224443) (lf 7527109346167288709164) (lf 12752224443) (lf 12752224443)) (node (lf 6241869901) (lf 8707908115977032499214) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 130857722298476) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025421) (lf 963864889196724268) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 7231763262812585050120) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 9076743922658138800150) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 127555698237576) (lf 1080976071694614604) (lf 127555698237576) (lf 127555698237576)) (node (lf 12322920488879407095822) (lf 639588114645499916) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132506789224625) (lf 115454224252964) (lf 132506789224625) (lf 132506789224625)) (lf 3473761))) (node (node (node (lf 15944059559941) (lf 954852740864573456) (lf 15944059559941) (lf 15944059559941)) (node (lf 65425170161715) (lf 8043564128240474112028) (lf 65425170161715) (lf 65425170161715)) (node (lf 122609976631447) (lf 78067741704206) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084845) (lf 1062964968028782642) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295474329) (lf 810737553727979550) (lf 14295474329) (lf 14295474329)) (node (lf 12685107381) (lf 74769341095944) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1098960780235325462) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 9224471044914414518380) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798358) (lf 981880387217866798) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757849154) (lf 74769341120520) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68727060930605) (lf 115454224154650) (lf 68727060930605) (lf 68727060930605)) (lf 3350935)) (node (node (lf 7315234829) (lf 1135020368882270286) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 891789696731136012) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 1126008766681628708) (lf 66528305913909) (lf 66528305913909)) (lf 3178861))) (node (node (node (lf 918820095555379338) (lf 734173610880778264) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825655861) (lf 8855419025868775440412) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 78068681326606) (lf 8120901719) (lf 8120901719)) (node (lf 1139548160517701820) (lf 129755526299716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 118208171548823) (lf 1116979577060089886) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243487) (lf 8657453082) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 10066640918) (lf 1827031) (lf 1827031)) (lf 3244315)) (node (node (lf 1319069) (lf 1135006073083625524) (lf 1319069) (lf 1319069)) (node (lf 15637979273) (lf 882780298319118344) (lf 15637979273) (lf 15637979273)) (node (lf 1080994218401956012) (lf 945863679390810138) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3260743)) (node (node (lf 7449600047) (lf 1135026963804553306) (lf 7449600047) (lf 7449600047)) (node (lf 1522263958689046594) (lf 891789696731234316) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135043461982617780) (lf 115454224252966) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3162487)))) (node (node (node (node (lf 106663500726410) (lf 3441021) (lf 106663500726410) (lf 106663500726410)) (node (lf 11879702701) (lf 5829873772398985314328) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 9076689873965052117004) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445145505848) (lf 16375513126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927837190414786698) (lf 734173611149213724) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9150418326558640242840) (lf 8043618172535514284062) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694811) (lf 108861181181966) (lf 67626072694811) (lf 67626072694811)) (node (lf 3187075) (lf 9224434995226674561094) (lf 3187075) (lf 3187075))) (node (node (lf 32437673631771) (lf 1080956280485314600) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 5239505895649074839560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 8560181045397803286550) (lf 1777873) (lf 1777873)) (lf 3162407)) (node (node (lf 57727112241189) (lf 1080966176089964602) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 137448081276936) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991998988336) (lf 1108016358136594458) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359063))) (node (node (node (lf 92369178460297) (lf 734172510832263184) (lf 92369178460297) (lf 92369178460297)) (node (lf 33538661834789) (lf 7600770212876601507868) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 9224470992137856385036) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 1126007667169984562) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97316510998665) (lf 981874339434151964) (lf 97316510998665) (lf 97316510998665)) (node (lf 16778772667) (lf 8043618185729653817398) (lf 16778772667) (lf 16778772667)) (node (lf 8389369941) (lf 9224416950041839468558) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 134156391448686) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020239958028) (lf 1116987276527599660) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1614019) (lf 9002650693891923230728) (lf 1614019) (lf 1614019)) (node (lf 197920146923560) (lf 9224443976037650251798) (lf 197920146923560) (lf 197920146923560)) (lf 3506479)) (node (node (lf 3959791627) (lf 1135019264605519939) (lf 3959791627) (lf 3959791627)) (node (lf 131406606491847) (lf 78074720927756) (lf 131406606491847) (lf 131406606491847)) (node (lf 1085498367650955440) (lf 135247849472036) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3162467))) (node (node (node (lf 42334217707533) (lf 963877532305375248) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161703) (lf 7527109337371195686940) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 945833992576516110) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658419804) (lf 1126029657402867762) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116558702772370) (lf 878304192522305566) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685058221) (lf 10805673996) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 82466727821334) (lf 1826911) (lf 1826911)) (lf 3490065)) (node (node (lf 122606218043535) (lf 1135002774548742190) (lf 122606218043535) (lf 122606218043535)) (node (lf 14564253893) (lf 945830694041714696) (lf 14564253893) (lf 14564253893)) (node (lf 1639378441399271468) (lf 135247849373722) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473729)) (node (node (lf 103365905588364) (lf 1080980469741125716) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448525) (lf 1071933684510310412) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 15972810788) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3285391))) (node (node (node (lf 1171471) (lf 810737553325326360) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 6862945487022662680606) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 1044913185855160334) (lf 8120901657) (lf 8120901657)) (node (lf 16846348479) (lf 137452107808836) (lf 16846348479) (lf 16846348479))) (node (node (lf 963857191877664914) (lf 774711499381112872) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292335) (lf 1318948) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 1071939182068547606) (lf 1826975) (lf 1826975)) (lf 3391773)) (node (node (lf 24741763391493) (lf 918834390481076278) (lf 24741763391493) (lf 24741763391493)) (node (lf 972891882010476680) (lf 1044909887320375304) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129856700463) (lf 1126008766681628698) (lf 62129856700463) (lf 62129856700463)) (lf 3457357)) (node (node (lf 131403519221903) (lf 1135039058432458864) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929206034056162730178) (lf 891789696731332620) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1684412239320891446) (lf 134148203626534) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3309943)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 11879686313) (lf 6862900447727854010392) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 130851279847436) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775456473) (lf 1108000964973576230) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 8043699237328807100446) (lf 4228341787) (lf 4228341787)) (node (lf 138003676356819) (lf 115458251046926) (lf 138003676356819) (lf 138003676356819)) (node (lf 3252619) (lf 134154512400466) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 783720904101576748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 7748263089678137262088) (lf 1564833) (lf 1564833)) (node (lf 2900034) (lf 129752439291926) (lf 2900034) (lf 2900034)) (lf 3309863)) (node (node (lf 57727112224777) (lf 1135009371618508858) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280989720716) (lf 9224317867551502254088) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507192107217) (lf 3355754532) (lf 132507192107217) (lf 132507192107217)) (lf 3359067))) (node (node (node (lf 106507) (lf 774708755769425936) (lf 106507) (lf 106507)) (node (lf 11363716799950966136868) (lf 9150296715071022415900) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103367511432038939215052822) (lf 675618012786769934) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 14093533234) (lf 16980599019) (lf 16980599019))) (node (node (lf 7674566190327676371080) (lf 1080949679992627228) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124061) (lf 8043744288718243676218) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 82465788215318) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 137455463252086) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853224588) (lf 810743601377476654) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459208065340948484) (lf 675614713446580232) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16712016041) (lf 294938) (lf 16712016041) (lf 16712016041)) (lf 3277107)) (node (node (lf 163830319906826) (lf 981897979403911246) (lf 163830319906826) (lf 163830319906826)) (node (lf 1071978771065200838) (lf 9002650696090946486284) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16443662547) (lf 1062957271447273508) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 81000834017446539126980612) (lf 1080953530431176720) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 8043618171436002656284) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 78067876003854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792886373586534460) (lf 1126035154961088562) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 963859941058854942) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1098966829294845966) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 1062931982679572502) (lf 6376054863) (lf 6376054863)) (lf 3293463)) (node (node (lf 999903581619609742) (lf 918833290969448500) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14027382921) (lf 74770146443272) (lf 14027382921) (lf 14027382921)) (node (lf 139104127639725) (lf 409626) (lf 139104127639725) (lf 139104127639725)) (lf 3178821)) (node (node (lf 129754989961356) (lf 981902377450422358) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712333) (lf 882782497342259212) (lf 1712333) (lf 1712333)) (node (lf 139104933028053) (lf 1062964968028782628) (lf 139104933028053) (lf 139104933028053)) (lf 3441009))) (node (node (node (lf 43433863553039) (lf 918823944382414872) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 6715398556030482104350) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 891790796242960398) (lf 14564384921) (lf 14564384921)) (node (lf 16577847519) (lf 9076870048736472842308) (lf 16577847519) (lf 16577847519))) (node (node (lf 1253401) (lf 819747502097350696) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 137449758998566) (lf 1564847) (lf 1564847)) (node (lf 761945) (lf 891795194289471510) (lf 761945) (lf 761945)) (lf 3522845)) (node (node (lf 1315075283132653572) (lf 963877534855512118) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1044953874766004360) (lf 8781532959386884407304) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16175194319) (lf 15972810778) (lf 16175194319) (lf 16175194319)) (lf 3457359)) (node (node (lf 1071961176731410574) (lf 1135043458626453624) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929206034056095482002) (lf 1125976880844259340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1062957271447273510) (lf 16712130775) (lf 16712130775)) (lf 3424633))))) (node (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 7583703087) (lf 6862891436130552741904) (lf 7583703087) (lf 7583703087)) (node (lf 12544200349672429731908) (lf 9002893890470824935436) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 1071965570347876390) (lf 2039929) (lf 2039929))) (node (node (lf 87420906365067) (lf 963877532842246168) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622839) (lf 6863008537417445982238) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1125977980355887118) (lf 16711884953) (lf 16711884953)) (node (lf 137455464071358) (lf 130855172161606) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 10268893321) (lf 927833887450095656) (lf 10268893321) (lf 10268893321)) (node (lf 1056831) (lf 13154394180) (lf 1056831) (lf 1056831)) (node (lf 1827037) (lf 1107967979624480790) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 161631296618535) (lf 918836589504331834) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249124504285802504260) (lf 9224263824355973709832) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040714415) (lf 1071972167417741338) (lf 16040714415) (lf 16040714415)) (lf 3227987))) (node (node (node (lf 22541666230281) (lf 102265520676922) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 8043618169236979400728) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 8707809035685718540300) (lf 16443482325) (lf 16443482325)) (node (lf 136905641107641) (lf 1108016358136594470) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907429036952849072140) (lf 837755297094647836) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 9150566932148176764958) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853434066) (lf 135249460641806) (lf 137453853434066) (lf 137453853434066)) (node (lf 3326211) (lf 134155988795496) (lf 3326211) (lf 3326211))) (node (node (lf 10404369013426366930954) (lf 927836092177694764) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 639585916293333000) (lf 1515681) (lf 1515681)) (node (lf 1990819) (lf 8560235088593331830806) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 101166882300040) (lf 963882481382768716) (lf 101166882300040) (lf 101166882300040)) (node (lf 61028197523471) (lf 9003083039456151584776) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057856721) (lf 130849265991716) (lf 132507057856721) (lf 132507057856721)) (lf 3375457))) (node (node (node (lf 9530605707) (lf 837759150552727568) (lf 9530605707) (lf 9530605707)) (node (lf 31339772796967) (lf 8043555121041219354652) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 8559964868217642598414) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846119099) (lf 16509747250) (lf 16846119099) (lf 16846119099))) (node (node (lf 1728659) (lf 756694358199435294) (lf 1728659) (lf 1728659)) (node (lf 4094009373) (lf 88520216551438) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1044917583901573142) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 9224435013918372233320) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870927) (lf 927848737299611694) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 9002686722688942260232) (lf 1630279) (lf 1630279)) (node (lf 137454927315179) (lf 3355754522) (lf 137454927315179) (lf 137454927315179)) (lf 3359031)) (node (node (lf 4094009381) (lf 1117005965339246659) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 76968230076428) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1044943972181000228) (lf 2007157) (lf 2007157)) (lf 3260777))) (node (node (node (lf 112711552868493) (lf 1134986279256612880) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252279746710) (lf 8043708243428550230044) (lf 135252279746710) (lf 135252279746710)) (node (lf 9076798001593970114710) (lf 1062927584633061390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 9224263857341322543172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1252047979033067543) (lf 1080953531370700830) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341791) (lf 1071945232067444758) (lf 4228341791) (lf 4228341791)) (node (lf 1827035) (lf 82466727837718) (lf 1827035) (lf 1827035)) (lf 3473689)) (node (node (lf 270361) (lf 981891933230809140) (lf 270361) (lf 270361)) (node (lf 14027366537) (lf 1071931485487153160) (lf 14027366537) (lf 14027366537)) (node (lf 139104127393965) (lf 137447141163034) (lf 139104127393965) (lf 139104127393965)) (lf 3162439)) (node (node (lf 4228243495) (lf 1080983770423492698) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 1071933684510392332) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863540) (lf 1108013059601661988) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 3288670225) (lf 8043492064049366286352) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 8560181039900245147660) (lf 14564368595) (lf 14564368595)) (node (lf 66528306077785) (lf 15570108454) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 113811198828687) (lf 1116982327987077144) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 7600896314765679738910) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 8781532962685419290638) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056889) (lf 8560235114981610897478) (lf 1056889) (lf 1056889))) (node (node (lf 119309428007063) (lf 981877088682983464) (lf 119309428007063) (lf 119309428007063)) (node (lf 466993) (lf 14093918290) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 9076680872263355498518) (lf 1810649) (lf 1810649)) (lf 3260709)) (node (node (lf 26940786663461) (lf 981886984287633466) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 130851011411976) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 1099008059235991578) (lf 62129722695761) (lf 62129722695761)) (lf 3391829))) (node (node (node (lf 10268844169) (lf 136350381572163) (lf 10268844169) (lf 10268844169)) (node (lf 168229171806259) (lf 6641539521041959993372) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587207) (lf 9003074034455920082956) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531562716496056) (lf 945863679390810162) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 114908697059469) (lf 927848736091652124) (lf 114908697059469) (lf 114908697059469)) (node (lf 137451705696443) (lf 8043618180232095678508) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 8781695092272004923406) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 134156257230956) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 981879287706239020) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 7305550239107557474312) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 9076843001849941131286) (lf 66528037642281) (lf 66528037642281)) (lf 3326251)) (node (node (lf 1044936280432255112) (lf 1117004868713644108) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 100949364644900102929432590) (lf 639588115316588556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367919587536) (lf 127550328553508) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3490145))) (node (node (node (lf 24740152582149) (lf 954842291477438480) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239992635415) (lf 8043591149838238384156) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 78067875921934) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 1062977062656868402) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14295670937) (lf 819744752982736926) (lf 14295670937) (lf 14295670937)) (node (lf 12685107373) (lf 10805641224) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 1107967979624284182) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 9224480053213180903534) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550798350) (lf 1080959579020197934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14430101703) (lf 74770146426888) (lf 14430101703) (lf 14430101703)) (node (lf 62129722466349) (lf 129749620146202) (lf 62129722466349) (lf 62129722466349)) (lf 3375425)) (node (node (lf 59926403915789) (lf 963886879429279828) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 9395453964) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 14093533220) (lf 68727329169461) (lf 68727329169461)) (lf 3244397))) (node (node (node (lf 918828891648401546) (lf 756694357796782104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825655849) (lf 9150566931048665137180) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 882783596853903374) (lf 5973401625) (lf 5973401625)) (node (lf 1139544861982818492) (lf 130855037943876) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 118209782161559) (lf 1134996726899245086) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 270362) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 945838390623125526) (lf 14967038111) (lf 14967038111)) (lf 3277083)) (node (node (lf 1319065) (lf 1135006070465912884) (lf 1319065) (lf 1319065)) (node (lf 15638077577) (lf 891787497708077064) (lf 15638077577) (lf 15638077577)) (node (lf 1135037413930401964) (lf 1062957271447273498) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3293511)) (node (node (lf 7449468943) (lf 1135026961187029059) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157712302146) (lf 9395552268) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2023543) (lf 127550328553510) (lf 2023543) (lf 2023543)) (lf 3211639)))) (node (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 11879702697) (lf 6862891440528599253016) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319301) (lf 9224263826554996965388) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955257345633878072) (lf 16509747238) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927837191354318991) (lf 878288799225069596) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 8855274911780210950174) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 7748524301755060109326) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 127557442535506) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 1080956277062393896) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 630578717038575624) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 9076689879462610255894) (lf 1777825) (lf 1777825)) (lf 3211559)) (node (node (lf 26940786663433) (lf 1080966172667043898) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8560235080896750436360) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991730552880) (lf 1126030756914511898) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408215))) (node (node (node (lf 1138699) (lf 734173610343907344) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 7895918118056491204636) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 675618011176157198) (lf 65426781003799) (lf 65426781003799)) (node (lf 207816020156474) (lf 13288128562) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 114908697043081) (lf 981870486714081308) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 8043699252721969889338) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 8781713106670514438158) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 135255903092846) (lf 3227913) (lf 3227913))) (node (node (lf 12684861581) (lf 1116987273641484332) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 9076437670186895654920) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 9076897045045469675542) (lf 16712081641) (lf 16712081641)) (lf 3162419)) (node (node (lf 3959808011) (lf 954876383787122766) (lf 3959808011) (lf 3959808011)) (node (lf 122609439662223) (lf 8559928838321111941132) (lf 122609439662223) (lf 122609439662223)) (node (lf 1085497268139327664) (lf 137447141163044) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3195235))) (node (node (node (lf 42333143932933) (lf 981874338628845584) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633159703) (lf 7600896313666168111132) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1044913185855062030) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658419772) (lf 1108016358136594482) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116560313385106) (lf 918823944785068062) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685058205) (lf 1098966829160628236) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 10066624534) (lf 6376087639) (lf 6376087639)) (lf 3522833)) (node (node (lf 855771900802154638) (lf 1135002771931029550) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15637995717) (lf 1044909887320260616) (lf 15637995717) (lf 15637995717)) (node (lf 132507057873101) (lf 137447141064730) (lf 132507057873101) (lf 132507057873101)) (lf 3506497)) (node (node (lf 129754989985965) (lf 1117009266760155220) (lf 129754989985965) (lf 129754989985965)) (node (lf 1712335) (lf 1125976880844062732) (lf 1712335) (lf 1712335)) (node (lf 139104933028083) (lf 16375513124) (lf 139104933028083) (lf 139104933028083)) (lf 3342703))) (node (node (node (lf 17043571204107) (lf 819744752580083736) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825639449) (lf 8043537107742221467678) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 1062927584633077774) (lf 14564384981) (lf 14564384981)) (node (lf 16846282975) (lf 8560235113882099269700) (lf 16846282975) (lf 16846282975))) (node (node (lf 963870386017198226) (lf 783718705078321192) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292319) (lf 134151224066084) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 1098960780235423766) (lf 778333) (lf 778333)) (lf 3440925)) (node (node (lf 29139809902597) (lf 927841589735833654) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044949476048404616) (lf 1071931485487251464) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1648379043718479918) (lf 14093533210) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3490125)) (node (node (lf 104465417232526) (lf 1135039055815114819) (lf 104465417232526) (lf 104465417232526)) (node (lf 8043744303020015894674) (lf 9395650572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 205616661053494) (lf 135247849472038) (lf 205616661053494) (lf 205616661053494)) (lf 3342711)))) (node (node (node (node (lf 4630618117) (lf 94568939282476) (lf 4630618117) (lf 4630618117)) (node (lf 11879686289) (lf 7600770210677578252312) (lf 11879686289) (lf 11879686289)) (node (lf 14564368581) (lf 134149814779916) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456441) (lf 1126015363751493670) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 44531361898505) (lf 878297595318222876) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254906427) (lf 8043708244528061857822) (lf 8254906427) (lf 8254906427)) (node (lf 122060556427474) (lf 127552879132686) (lf 122060556427474) (lf 122060556427474)) (node (lf 3260675) (lf 135254024044626) (lf 3260675) (lf 3260675))) (node (node (lf 32437673615371) (lf 810742501865848876) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548473) (lf 8707493781512778776584) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 130851950936086) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 89464347826477860678582280) (lf 1135009369000796218) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1062963875027648652) (lf 8781695088973470040072) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192107185) (lf 108856349081636) (lf 132507192107185) (lf 132507192107185)) (lf 3391835))) (node (node (node (lf 1812062219) (lf 783715955024183312) (lf 1812062219) (lf 1812062219)) (node (lf 16443187381) (lf 9297870667660967264284) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 7231799294908138962958) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 15570108466) (lf 16980599003) (lf 16980599003))) (node (node (lf 7674638256168252850316) (lf 1116982328255512604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 82465922433046) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 9003056058540317540434) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 1459212463387459588) (lf 675614714251886600) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136355549880488) (lf 115454224138266) (lf 136355549880488) (lf 136355549880488)) (lf 3309875)) (node (node (lf 163831125213194) (lf 981897981551394894) (lf 163831125213194) (lf 163831125213194)) (node (lf 999913480378695822) (lf 9076437672385918910476) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 1071964470836232228) (lf 16846348531) (lf 16846348531)) (lf 3342691))) (node (node (node (lf 86321394720907) (lf 1080943082922860560) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802505322647) (lf 8855274910680699322396) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 78068681310222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245805) (lf 108864805060676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30238650343447) (lf 963877533244899358) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 1107974028549603342) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 1071939182068531222) (lf 6376054815) (lf 6376054815)) (lf 3326231)) (node (node (lf 8191210140627843072142) (lf 927840490224205876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15638143175) (lf 891787497707978760) (lf 15638143175) (lf 15638143175)) (node (lf 130307900154029) (lf 115454224252954) (lf 130307900154029) (lf 130307900154029)) (lf 3195205)) (node (node (lf 1062952877965025420) (lf 1080981569252753494) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16174948557) (lf 891789696731217932) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 1098993765584617508) (lf 139104933028021) (lf 139104933028021)) (lf 3457393))) (node (node (node (lf 43433863667727) (lf 927831143637172248) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 6862972508620426952734) (lf 8120639513) (lf 8120639513)) (node (lf 1777877) (lf 9529868302) (lf 1777877) (lf 1777877)) (node (lf 16577847487) (lf 9224444001326417690692) (lf 16577847487) (lf 16577847487))) (node (node (lf 10330428900450345598984) (lf 837761900606865448) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564831) (lf 1056818) (lf 1564831) (lf 1564831)) (node (lf 761937) (lf 10066739222) (lf 761937) (lf 761937)) (lf 3359007)) (node (node (lf 1315079681179164676) (lf 981884785264377910) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1679437) (lf 9076680864566774104072) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 16375513114) (lf 16175194287) (lf 16175194287)) (lf 3490127)) (node (node (lf 130854635823246) (lf 5829855753602429288464) (lf 130854635823246) (lf 130854635823246)) (node (lf 1744981) (lf 107761535320076) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1071964470836232230) (lf 16712130743) (lf 16712130743)) (lf 3449251))))) (node (node (node (node (node (lf 141841429250052) (lf 3219847) (lf 141841429250052) (lf 141841429250052)) (node (lf 3288703017) (lf 8043483056850111528976) (lf 3288703017) (lf 3288703017)) (node (lf 12544308438262711230546) (lf 9076680866765797359628) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440393833) (lf 1107994367903711270) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96217938927759) (lf 981874339165716504) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622761) (lf 7896026205547059920926) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 7305793436785970806798) (lf 1794139) (lf 1794139)) (node (lf 137454927200446) (lf 134153707094086) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 12416393367) (lf 954855490918711336) (lf 12416393367) (lf 12416393367)) (node (lf 499769) (lf 945863684692525124) (lf 499769) (lf 499769)) (node (lf 1827033) (lf 1125982378402398230) (lf 1827033) (lf 1827033)) (lf 3178789)) (node (node (lf 161631833489447) (lf 927843788759089210) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249124497688531337228) (lf 115457848393736) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080995317913600174) (lf 1126015363751493658) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3277139))) (node (node (node (lf 1188972292932182020) (lf 113260637044803) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 32439284441139) (lf 6198817663272125448220) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 8707908114877520871436) (lf 16443416773) (lf 16443416773)) (node (lf 136904835801273) (lf 1108019656671526950) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907429036952849072136) (lf 878304192388087836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 9298140884738121613342) (lf 8254873627) (lf 8254873627)) (node (lf 1810525) (lf 137448483930126) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 135255500439656) (lf 3350935) (lf 3350935))) (node (node (lf 10404369013426501148682) (lf 927848737165393964) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1450145) (lf 639585916427550728) (lf 1450145) (lf 1450145)) (node (lf 1597603) (lf 8707809041183276679190) (lf 1597603) (lf 1597603)) (lf 3244331)) (node (node (lf 127555698294953) (lf 981896879892283468) (lf 127555698294953) (lf 127555698294953)) (node (lf 61029271330831) (lf 9076897037348888281096) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057856689) (lf 135247849373732) (lf 132507057856689) (lf 132507057856689)) (lf 3408225))) (node (node (node (lf 1155085) (lf 918823943845543952) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 9297933718055750565916) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976631495) (lf 8781325797102559870990) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298289549712696230074) (lf 16778215474) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 774708756708950046) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 134151224172660) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1062931982679490582) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 9003083092232709718120) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915343) (lf 963865988708352046) (lf 52228882915343) (lf 52228882915343)) (node (lf 179225630400578) (lf 9076473698983914684424) (lf 179225630400578) (lf 179225630400578)) (node (lf 1941613) (lf 108856349081626) (lf 1941613) (lf 1941613)) (lf 3506487)) (node (node (lf 3020201997) (lf 1135020366734786638) (lf 3020201997) (lf 3020201997)) (node (lf 5436465229) (lf 76969169600524) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 1062958370958917668) (lf 68727597867093) (lf 68727597867093)) (lf 3309929))) (node (node (node (lf 112711552966797) (lf 734172511369134104) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682399894) (lf 8043735265026314502172) (lf 135252682399894) (lf 135252682399894)) (node (lf 1777753) (lf 1071934784022020110) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703804) (lf 115461874925636) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1252047979033116695) (lf 1080950779504255006) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 1098966829831716886) (lf 4228309039) (lf 4228309039)) (node (lf 14967070879) (lf 882787994900414486) (lf 14967070879) (lf 14967070879)) (lf 3490073)) (node (node (lf 270353) (lf 1080962877555081268) (lf 270353) (lf 270353)) (node (lf 15638143173) (lf 1098953083654029320) (lf 15638143173) (lf 15638143173)) (node (lf 1135039063399416012) (lf 891820483057057818) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3211591)) (node (node (lf 3154436111) (lf 1117012565295038554) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 1107962482066227212) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 108856349179942) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 6862963493724590800912) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785989) (lf 8707754992490189996044) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 15838576678) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 783713206245908618) (lf 1134996726496591896) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622825) (lf 7822257243650597011486) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 9076680867865308987406) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 9076843028238220197958) (lf 1056881) (lf 1056881))) (node (node (lf 7969822190145161576584) (lf 981877083783847976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 401441) (lf 1108000964973576225) (lf 401441) (lf 401441)) (node (lf 1810641) (lf 9224254824853300346902) (lf 1810641) (lf 1810641)) (lf 3309861)) (node (node (lf 31338833174565) (lf 981886979388497978) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 134149546344456) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991999184976) (lf 1126029657402867738) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3424597))) (node (node (node (lf 11342585993) (lf 138549404860483) (lf 11342585993) (lf 11342585993)) (node (lf 1482805) (lf 6862900449926877265948) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 9076861010750892507148) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121530463204868280) (lf 1044942872669356082) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 114908697059465) (lf 954852741669879836) (lf 114908697059465) (lf 114908697059465)) (node (lf 137451705696443) (lf 8043618181331607306286) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 9003056021156922195982) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958042) (lf 981891932693938220) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 581699) (lf 78074452492296) (lf 581699) (lf 581699)) (node (lf 197920146980969) (lf 9003083047152732979222) (lf 197920146980969) (lf 197920146980969)) (lf 3359023)) (node (node (lf 3959808045) (lf 1117004865827602499) (lf 3959808045) (lf 3959808045)) (node (lf 114912858267791) (lf 639588115450806284) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919587504) (lf 129749620244516) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 963859940119330832) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 6863008536317934354460) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 78068681228302) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 1071984262045827122) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14295670941) (lf 837759151492251678) (lf 14295670941) (lf 14295670941)) (node (lf 12685107357) (lf 1044909887320236040) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 1125982378402201622) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9224480056511715786868) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550765582) (lf 1116988376039227438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 882780298319003656) (lf 117661570228418) (lf 117661570228418)) (node (lf 68726792233005) (lf 130849265991706) (lf 68726792233005) (lf 68726792233005)) (lf 3408193)) (node (node (lf 130304007577741) (lf 981901277938794580) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448785) (lf 945832893064888332) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 15570108452) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3211631))) (node (node (node (lf 918828892453707914) (lf 774708756306296856) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655833) (lf 9298140883638609985564) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 9529769998) (lf 8120901717) (lf 8120901717)) (node (lf 16846348527) (lf 134153572876356) (lf 16846348527) (lf 16846348527))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325103) (lf 1318938) (lf 12819325103) (lf 12819325103)) (node (lf 1827023) (lf 1044917583901671446) (lf 1827023) (lf 1827023)) (lf 3293467)) (node (node (lf 1319057) (lf 837769597188259894) (lf 1319057) (lf 1319057)) (node (lf 15638143113) (lf 9127215112) (lf 15638143113) (lf 15638143113)) (node (lf 1135039063399170220) (lf 1126007667169984538) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342663)) (node (node (lf 61026049777679) (lf 1117024659922944112) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846519874) (lf 1062926485121449996) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440148023) (lf 129749620244518) (lf 66528440148023) (lf 66528440148023)) (lf 3252619)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 11879702673) (lf 8043483061248158040088) (lf 11879702673) (lf 11879702673)) (node (lf 14295916741) (lf 115458116829196) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554793) (lf 16778215462) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 927837191354310794) (lf 756694358065217564) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67624059232283) (lf 9150422816960100646942) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696389844770185242) (lf 8707754993589701623822) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3219847) (lf 129756465823826) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397643) (lf 1116985077504344104) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 7231754255613330292744) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 115458787917846) (lf 1712289) (lf 1712289)) (lf 3227943)) (node (node (lf 31338833174537) (lf 1116994973108994106) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 8707809033486695284744) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279994892218925104) (lf 1126034055449444378) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3424599))) (node (node (node (lf 1006739467) (lf 756694357259911184) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 8043492070646436053020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 675618011847245838) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702428837122097210) (lf 1062958370958917682) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 114910844559497) (lf 981891931620196380) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124085) (lf 8043708259921224646714) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 9224434964440348983310) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 135256305746036) (lf 3260681) (lf 3260681))) (node (node (lf 14832345229) (lf 1135001675037114412) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 9224011622776840503304) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 2550431770) (lf 136905372803241) (lf 136905372803241)) (lf 3195187)) (node (node (lf 1342104577880981514) (lf 963883580894396494) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 131405532684431) (lf 8707502790911056789516) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 891820483057057828) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 42334217805837) (lf 981863889644314640) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 7822257242551085383708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 1071934784021938190) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792889672658288700) (lf 1108019656671526962) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 116560313417874) (lf 927831144039825438) (lf 116560313417874) (lf 116560313417874)) (node (lf 16980091061) (lf 78073982828558) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 945838390623109142) (lf 6376087631) (lf 6376087631)) (lf 3211543)) (node (node (lf 999887088878010510) (lf 819754099167117364) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13356277897) (lf 1071931485487136776) (lf 13356277897) (lf 13356277897)) (node (lf 132507057873069) (lf 107756703334426) (lf 132507057873069) (lf 132507057873069)) (lf 3522881)) (node (node (lf 129754184654988) (lf 1135023665269669972) (lf 129754184654988) (lf 129754184654988)) (node (lf 16174948559) (lf 76968364376076) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 16509747236) (lf 139104664576213) (lf 139104664576213)) (lf 3375473))) (node (node (node (lf 25840603766799) (lf 837759151089598488) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 6862963501421172195358) (lf 8120639541) (lf 8120639541)) (node (lf 1777879) (lf 1071934784022036494) (lf 1777879) (lf 1777879)) (node (lf 16846282943) (lf 9224416979728653418564) (lf 16846282943) (lf 16846282943))) (node (node (lf 963870386419859607) (lf 783718698635870248) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564855) (lf 1318950) (lf 1564855) (lf 1564855)) (node (lf 778329) (lf 1107967979624382486) (lf 778329) (lf 778329)) (lf 3473693)) (node (node (lf 29140078338053) (lf 954863187500105782) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044953874094915720) (lf 1107960283043086344) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 201218077605934) (lf 15570108442) (lf 201218077605934) (lf 201218077605934)) (lf 3359055)) (node (node (lf 130854635831471) (lf 1135043456478969976) (lf 130854635831471) (lf 130854635831471)) (node (lf 8929188018558074372242) (lf 1062926485121548300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 891820483057057830) (lf 16712130803) (lf 16712130803)) (lf 3375481)))) (node (node (node (node (lf 4630814725) (lf 95668450910254) (lf 4630814725) (lf 4630814725)) (node (lf 16174686381) (lf 8043492068447412797464) (lf 16174686381) (lf 16174686381)) (node (lf 16443449557) (lf 135249326424076) (lf 16443449557) (lf 16443449557)) (node (lf 136905775325369) (lf 1071984262045827110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 44533509398537) (lf 810737553593761820) (lf 44533509398537) (lf 44533509398537)) (node (lf 67624193450011) (lf 8043735266125826129950) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967399051474) (lf 129751902421006) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3285391) (lf 137453047332946) (lf 3285391) (lf 3285391))) (node (node (lf 50029859659787) (lf 819749701120606252) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548465) (lf 9076428662987640897544) (lf 1548465) (lf 1548465)) (node (lf 1925315) (lf 134150485868566) (lf 1925315) (lf 1925315)) (lf 3424553)) (node (node (lf 89464347826477860678565896) (lf 927853684363739212) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062970472298815628) (lf 9003056017858387312648) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507192074449) (lf 311332) (lf 132507192074449) (lf 132507192074449)) (lf 3440987))) (node (node (node (lf 122891) (lf 810737552788455440) (lf 122891) (lf 122891)) (node (lf 16443220149) (lf 6862945485923151052828) (lf 16443220149) (lf 16443220149)) (node (lf 135804250415315) (lf 7305586271203111387150) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 15838576690) (lf 16980598971) (lf 16980598971))) (node (node (lf 7674638256168252850312) (lf 1116999920441557020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074925) (lf 9150566947541339553850) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 82466727739414) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 9224416987425234813010) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 837765199141748782) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953868503918561476612) (lf 82472499068936) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040960235) (lf 129749620129818) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 163831125229578) (lf 1080977171206242382) (lf 163831125229578) (lf 163831125229578)) (node (lf 1071971074416623758) (lf 7231799293808627335180) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880275) (lf 1126007667169984548) (lf 16577880275) (lf 16577880275)) (lf 3178857))) (node (node (node (lf 112710479093899) (lf 1116982327450206224) (lf 112710479093899) (lf 112710479093899)) (node (lf 104465954168982) (lf 9150422815860589019164) (lf 104465954168982) (lf 104465954168982)) (node (lf 9076798002144061571222) (lf 882783596853886990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245789) (lf 8560181070686570725444) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 47830836387863) (lf 981874339568369694) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 1125988427059118094) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 1098960780235407382) (lf 6375989279) (lf 6375989279)) (lf 3375385)) (node (node (lf 1318945) (lf 954862087988478004) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 9127116808) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091597) (lf 129749620244506) (lf 139104396091597) (lf 139104396091597)) (lf 3260741)) (node (node (lf 1433647) (lf 1117010366271782998) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 9395535884) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 1108000964973576228) (lf 136905641074869) (lf 136905641074869)) (lf 3482023))) (node (node (node (lf 9961593097067841052682) (lf 927848735823216664) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416639157) (lf 8043564129339985739806) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1044913185855258638) (lf 16711885013) (lf 16711885013)) (node (lf 16577716415) (lf 115462009143366) (lf 16577716415) (lf 16577716415))) (node (node (lf 10330573028833030774806) (lf 918826693899681832) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 516157) (lf 137447141163041) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 945838390623223830) (lf 1056857) (lf 1056857)) (lf 3440927)) (node (node (lf 1315079681447600132) (lf 1080963977066709046) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928820162629) (lf 108860778528776) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507191861423) (lf 16509747226) (lf 132507191861423) (lf 132507191861423)) (lf 3539279)) (node (node (lf 1450033) (lf 6420151563962208682000) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 8560172032700990390284) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 1107993268392067110) (lf 16577880279) (lf 16577880279)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aae0208efe941f2aac5218051141d3c0603c807b14fd1b1e09f8083000e3c04363503f82c609e408145d78bae14a281ec21d017940ee2728688a07313ac22d437787ca089405f437586ea144c1bb503785ba19aa81ac3db097e14622cac68f0b2940ce1f180bca06308142c9502f85161774315502d85921962815c6fd0dbd40a62828509073d409e23b84e907aa1462812c161078e01f47f8c5031fe2053a811c1210c66089c6b2502182c60aec08d812ea03f11b406f80fe8267059c02884b9026540760b182c5009e04ca80dc5bb066e031420c83f88da309f423985030da203fa80cc02b011d405e0f28f508e3b1c740c34fd582ce09f42398fd5014d405638a81868f7b1ef428d50138fc21b4e3d786d2a02308441e880a49feb12ec7fa900d0cb5403e25d82c90cb604bc806c8170df31ebc37c4ee18b6e14a2382c335018e16ec77046af8d5e1c12805c52d04f640264048596a00f0a9c0de46a98d521e3c2034fcd859212ec32b8fcd0c2140161649003897640060b181329fdb05947f64fff862604043a886e38ffa1b8a7fec75106253ebe7d783129faf05947eb46cf8dc61ff4367474590361d127c3c163022a13647c381309ff709f4308810310021b9e3d786e69ff308142cb4ff781da3d827fac2c902653fce06283f68d5b1ab40b286e702053fc637e87a49fdf140c368c6e30ffa1ea2355c6ab0da11f5e3eb86fd90361bf21a1c33306851a4e34987069fdb040c37981329fd71cdc3f6c8070fd93fa61528f048eb73c7c11447438eb60cf2349c6930f651a7634e800684731d0c11c4fe7820a030c07a4fe186663f827e1c4931f853f9628e85e29fc7033c2f14fe1884e0d0a7efcfc502f91b5635786d49fbb059c10883d1015211cc13e8fd49dd73bac28d4f7582c63dd211dc23b0e821b827edc2491ea11ece3d9851a9fb33f140bd46f38de6204437047dd8d561f72390c6af0e413f5e0548fd58d9e1aa437181029fa73be43b24fd184220f442cb4fcf859212ec30a865b1f9b1fe4407c811101d3f2e2e3846f09661854203878d0ff13f263b1871102fd3f1e7a281869f8b1c3c3b0c7a30ec11d0e3a187fd10251ba635786e88eb7146c3ad88050f653f0e1518f208f0f0fbc00387870fa61a727e0c0270e261ac640286b09e771c540c4471d8e3a3cec1a44fbf849a1a5a7dec44f1f593eee27785189f73130c09d4fb78a6e18ba7dac4af09aa3eaa7d9c21b0349291e7d982bd0572291a7d9ca43058e29827d8c3130c263ebe3fd87509f5b0cd41a74f9987b63e627d5cf8702653ea6179821503e93e9e17683289f4b3e3c24e4fa386463e8618b81f4943301ec03c8a189f3f16e42944f9d89d20d341de4f9b85960aaa7ccc34106e53e5e19984e314423e327cac3e10b693e4e1a084c50735288625e84bf0685287650e807714411d3e3a783129dbb146c76e81ba9f23162c2ba4f8d87aa3e3428c4f8f87ea0fdc2e084a082af05a40ab4f8d86a60ef27c5c33500253e2635787b08ff71aa43fd4f878a061bcc40887a69f0b05ac266806702751e36408878c8f5b1ab43d685028eeb1ebc3ba46d7900e1b5a3a0c8110e813e0e11d83130e8220443a74f81890218b27bfc1270f0a1bae3f786ea9efb15042b64f7b8a7618ba7bcc5410ad53dde10d82d303a53dd6099823b0dea1ff43a14f738b7a14a27b8c2d304813dbe169821b065105560b481549edb15042944f6b8df20c4c35687549ed30a846f44f6785da0aaa3f4c3330fd13d963e987289ec70ccc009410f82da120c0874f6182da043a3b4cf5b0ed13d561648f549ebf020c7aec7171eb71fbc3634f59818a004a7abc5430a513d5634584bb062604cc3a78f5390221bca7a8c68f0b2a202618987dd0fbe1d4a3f4c41707f11e4e3c287898fde20223bbc81b0f251a8e40d87768ba71e242e986a30fd11f2e40287ca9e9f1c540c247b58f6a146a7a6c7190db31f4c36c476d8f461db2776c0411e863bb234cc699000d3d2e01f81e7037d3d2605580909e8f3b7c7764f459e1e1c4a396c10508c51a9e353872c9e871cac7a0c0070d431a8c3504f3f8d4e1c7279ec71d06963cee353876e8d8b201c36246978d2e062278bc24f1e2e3c4279cc76d0f461c6a79bc33108620d2c1f787678ece201c3c14f358eb61a4c348c691000d3cce00f817e8e4f007c34dc72702f61a6c3854f318662100434f47118d4e1c421f6c33107d93cbe78787229e5b3be43c04ef1800e3bc40bf4f2b8f461e22794c7d30f0d3c9e0f481ba9e4b0a8478247158a361c5440387b49e47030c009469f87da1e1c34f87b89e430cc41f7822d1e3f1e243d1873c9e3b07bc0c44f1b8326061a78cc24f1e0b146c782822c8d2f1c5434b873704593c5e0c48f159daa1cda789c7370d2e1c540c34f11849e08b23dcc7b90a351cd639a8f0f900a1c1a786cf091e173c1428d4f09846a08aa783c51b04563c163dc8f038fa61cea780c7ef0d313bee19b8efa9dff3b7c0de4efd8086024a77dc41706853be6402875a9def010c05580929deb0d041cc4ef382fa001c778c707100a1a42777c04300253bb602081be9dd71ed4774c8070ecd3b9e28d8edd037d3b963f787269dc71edc28d4ee1889e0fea76fc51b1dbb1c9c76dc7ef0f6d3b660f48ed303123b5e3928ed5900e1c52769c04103d206fa768c34d06e1) (ReplayFast.packedGroup 6 0x44de00f91358d2605f2899c27b0c2944c63fd87a4877f0efc2bb512f88020cf2896c7b922573c0c1145129807e0202893c7151e391b263648082a24b2a4454280e11435448e20c83f68ca319443ab512185463c12357c14b0d5e140a84fd09f0aa51eae3d587b29e7b093c79e433f803e0cfa88fc6ab0e0144760c981849fb3007c7ec4f1f9e3e08aa7a2cf450309446e0c291199e7e1f2288bc53f0a513f2609f808286773f2419d472990161ca288ac73d0459444e0f78184a22300f47a0510f83d20612393c727037944364078754a2173f4480990109e7707a479d510983d20622883c32d0a353c7e78f83eca20b1a840c34edd83d23b72356c6ad0625440e01d81baa017071c3de8711201544062c28688a1ff0a1431650fd82760b5406a50fb89920b3c09d50f9897a128287bc2f902b543d6179828304c143ce10b80c0a0fb0a8483e50f189de0eea570cae1065143be15e865721db203c3a750eb849e061a874c255030d439e128822ca1cb0cdc2a1909aa1c7056404b50e185a6084c19450df845e436286ec6070a65436e2dc85e10c8d436612782288b9f181c2e750d787ba16d286ac21f0b61434e3f88718a1a3041406a50cf827a039a866c651095a1d5a844c4352111432e2188348a193161c1128092a18f10ac2fa50c5849e334a861c44f1f7a0f5484c835d21414306781869ca17f17041fc83f7087a428285ec64705ee40ea85dc2d70cd942e6142862aa16342c40354fd99fb20cea85bc13501a142d60de8267878608aa132c267062e0992859c2a11e2142c616c81d49e4b3c9469e50af8332061a856c0c508260fe2855c40f20b942a62e080c5082e3fcc1fc843d06a24282853c24f167942961be8342a14711dc23150a18932126c28c509f8f961eca84ec4150685426e2e08528a13317041fd50979e6a0cea84ac5431f3d424e10d806ca123162c298508f85ba191a364c6c90e554236315853ca1170944839508984aa039a843c27d0ead40960c89024a10b07b40dd5083802e3d02840c255031141fe36b80e6a0fb093c39d507b8e060c4a83cc1e7031141de3bd87a69dd73bac1a4507588f218aa839c235045141c6130828301e541be0c88f4ea0db079c0dd506b8c0e17427dacfb50a3541a61a4876707d5419e00c8f40a0cb3d0439e8228a0c716e42a186470cee19841945061890a035282fc6390a511fe63fc880f0cad41761c98342a07f108c1a15031839240b60cd9025802e05ea3adc75b07d5407e2dc865f0c8d403e11487358e6a05fa805c01b02f53fee1998f9e9ff3181c3da8ff58fda17ca7e7c3330a513f3617590249f9704140694fb59e560faa7d5cee906913e3e2c98f878fba1e9a7bac20f20153dbe0b18faa9eab058c7da4a1d8d163f32368c1650da128660b18ff490370b047ba48118d163f3a403c68d1ff520162578f868ffb0cdc7c747ef82c6403a3f3c68b1f951f9650c8a1c8fbf058c7aa47d388e240fa3e6c68f20611f060b2901e8f5f1a2c81647a38d1e3fe23bec2871edd1d66140825e867f0cb419f46158d1a1852309c68d0c2504c60b18130825f058c09740a182ce0282051c16701450cf6196833c86770cb419d46118d1a184232ac68b0ca90d2619783488153059c05440a582ce02922c8c68f0b21163e347858e8b2f1a3c2cb410382ca040a07fc16501fd03f60b280fc8203059408046578d16195a32dc68b0cb5194e34586528cb31a2c32c45938d1e164a37dc7590df51d2e3d7877c8e071ebc38140078e96001a39fc74b0e7d1b763a586dc8d771d2c35d46ef8f461bba36dc7a30db51b063d186c08d731e8c35c477b8fbe1dea3b9c7df0ee51cc63ef87308f2f1ff43cb478f8ffa1e3a3cec8110f391dc640887708e9320443a4479b90361e6a3dfc7d30fcd1bb63e986ec8f771fbc3e646bf8fde1afa3d8c8070f811ace40386b28f5720143f247a9900a1efa28dc7bb0a35140e3d885028f4f1eac28147a58f52140a3aac7a70a051d4e3d2850286271d5418946a58ea60c4a003c6a5000d1a5634a800687d70cc41f543ef86620fba82dc3331ddd052e0b0814a829b05840a640a782ce029a1a5c32f0695053e0b0814ea07b05bc81e503382de40ca808c1672021408625790209fa31a3c7e84ff3866e3fca510c33314413e6623e8f989f7305ac7dc5059850e3eca7c9c3db1f253e261438f70818305bc06040bb82de02ea05cc16f017102fe0b780be817b05bc05e413b82d604ea0aec16902b905660b4815887ef0cdc1fb43f5866e0fd21f9c33707e50fe619b83f887f70cdc1fd415b82d2056a1bbc16f06ed3e1616c8f848ea3067418987510e3f1ff438f47578626140c7c487569ecb1c1c3894edb9f8e05ea3a6c74d06251f4618987590ead1cee11681bf07873d9439d434f866a0edc1a743bf8a363b6c3e841fd878614241df41f983f20c640fe46c7807a1b1a38ec32f0e391cbe40d872ea0af3ba43845055865e3baa7afcf5f0311414e11a81788d931e8c364504b803e412a828c6070be51fc63e987f090171f4c405504f865e0d2c826cee90e490d1e1978346a0971a4c0bf47b78c96146c31b87890f6d3cf61978f3ca0931fbc3e84707900a1c1c0bd475d9daa1d72823c1890d43001c350871aa08b146c00386a10f75410e1268f04a0833d0c0df47cf900e1f3a79ecf3d0311)) (q (ReplayFast.packedGroup 6 0x29145258a6b0afa435214bc6490a2a142c192831b052e1a24342862b0a8616e43234297857a1a2c0b4816b146e0b940b78a07143e027c0af8517064e05b42f685fd0bf6294407b80dd04de2ba433785b114d6084415082578e9a1d1412b409f8a160c6c3188685052e17f42fd809f054e05a40b680f70a220c84318866b02de057c0b58517064e2a4c5088ac114b6289455d8ab30d1612ec16480e308da137413782e915c6192c57386170b6a2af410883d10ead027e318850b06361a142f686870a220c84335816902be05b4245849309220a7c18091590d16027c08a8305224a2a44236864d8f4a1e5c21c409f8d1605a40b680f702de057c0b58a2f140a293c52c80dd04de0ba4236843915c61e643bb864f0dd21d343a9809f02010a7e0b4816b0c990a5e28883210c6219ac0b4816b052e0a7c326c121023618cc51e429f8c62142c18d86850bda1a1c0b7816b14be0a7c3268305022a28141e883cb14ba15ec52a464d860211cc13e8511064218c433591590d161244245816f02be05ac28b832722621eb429588010b6a18443268757142a0454502821114b928560b781691416084454a429f8a220c84318866b22b20c04285831b0d0e15c434285ed142a0a7a52fc16902d62a5c08a8a5ea2b305a40b59158942b05bc0b58305022a0bac5028a4907a215f452e430582de05a450583d107962a542bd8a8c860305a40b5816d142a045450d429f86060c041828491091605a40af816b0a2e0c9c23991310f5a14ac40087e10b6a18443258593152a045452e42978c62142c18d86870ae21a142f68511064219ac0b7816902be145c193816d241a16d490c8297152628445608a25157e2af434582c904fa11cc10883d1242a1ba43e8814101fd0a5e0b7816902be0a5c14f8a1f02262a945538a0d242e2a8a90cc16f02be05ac0b68a5b14de29b45038a1714d60a5c14f92178d1609f4239821107a21f4490ac8030fc618443258592a41b18c4285831b0d0a17b43438511064219ac29582a72419484e5368113154948462b8816f02d6281c8e283cb14d615ec532520f822612ec5534a1f82d205ac0b68a1f0226285a898c68d04fa11cc8988612a41b15c40b7816902be05ac0b68a9314222b0452d8a25157e1a2c25d827d08e6184c3ff88010fba471455e857b156e137c1e587aca417145c19385370b694826193831b03ed481e05392058d561a92901c0dd04de41ec0a75159a2b22a62900c1e920f9407e25f901ea3ff3eb42158f2ca3fb071c0bd506da3e60dea57cc03f20d92b3e1978eea95972be4567819315952be60c8819b15f115d60f68574a3f71a1484a8688a3f30a2c2ef862e884300f4003441b8836108428c51f783921cd40de51f58082001a8f9c3d51f5947c6797817ea3df0b6c10981d28d931b240df51ed8a8216e432e8646a3d712fc1cf51e98f621c228f3c1d7124547962798684a3c714742f1828b0bd147862268fac8f270fb43c98636a3bf131c8eec4cb0685476e26586648d3f0cc434f51d983223f6239ac0010e6a08aa8ebc6170bc92b4e01d8ad2a3ab04bc0a586fd0de10cee00f833a8de703fc3718ffc85ff0bfc18086f32001474e1648656a3a3430411651cf87fa03628e6c22f01b1472e1968f40a2ab12f4270915483b7124c1f741d783ae0c7c0ed51c9806611dc1f18518a38f003411082150125471610883d10b291b3e17c84f30afa1a22232c27d08e6040436780a688c311942838460a3870cdc19a84e9077a144c22d51c186660cd4286850f06e146fe19b8335237b11dc22d51bb80ee0bac0a751b986660cd4284850706e146de19984cb0cba0e628dac27d0c2146ce1968e5ca363124c1f651af8a0a143c1e04f2d87d63cb419e51ad85ee13ac8d5c6010d1146a610c918ca34f11e431451a588660faa8d1c3e3017d468663e919f9c820e9471a519d85fa13cc0ad519b87fa03528ccc5c91a05465e17d9100a32b13bc8c9c2f70d09464610c85b4a31f3eb487fc4e121fd46361f085b2a317116407a43a187a60f021cec3a10a1e0e72361c4ef0d0d1ac601386b10d8544062779100a3130a2c06a51838c0e460c29950ff88ee40d22fcd0ff0bf214a20aec4ed02b9461e10d82cd0651461601f8006a3071db43e3518187c216b235ec4ed02ad016e02d80270d661af2882c24d220945fe85c85f91ed945ce2a59172a2fb11e4316517b818e11442df83f69ef70a3c7bd517985c209ac3a751778976203c7a98659054e04c28bac2770b9218428b9c20b0b2545c6275917081df13b407782f502b145c617b86010d0945be11280c0a23306642999119030d45b62d8916b8cd6150c8b4cf9f0cd9459e22c8fac8de71bcc07f5165890a18ba8b1c5d905ae14a42a1866aa2c30bec8afc5990b0d457625f84c507f133e628681370826035c06982891ec10ace67f840119f10ac61588315056541368268346a2b744fc5535159822a298201bc0371e81455e39f822a9fbf007c7ef833c94f31ed43d8909094ef298c54d8113156928a65148a79023629da8aac3f10939454e37c812ea2a304c480886ab0ded453e13e84730c2645362ca914b8fba1ffa8a4c2a7037d451e2ca9013014d45161268228a2871a9c0de51418ec20cf289fcac1022629ba7e4c03d1f9144f622783fa8fd303143f4513b83263d3a89cc42901a9) (ReplayFast.packedGroup 6 0x5bc0b58117022a281445388a309b2027c28a832502d2057c28b832701ee29742d8864f0af615e43e98a4914aa02542459159040601dc1e58ad915be1a2c337909515ba18ac56d8a5f0c12182c32840f7828a05ac08b8115114e228c180809f0a2a142c1928169063605b414b85830bae297c5368ef5149e03dc06e8ae90cde2b122ebc57102de05ac08a8a05149201dc1e882110d1e229408f84d90602057c23985d70f5a1d4c28187330fc21bf436a81f10b2a46ec053852d01ba061c01186a08baf05ac1908511095a29843a2866a8b07045c08a816b028a142c18d8582852f051408b81150a1605ac18d82970b071a2434385ed0b06297c2eb84ad14c21d1631d848a8baf045c180847304fa05bc0b58115140a0f44108868f028a13640af83210a220c9c3ab87ad100218442e2866d03aa291a2c1c50b06361a240b7816b022a28141e882110d1e229c45184d906020c940b4815f06421444193816d14da3bd452780f714b203741378ae308da2b942c58ae10c2e19b457390cd22b10a5e0b7816b022a28141e8868f114e228c26c830102be15c42c1858514aa01e4245829714be29b477a8a4f14b203742368ff0852f11cc14b448b82d6229c45183210a2212b42548a6114ae0c0e2eb866c852f05bc0b58a0507a20844347851502be145c3d687530a061f8435186d50b2a0eb4053852b03070d1486a414582de05ac08b8115140a229c45288a3023e0c0404f8303028a050417582e91492293c3278a6d14ba297c1e88465004a008c7a0871b0306482457d866f11c1045e0b481171526122c55e829705d6193c557429782d6045c52d8169152626444c68517064e122c55e85b10fa644fc16484bb02da289414b8abf08e609f43a28517064e16c40b78a1102d22a4c0af864f0af62abc55b820309be0f2c3ab4aa58ff218523e9c3210a2245aa245c16d022e289414b8abf0e8a05ac52d816f142205a4549815f064214440a4913f0cd619b44c6899109150526108847304fa0b243e9814902861bca541c6e701fd1f4e16484bb07a20844239827d0eae050436842978e8a045c4c6899102da289414b826f21711d1608b898d132205a4549809f02d60c84288868b159244fc31d9168852f045c8808a83052e05b4512816b14b605bc50881691526027c28a832502be0c84288832706261d3c36986e7101e1d1455480250fa62ae4552866d0c5e44fc29a84bb0f5e2af41e8854b01522ab402381dc8e8b045c8808a83052e05bc508809f24161d141e88abca20326344c8816915260ba485cca6d15652a0e0b5811714b605a454983210a220b041648ab1150644fa3a2c16d144a05ac52d8169152614540af83130e9e1b9c4078f7b154a2ae425a84710e8a1d5a552c5c50bb644fc25d8656852f05bc508820d04222aa49058abc822f05a450f82970226238c46f811708da11cc5508aa51deb14542858325063617ec562d1fb0c55045e0b48297022605bc50682bb143e045c53a8025041a09e45628aa307a23f5c0b4816b06420c9c023804f03ba28a2356c2790d592b160b78169141a057c28b83270b6215ec3278a9d012a29fc1e58f0105c62b14903411782d20a5c08988df11c6287c08b826f04fa2a245368aa4950717743364a6d8a2a142c18d85fd23f642e208bc29b022d2386192831b04c11e46245866c8c9f145c193864e822f0a5c089816f02d2283428b8327022e080c1088a7f1546193e2be85b0822f0a5c08981690c9e2a0c50f816f141a057c53682bb1ffa1b8c1898a6f15461be43e887911032238408b83210a223bd433685c50bc22a7c25a8409820604cc2048023212d3bd614b8113013e05a40b58321064e483c55387af1577152c0ea8a2894df145c19385390b6929b60b4868f0d1a2a8c9058aa48c9f05a414b811311be238c19085170a220c9c327868f0d162a8c8b68aa68c9f0a5c0b4811302de283411782bb02be05ac28b851106261be40998a770c9e3bd454f464f82d605b48e7429782d60c84288816d052e29bc336864f0bba176c06c46ad804a0834356464f8a220c840b5829714de19b40b48a37023a0b9450f8517064e29b413e84730c9e16d45358abb05722914190832703a92aee0b5816f140e0f44108847304fa1a342e2850b02be0c6c3e8874d0626200c3f186fd0e5e1b4c30a91b50a5a17b434485710b262aec0b5816f140e05a451b85150a2e137c26e814714ca29a4053834d21ab00841bc4abb82d622d43de850b063617b4344857102d605bc503821102d228dc79f86a71576292c0dd91010396299403c9010957746ec03b90e903e1193e0b58a6d0d1a1444190866b0cda17140b48a3705ca05bc50388b71166057c28b83270a56425430a85b1100629ac10887d105720754522448b8a160c6c31d8ee123f50a5e0b4816b146e0b940b78a07143e145c15e829714da193c295848b08e609f4345816b02de281c0b48a370a16057c18d87d110061dfc3f186130bda1a242b892111ea229ac2bd8a6509be01e41d5464f84fa1a2c0b5816f140e057c28b83270b6a29ac10887d106261b9c40c816b0a2e027c0b485110c9e195432c85c7096e299c77a8a768c9f05ac19385170b6a29ac0b78a0707a211cc13e868b02d228dc0af854914ee193c2818745828603fa327c16b0a2e14442598ef514cd122e10482030422))) (q (q (ReplayFast.packedGroup 6 0x44604f8991131a13fc088412d8d4a1d5c355812d014904460b68a250bb2193c346816f142205a4549898d13222bbc04f815f064214440888abd02922b04183c60b0cd104460b48a93131a264404f850b063604441758aaf0afa050e3438689026716f47b6411182da28942ec864f08e61a341838143022205bc508809f0a8e057c0b58517064e18e429585b310221f440998819155a013c56a80710abe19444c7c4bb0cb520460b78a11040615f455746398d1a151c40886151582200c2b087d104122ab22ecc307028604440b78a11013e151c28a832502be44042ec8ac70c5e14ac5168535157917664c689910aff027c27fd1ed0e650c1e0b68a25131a2644137827d0c720bfe536864e828705b4512898d1322027c28a83210a22171417f8ac10cd2050c137827d0c7245fc327414382de28440a18aad041204440b68a2502be0c1c27f84fb08e6407432786f922020c4a183c09f064214442e282ff158219a42a0898d13222bbc28a816902d60c1c25c84b514ee2ae41a0909b08510c1e0b78a1102da28940a18aad009e08242e2811102d22a4c577851502be40747f686f50df200943718aa901fe3dec0a0864f0d1a0c4a17fc16f1422050c556804f041205b4512816915262bbc25d83070c9e11cc13e87df02820bfa183c5c502de28440a18aad0412176455e8515064a14d431741438b8a04440b78a1102da28940b48a9315de027c28a8325060e194434584bb02660c34106821115522af47db85630c9e2ad423983cf00a240047b786f502861b8c07f4133860e19440b78a1102d22a4c04f850b0a2e176455e8563156a0f3c02881330d560294039807700f22abc55b857f078104ce0b78a11013e0c1c32885d9157a158c55a81110dee04ca2ecc68b022205bc508816d144a05a4549898d13222bbc04f85470a2a0c940af81490c9e18bc880852b1fa21f8c3e8826f14da18e2183c11102de284404f85610aca2af455a805109720c1c37b9000860f05bc50883d1013e151c3b9838882232bbc0b48a93022205bc508816d144a027c1838309058a04ac16082c9155a2ac45608561157a263c01285d9155217147c4498f82de28441e8816d144a027c2a3851501523f5c369847108e61f8455c864f0b2e14ac8fc45d9955a027c2ad8ab102de28440b68a25131a26444c7802500463d0438781790a52176457a4a2d84220f448044a2b82d605bc5038a5b15de027c1048211148a15843c848e1895a194a468c3d11f0e3f423cdc79b013e47b40b587d39146229c399479b813e47b4577816902d6046c0908893112a1cca3c8c16902d629ac0898aa28e8b145c19385b70c2e445c2d947338a160c6c34386850a7e3b82327caef0c9e2afa328caef02d205ac8ad464f82d205ac909463995de05a40b58ab3150a045452745d3846a174c1f5460b8a82417a304c6391f9d175e2df844d07f5160e108859289ef08441e88f8e891f11cc843448b8f36125a181cf43220509d630b853c83bb10c479e414584fa11cc7d841178df2408207bd1530625027e577827502d6045c07b812102d2046c28883210cda28f415e84ad03ba05bc501814514720f44347809f02be0c9c14b8755101e2aec32c429782d605a444a816d1426224c14b427583ba05ac08b80f7024205bc0b4811b1406051451c83d10d1e22540b68a131126027c0af85c504ea28f425682bd0cae205c3d6829788da11cc51a8ef5147509d60b5811701ee04840b4811b112a224c19085110cd616e431d852883bb045c07b812102d605a408d850b0636135424784d7146a28cc14b816b022e03dc08d812102d2225444983210a22077415e82b7147a28b48b1866c83bb03dc08b8121023605a40b584d71466161451582e30ae205b450988951126135451a8ef5147609f427b816f1406051451c83d104221a3c28a815f0a2e3d44189852b0dce0d341bc80210205051608b80f7023604840b4816b0a2e0c9c2d8814509ae15ec5194145822e03dc090811b04ea05140b4816b112a224c28b83270b621f4c51e84ad0d16057c28186e904ea05a40b5816f140605b450981dd14de28ec513827d004a040a13ac16902da05ac509847303ba28ea0a2c0f702d2045c090811b02d605bc50183cb04ea28ca07bc16f02d203dc505814507a20f2c54a82751519051624581170602051452f847302d205ac07b8a2f095e057c181850304fa04640b78a0b11a210242bcc0232089102637481028607045c0b480f7119e234c285831b09aa123c26b8a91151a10242c0834d06061a142ff8528860719bc28a850b0642144422d84630b82031c323830307f11026285831b052f1a2428585170776113458542758a2e0c9c2bd85b0828b122c0b480f7119e234c08b82750812051426a8296891705a407b88cf11a6027c19085110d162b243c88a98881305a407b88cf11a6045c180846d052f3bd454841dd8a2e0c9c0ee427582d205bc5058517064e0f4413a4145822e05a40b580f7145e12bc0af8517064e1eb43aa8503102e3d4c3c686e9028a09d654a81dd8a6a16d20a2c11702d205ac07b8a2f023212bc180809f064214440a285c50cda45643d7854b145205a40b58a2f05920774023900283bb0c8419381dc828b05a40b78a0b02d628bc46883210a22474c54c866d0bb617745478a8104ea0b0420440f7828a) (ReplayFast.packedGroup 6 0x29f40a1857d0b65060e088816902d628bc25788d3119e05bc50581fb15de0c0413e84730d1a027c2a3815f060e060c295814311a22a520a1c50b063616640a1418382d205bc505851502be145c193830d152a16cc1848571060a15f454687530a0629f4351840900f6060c1d6430d864a057c19383d10a06102401081ac860f05a446988cf15de044418081fb013e151c285831b09f2135c26a8a8d15220c1c1848a95061a1a2434385ff0a8218e2186c16902de282c13e84730a2a145c2b8834d0b061f8c86a84088613145c193857b0b650c1e0b484d5152213e446988cf0a8e142c18d852b060e165c54a85990d121a1c2ff8f6c860f05a4248816b145e12bc46988cf0a8e0c8428887d9101e0a5e3d7830722b107ee0888aef0a2a05a40fd811502362a5c14b8f7b02222bbc0fd811502d2046c46988cf0afd0a5e0888aef03f604540b4811b11a6233c04f8a7309fe2bbc08881fb023605b40b48115143605bc5058025041a2a5c46988cf013e151c28a832502d618ac3178309052e02a4027805114522a2c2ae85f6852f05a40b78a0b064a145431783090a56083436987e10b2e0a5a184c3d1052f14d454a41fb82222bbc04f85470a2a0c940b7816b03f61e6c3178309052e0c0450283a706220f44186431182de05ac5028a3f004a083418880a6874f05bc0b58a05147e009413c8169145e0c9428a862f0a56151c09f853514ba3f443f086e701f90c460b7816b140a28fc10683250a2a18bc29586d30fc2165c186c53514b90a5e192851502221e6c317852b15de05a40b58121144e0a5c29a8a38852f05a40b6816b15de04440908a1302de280c012809f0a8e3f443f082970dce09e4081430995de04440fd85150f363dea0fdc16902d6297c0908a3a82232bbc04f8515064a05bc0b58111116e22cc52d8a0703f608341088a410f220c243278fb70a6e1d143164309822207ec577816b14b605bc50382110f22155c1068a41061a05a451b816d142e0c6c23983090202036c06e875914a10c2608881fb145619440b5816f140e0824522809f15de296c10887910ac6298c25b83cf06120c440b48a370a8e057c37086e3101e1e9432c84df074e29920a3c13f028e3fbc080455782d605bc503820d14820c9419382ff804214e40d641fb82d205ac0888a3702de281c17f807300ee01e452581fb14c9123e239827d1ffd07ee193831b0b0a07ea17fc2ff02d6044445988b7013e0c84288848f0c6214063998668891f05b40b58111142e05bc503848f14b62bbc0b48a37023a22d40118f4102d6044445a851a891f0bfc280816b0222296c0b48a3705ca05bc503809f0a2a0c940af80a70da6155c2fc864f0c56123c81791ed149a2b2415b83128bf305ac0b78111140e14040b48a3702da285c192831b08ca036c06e826314a1155e0b5816f0222281c28080a70da605a451b816d142e155c327846501ba037c528860114d1155e17f816b0222296c0b48a3705ca22cc45b809f02be123c2ab8313057229142ad85f68aaf05ac08888b3116e027c3058ac8891f05b40b58111142e22cc45b826f14da294217fc16b02d2044451b816f140e123c53282ff00ee292c2c2920885ff04440b5848f14ca194417f84b314ce05a457784b714ee13d452d82bd0d16140451b82e502da285c0b78a07116622dc0af920314a229b4327827d0d4a0c4c3558703014e053c01080df14d20d347cc448f82d6044432882ff0966299c0b48aef096e29dc27a8a5b057a1a2c2808a3705ca05b450b816f140e22cc45b815f00f2480c5288a6d0c9e09f435286ab014a011c7c942ff82d6044452d8651057a1a2c2808169146e0b940b68a1702de281c45988b702be155c1d38a6500f2137c901848f05fd0e9e318850b063605ac57781110d0a17b43438571116622dc1d38581243217de2fb85288aaf05ac0888a5b057a1a2c0b48a3705ca05b450b88b3116e027c2a3815f0cb220643e8826f04fa0bfe17f8a508a0305ac0888a5b02d228dc172816d142e05bc50388b3116e2bbc04f85470a2a057c28084fd079e0f441e58a770f2229942b185550abe194452383a70cb220643e8827904de09f45208a510c9e14dc2fc43a78a160c6c096c6310af61a1a088caef02220e9c2ab829b0259155e0b7816915de04440898a0d013e05ac347868b0f222a9c2af8561153601c40288ac2874f05bc0b48aef0222044c506809f0a1605ac18d8209040608445148a7f0f22155c2b0857d0d0e1a240a4c5bd0c8d04b60b48aef0222044c46f88e3143e04b4236847315423bd4327412d82d22bbc088811311be238c50f812d04de09f417f8a88825b05bc0b48aef0222044c50682bb143e027c2a3851502be05ac28b86a50e9e0c4c3ee86e702921ab409683a70eae483c25c84b514ee040c54f855f00420d043c8837b0a5628b21d3caef0222044c0b48a7502de283404f85470a2e0c9c1d385930f2214e42d9857b0afa3c0454e43a780e605a457781110226142c28b8571074e0f0454e46398c16191a096c15f02220aec3a781490fa2206435287dd0d5605bc0b48aef0226283404f85470a1605ac18d812d014a13d40278051145229dc2b285630ca21e4432c85830c6217662b88686829305bc0b48aef0222044c50682bb013e151c0b583cf07a229dc3c8855f0ac61944514804f22ed)) (q (ReplayFast.packedGroup 6 0x28e2520c72b15f1020e7ad8082947f0cbc8884a3d83920a845554a3b9ade0a847194a39807e4112514c193145128de83f8736946b3d348444a33815600ca210c32f084128c62188ace945f41545054a2d854206f2515c0c3197515fe2bf8d40945309340c34a278186332a512c03d2089287e127871c9437030c6634a15886628545024a199b5a06646cd4a178186336a19fc401067d1e0e0618cde8daf00cc0c58fd8823b1e0c79086d7023a039a50ac76707dd284e1528f0c9423141428783ba941b124c34f4a0b88660d2a503c2f902b128162198348872f0e5c28c4a0389c643e2468c19303222cc245bc01f065a1d0a45ac21f044a01b2453c2d303a9229612082d501a52256145862e902305ac0b78068900f0b2c12047ef8512034a3e9c13701a51c2e0bf85530f761c2a3d7c397026e01ba3cdc32d20891e4602090448f03139c0ab475f98760a8461a475d818a104c3acc13701ad17de3b1875f0e7e1efc11485f70ba11d5e0be912b0e191b4617d868683a307440e783288ba711d4368433f846a007c1f585d30f023c3c77c817f0a9e0cfa3a9c28f0c5d1d160f490808e6707a488e46e9832609540c390d320a11b8611a90d8881b031c220840d07ed1b5619691f48d771aec3e446d188f60352364c33d1fa60d220bdc193003e0cb489d87bd208a1c440d8817a8d5b08d48a246a38eba0cf2328c42b159d193e25787bc8c7310cc567460b854617e22ffc0410542430478445f9839247c48fb45f7848618143014583854a124c78f457f8802157a2bcc1652405016e00a805a8abf0cc47da448f82ca123a2aec167145905160b281448ab700fc3644557808241f22aac68d1ee904b6170812c8287059c0a1451580824802280c2b722f113fe011906289fb1a3436844f98592286227bc165100d05a610881688223081408844f5803647f2257c32f000d12962a18f7289471a2c3f7404d88e60132248c3d10b0506ae25d91d2835306ac19181a8881311cc8da43ad818e44f21d3c53f22bd0c9629f9160862312ec3d7430d851e3eda184c2fd23c90c1e17e8154860b0cbc8d9430189023dea17fc29122c90a7e1f2916e852f133c81b41fb8b3214f20c1c3190646097a0b4c3d1014a404c2c1415f894a141425141498632074a0a3c21303e904b615b826b0d4904462b98594813f1394343404d84fa184a011c50b02d205ac18d809f0a8e2bbc088802302360484096804d09ea13e426b8a33028e28f415e8659102a1f740af86870d1215040a4415f82d605bc0b48a030ae215ec2c18a38828f05a40b58aef0222008c090811b013e224c44a860b06421444280412d82d205ac08d81211126225419085110c62140414f404d95de008c14d816902d62bbc0fd81110046046c0b68121142611cc449816f14062254346809f0a8e142c18d812d0fc6051c51482b90412013427e84ad095628f4518855f1472164c2b8860b0d0d013640c854702d2057c0b585030cb2013451e414782d605bc0b48a0302be051c28183cf07a228c42b18a38828f05a40b58146825b07ec57781110046046c0b4816d02d60484509827d02de280c346809f02be050c514812d028f12b42558a3d0aca28c2096caef02d605a408880230242057c0fd868d023605bc501816d142609f40a18a2908e6224c44a809f0a8e142c18d812d147a156c2b08a3909ee15c482f868682870ae410487d0825b07ec57781110046046c0b4816d02d60484509827d08e605bc501868d013e151c0af82bd0cb21f4440b821104121eb451c8a29079e158c518404d82d605bc0b48a03079e0f44518855f1471008e088816915de027c01191ed009a045446788d30e6501360b5809f004647b43e9402383f62bbc088830104fa11cc346809f02de057c0b5814309b20454502812d14ba08441e880231486013414b84ad095645642b28a52809b05ac0888aef028604540b78a05114a047c2bc8300804705ac0888aef0286045408f8301013e0c842888147095a12ac254848922b2294c52b86690ab2008c5778111028604540b5816f140a04b452e83d10422229408f81fb060209f42398183027e040437286ab01520134822402382d6294c45388a3114a05bc5028023212e14a41a085c1160d060e0b7816b140a0f441088fd4828f05bc0b5811115de050c08a8a05025a29741e88211114a136408f81fb060209f4239868d02be140c36a8579028e029a096c16b02222bbc0a1811509b207ec18084730d1a027c0af8307025a28fc0c185030dd20c0413e8473064a0c9c17f8102830704445778143022a05ac0968a3f02de28141e58a550a720c22096c09f15de044408a830702de05ac50284d903f60c0413e84730d1a142c0af831b060a0f2c52a812d022a05ac0b78a0502be0c0426c8307060a0f3c529855f22b2158c5238025041a151c0c186590282204c3718100860f05ac25684ab22b2157c5294305804a083414bc1470a061b54053418382de05ac502854702be13f41e78a530ac6157c52391590fa2206432c414382d2050c539816f141607ec0888aef013e142c18d8183079e0f441828a8b152a1a2434385550abe05220c1c30102d205bc505802502d628bc25788d3119e09f4239868d0a8e057c1908511081220642818491052d050e0b488d3119e05bc505809f0a2e0c9c0c18a150406) (q (ReplayFast.packedGroup 6 0x159a36ac0411b0104961188a1b14d21b5428e8041065a2bf48838ee30dde3cac3c48d8b086a39140998e47054e46c424981250c6e10042bf84f88dab147419687bd0daa007c6d74f01844202fa6c8c4eb0d01362e0ed83eb1c8e10047c38e4294d308c46ad4a53863240ea513c3e306f5286e1188a948aff0cb452942318462007c50d832d0afe34dc513457f846215fc00f8a1b065a01041508f8f1b2115fe2bf8a8e846308c450d82510afe0cb47924a278afe29ba118c57f0462377a50dc57f065a2994534801f0f211d1e14082608dd70bf4344457f8afe007c3a3832d143634dc196851d0e8e15fc50d8a270dd609348908f010e8a362a780cd81197635f2513c747143615fc00f832d144e34de02082a115cd289e1188d7e943715fc00f8747065a34dc12787910a3a0cb450d91211e3a3e1c7b28a269a6f15fc00f8231065a1e44780457f8e8e08c41968a7d1bae3d0c3a382311bae29f421a824d0a3a34fc19691211a863e1c2bf475b84a210d43ad4cbb8022003c84a47479e7a32ec69b82a10e8e364412884351f86385c28e8e131f0e383a6c8c2311c291d1e00f87469a6f32ec79e82310a3a0a846eb8251086a439c7e1873d1e560fac2008dd11bb23e1c6ea4cbb9e7a08c428e832d1a6e354c6a686eb1aa23e1c65d8d548dd7007c20086eb2115362e6c58d911f0e36527c7d0c121cd3e1e008800f1e6315047cf4f1d8186333a671c2f105552abe3508f1c953f336c8f64a2b854228aa53dc65d0bd129d609f81ef14f528ae1278aa2942f030c68d481b893a008a3c9c03b17651e2e01e8c9a84b30cb4833423184b208c400f8a748f0b04fc09342318f0a0964150804104620cb45738e0a8f0b096453744f788e613da3a3c4011e121bae39f876284b308c412c86eb003e0a8419690431b3d1bae3cd82598dd609643a3478383da06fa3a3c00f002214a42db8743865a35f420087428dd7007c69d42598462096429f8d7b026636041ff8d488b07064480a43ff849a0a8c54f42598a3a35e2118cf87003e29a40618a731f0e000400e801f001e004440d85290b7a16dc11883ff001e004429485bd1a4508c62f68a2b0f06100467182a50926160c8d88aaf04621e143c586eb0e7e049411682e904b21d1c37c90050f25206e7c38a73142e3cf400f8ce307ff0a94249801f003a00041968ee30f723c14798869f0dd63c0c12283ff024a206c1154f3d9f0e007c79e4a179f0e007c28e8541142d3e1e3cd8a7282670044007813295eb0a8c01f8af49eff0a8c6674f7b843a229a7bacfaf0c213dbe0f481c9008206ea70dc0412291330e275868695d309446614a9d849a094470d451d8a3a2b04574451d9ab62a7428e4f65846a44b228ec51d14dd36160628d849deb03140618d2a9da700f409f8ef50d39147654e851d15d2007c1968d4914e63c643de90451e7e06d4840451d95d20cb451e851d1afe2ba41968a3d15d2003c00885290b6e16f400f8d811afa08d4305451d8a3a2ba41968a3d1afd14767b2832d15d228f4574801f065a07247b7851d23fe29046bd83b718a1147657481c90a3a0ff42008ed29edf07a477187b50f663b9476a8f0f03720624113817e9da7007c5398d7d049a05ec8078d77045e3b4a7b2ca9d1a912ae601e813f15721a7254eca9d15d11d163da8ed50e893d0e21a82510f723c1436c8f29211204841f74f3d81863342529c01d14a53c860618d1c9e3f030c6904f018186333277ac6d901cd2d661518b589db316dc7694ae995d2367a769c6170bcd38ce21285e899c7030c6714ae994fa34ec5748da89b5b0a8c6aa4cdf85ee097a66dc2f10d11331e2f485e3051645f2661cccd049a354a65dc251224130d6150824d1db12c2e1269046960f11641a74adf83262b7a247c68d091d2bee17d85850d852bd67a18f4a95df09348324ae9865a2aaa573c24d23a12b961368142872f0e3c1cb4ae3839206ea570d1e921212b7e3509112875f0ed41d7851895bb114c1da8fac95b713b40484ad98632075256ac1e722392b2638a9078958f0ecc7d64ac5a01a0c423cdc0410f352b0e01d8bcc948300fc7a08a409583010455fc01f0f352af632b900d20092aee151822c95731bb40934ab7876e3bda55ac2a11da52ace0fa858695630bcc0fa4aaf9efe0fb23b1c76306792aae15090429553093478e4aa78542293a551c1e70d2d2a8600f832d14492a7e0f48696953b0cb451e4a9b839228b254cc603152f0bdc3614a39865a28e2533c0c514cd2a560618cfc9527031471d4a918186346251bca3704592a3e0628d4a951b07241508a2d07870f0c7844a6b818a29aa397c72f03e12a2e15181be945b01045164a65818a2992544c0c50186345a542c0c31a3d06ce0d9822a950301045234a69818a29a253fc0c50186349a53ec0c319a929de00f801d17bd29d60628dcc94e7030c6604a058eda2812537c0c51ae929b60e581bc949b04fc5264a6b81863492534c0c319ad299e0618cfe94cb030c6614a6389e20562530c19309e9297e0c98f652239297600e803b148d1d9e50287672349296e24982a50f6d2966819803294af087c2da4a55865e146a529c0391e8129463568f151451293e0f38fbe8d8f0cbc1d281ef0d8d293621b80e69497066488d853094931ea42994a47865e4112522c19114873f1c0be4a39803e) (ReplayFast.packedGroup 6 0x18c431982ad11451c3626484c5183217e6005806b1ef601ba2e8c525215913f6287850508390e0629084c7098a15b419f91c912463744264889900aa12f449683fd045e129c7078e3f1cd60e040bf870f0e1a3cac78187bf084a3ab420980cd0d5a3a5c43785d109fa13541f5437f8a4a14845fe8bf514ee182c2fc8c21052a191a19fc4c923922264263893705921a2c25e892d098a248c005806f045e143c2828425083a104c066886f23a22f7c60e8bfd182e2fd419f837f08da3d528e8c5250a420e0c02a8e2b1b7239bc2fc864b052a191c73951c980161324262806f098e47240e591cf83922f7a8e4c5210ada002c03791b5983246ce0e38dd0a34b11b43aa518f838e411a8c3c8c10a9e22a21bbc377044a0d3c2d94ba196c62e841278b72a2ff09ec2968612a2f308440535177818a105c011516f9f5a47cc2718510a2db00340058f56a2c312f420583af1021280e7de844f1f76280a8acc1891e9a039a803c0c3200d446683f87369e733ab411a8dd09b0f2d245c58b51171e2a345b74b9f973e2d5411a8b7294070fdc50183fa8d371a6c0de4ad1866e2b426aecd87054635722adc1e70ab5008e01183f68697061479c834a9c330b2c19440238046386220ec023083943fe01191589fdf008c7f750e1804645827e6c0231f993e9e0118fa6872f008c1cb43af80460eba0e8c02303a1106e011841aa187008c8c750bf80464722854c02321fd2ade0118ab6a143008c8c3503580464382813c02321513eee01190c29f2f008c85f4f8d80464282581c02320692b4e01190269023008c7cb477d80463eea28cc0230ef9145e0118f8c8a23008c28c432980460ca2193c2f301290c6e2e083f282db0ccc252416b9082060441e4023804605b418d40238a2e14440b5839b07320c9c408916d00452b462e08f6c82df0cc4822416b96062b4c00f801d15a205bc0b5911895a70cb40b7816b064e01c456990449023002c408516d801a20420b6c0c502d905e60c981789f8306447e08186a2d70cbc8b4c6a103090c861908f4aa2cb007c0be5119864e01c27d5cfab0e6d05b60b5816d082e034a860c01703223bca83cc4011fbd2bde784801721812bce13e861115072a0c4004acd8a823b8240dc18b0e391b5e0f38f4e8a17181c88c43219dae41e218dc50b0642144418d881a864f1b5c193832103a607540b7816b00d6002c00680238046150429480230a1614442e0849d1599008e28585110942008a36bc6d7064e0c840ea81d3072a2c0a40dc2ab10350abe11381888047008c190831b055d1b5e1be86d6959b0c8418d8af68daf070457986d715992bde15580228daf05bc0b686d6959b2b3457991d915ed458e084841f01a5458620e905d06a6146220ec41d08461462830c47f20c1457e23f83f68f8b1efc3e24ed188ee3b428adc221018134e615382a31a71456623a84c70a31452617a80f502ad451607a8158a27f180c342513d8c7e0c223c4cd710f1239fa24bc4ab0eaa1e7424b513b89e60562898c19d0e42200a895c0e905060bd412f5125850603a412f487990ee21e4009511b843a074a888c2d903a5234e46788d30025435616c806121aa143c09d5103842e07d2880c2cf05554356030903ca0070f9480150cd82e2411a3a3c2f50e8d42e62088ffe9fef0a0c7fb509b8fba07a43e6509785d605327d3c27f1f4d099e1508267145942261988f40a10f47b427284bd093941fe77490caa0fb42cc02090c0a0cf10647ff85bb07ee3b642708fc308c5418e06880d5099204ea50fc431143d3d1600b81911e8a05f23c2c03d0f09417e6b490559cce124c73950479a7640ee6ec84931b991f3e7058e17092635222bbc7cf0aed350669f864b1a8140de14480f0a01f14342314a63811e298c049500d899e04ea804c5ef19c1401e08280f2a007089405e4fff8b760fe27f7c2f304320ca27f5c4810c513f662dc85e90bc61204145862c9fab16642b5856705b6131c3344fd38b7610541fb4fcd897a11d427085189f8f003c06a4fc3a0c2179a7dfc13709a13e0e17a82609ecb09fc14285e49c330d0c87f83f899f3079c0f68e1894bf072452f455f87fa157a52dc33114b515e6174857897af137c7e6455d8d1e157255bd0ff06852aae0628cf889f31a2c27c4111879204420cbc1e718cd06560cb81951f052a9e0728fbf04511e1e31c8786946f00d4822479b866a3bba3c3c79b0032007c196878715562d2a3c3c79b003e1e1c00e8a371b3e093461a8aa705421a5c6e98c6103be2ada51bc32d15562f5a3c3c79b003e37020ecc21b05b60762091c2cd0555047e0c98eda823b10cc1268787023a048c08f8a368f0f0934219869d0f0e3d945734fbf845e03ec06a48e3827e238a53ec5b723ad04960928a7d14e53df632e8f7c9f6f093c83c4fb18cba15a27cccee9068d3e4e20090689e5b0c641554daf803e3cb253dc5b914f529f6092879b003e29f2092cdaf02493e3e12687b5208a3c1476a81b5031104960928d710c721e6c00f81251b813d9636c812101cd0476219811d07dd3d0e2f485e3045e18141148feb0be508ee11d81029e7b064c38e4f25865a146c3b690ca8bab17542b44f1d88ea180a6d7c32d140a146a6c5c32d003e01043274afd82a60242534c5b70c2e178a50dc041200d1e262498e8a824b0f9c09246ef8cba))))) (q (q (q (ReplayFast.packedGroup 6 0x149432383f901a6226446088af114618cc37b81211126056408280eb034a22c444b83e91c3a37840c88b9a8ba3003c08180d30512090409485d10c2622f446085c7115d184e08181290596197c2908525090e191c00783f9056a0c7c18a804b0a1e14140b1811b20421bd437c87fb0d5224dc4fb89d70d1a11bc34285ed1aba0fa44f09171130609c417083130c26082c29585b513e51bde6c781c91a851aa63198d8f1a86072449485c71265197e4cd89970b8e26222e8c00f0206034c1448241059604a418f8315009614142e845f98236365c1518d608ba3003c24385210a4a191c1fc80d3208e1f3c6be84fd11322304451863303923b2a27ec00f0016045408d88d302b2041407580e9034a266c4cb8989131625bc47e83e904e2064c3f344c183923632094c103001e0b5c26781290fde0902094c4c109961494081800f07f2133c16b804b045e129c2e285dd0cc6197c11e80d3025213f418c800b00de0d0c15890470f9e417c2e885d90bf2228c090889307020bd417c88971142060444d45f9858a046c4c289971312015c23785f920011746354889889fb1494081800f09820fe426583430cbe129c02582d7099e17142ee8663047a034c094800b055a417c3e79047065207fc037822f0a0a174444c88bd115e228c2ec868d08de0ae409084fd1126056407480eb114222c4301827105c20fa42f78b0f1ff917462e886a9925224cc490846f204217e627e86f48ba3174408d85d9838e07245e844fd8ff60cb427e91368ba30b144c289971312015c23790010dea1bdc3fd84fd11fa08841118215108a264c49f83cf0a9a426a27ec27b03261852094c92d13ce273c4d388b3058a11bc02b816320021bd437b86f90ff61f7427e82ad0252263227ec68d05be0c641c0890d040e09ec189438180620692094c32903fe04a413d890d044200c4111821510aa06a44f1894b079e14ac2a687a282531a34189861105c217b4130897c81db013c0288922809703b402584cb099e198c2e840ed85a6040c0078f7106460a243e981d280970b4c08180ed090e012c7df833e80970b4c28685050096229c1cb81d280970e0416980ed0b8a012c18c821d025213f22b1c5fb13c113f643190050df2205c0d586310c660ab442241298206012c169852501da04a41c0821d0426086c2b185050a1a0e5c27e81ff0632058c1be800f090e0fe42e281c10bb2401437b86f90d56205c0d586310c660ab44c983d1102602a22ecc10320ba1494007848707f21714117850f0a1a141425389d713e61a3c1e886a913c21764768834d04ea116a2ecc95313e614842c389c71dfa01ec2b98c67191a007c38544fda0ba058c292800f090e0fe42e284a70a4213e44eb89f310c6254c34783d10d52278427e8587138e3bf403d85731969158e10d8213043a058c292800f090e0fe42e284a703ae151c1c884f913ae27cc43189530d1e0f4435489e10ac613f628784fd1da1158e4a9886313e6002c2908587138e024c03d8573177113f64f9850d0a0a14ac13a910b08b601ec1a689c6870304a426680ed090e1714169850d0a0a13f42a383970722446c0e9831903fe084c1c044fd899a04a445c88c10d16040c45782d30a4a178c14580ed0b8a129c0eb88a700ca0c64109821b1066226c44b816707a21aa4458856304ea098427e88a08ac714342fd862c8253087c2b188a681db03b409484cd097e22ca094c2d30a4a040c2f1800f001614841a1833f026e17e403585d901a503b616985250206178c2e2800f0016148409480d301da27ac25f8a21067e17e403585d98ace143c286802d0a6a0dea19fc521067e075a076c1290096141427c90050a8e1bdc0eb88a70d5617e418c821d0426087c25f88551296278c808807300ee056c46f404b85a614142538521008e075c88d81d30a8e0c640ff83230426087c12085c50cc6159c26684bf07220e0402589e313d6215416483d10cb6205415587dd203e17642c9404b85a6011c7bb911b03ae151c0e9831903fe084c10f83230482171433185210ace133425f83910702040c00780d30a4a45740e0822f0096128c48c89d712a603b44c184fd830213f2354c4d507d211a435487a489fb1494007915d0a420aac80f87ce81db254c431800b030603b407489e1011e23b41f4807718a5012e292800f22ba148408d82ab108a407c025870c8703143c286850511662304419889b11721efc1e888e1102a1aac3ee85930f4615c42b9852b11560dec1e0802100e6029a081c521098a131c27e8103008e0e040eb82d3067f159c10f81d282070cfc212810290cf0084080470d8236046481d88251de10cfe26484c50a8e0cfc2e8c5f903ad040e06684bd0ba213f426484c7098a1484005800f0e1a15b41698f711f120c5c134828b04fe040c7aa8867110e223c80286f9102e0c4431886331ef70ab443c4f5593ce27dc80286f9102e0c443188633055a265a433c4a70a4a1484239886712323d5415586469eab27ac156899b208e1f3c15d81911fd9219e28284a7059240147f686f50df21b8c40b80ff0622036c31882ad02b2204c4be80dd11bd204e3188633208e1f3c0c888fc8207129c45988c110ce22f445087bf0206204c32c82bd0556228a081c4730a1e143428287fb0dc6040c07f802101b60384458837b08be14ac2f686128f7f) (ReplayFast.packedGroup 6 0x4a408180550bc60a2c2e2850f0a0a08fc27c85470a961bd4319865f13c51bd600582b10a4a04a408180550bc60a2c28785051326197e8ce830905fa29a41948687232208942bd80928bb3045c16380550b8a129c55e411786fe12fc08c80550b8a04a40258937022e0dfc02a85210703407c1658ce2822f045c1588920822f24b444c86330356045c40b437f8252012c0818521068615b41bf83811246248432f85d88d531aa472982a71abd1aa615182a11b1d197e32f8e3f054235e232fc3831c56193e1508d688bb3012c0948381126e046444c82c906fe2484005806f00aa171425384d10c622af2268c4d117f60a845ea44d1854e0a8c5e3438186fe148402581290ada002c08c806f070223044d8899b00ae473c26845638bb22f12268c4c10c250e061bf8521009604a42b6800b023201bc1c0898509a2158c268837f07020464005804b00de072c3c4898489a30dfc1c08985023222a4253812900aa1714005804b00de14842b682c70c6206ac40b86f909a2072c80044d18c26044c46a919d098203b44238087035e2502260c2a117ed0e06290804b025215b4005811900de153c8da437f856204a408181190c8a134208cc1290206012c11782d5099a130c09b8ce30a4215b42928647023224843d791b48233149400783f90a4215b41a18119126e0e041bf41198a4215b4292800f07f20d0c260811906fd1306292800f07f20d0c40e892d208e412c82f40558252012c081822f094e1494007852100aa0b5426684c3026e0324120856d07f20c5c134828b050e0aac32384c1126e24b44378929124224cc47887cf208e18cc23882bd0b8e064c55244c18a421494323800f07f20d0c260837f02320e064f591b3039a411a1bfc6d50dea0e044f5837f208d0e062a7838089831ebc32f91b31859046608c91b2870318cc4d34119839a153c82389a680ab04a402581030a1e1494007800b0a42034c1448241063e0b2c02a8647097e01bc2b68119126e275c4d8899b0c9e15344f985b10afa06bc4a941198016012c2908103001e034c14482410596149409480550c8e12fc03786a9056a0c7c18a850f0a0a129c08c88170df2401409780ed0982015c4c28847022603041c088d48983143c28289211076044c06088c7070304140ac41198a42012c0948103001e034c14482410596149402a8647097e15b431886a9063e143c286831103560e0449189290a92171c4988933023216c21c0c50f0a1a153c2a589a31356171c2d889ad023319bc31540558d520464081800f01a60a2412082cb056a0c7c18a81290096129c02a8a2120ba0d0c1c889eb125a2634345870b10aa013c80e86d50df21bd440b870c80ab1aa408c8103001e034c144824105960ad418f83150252012c28685050a4a002c02a915d097e27ac49689cf131a0e041cb80690f7e237c0898d5d0dee350426084010c9635b23dfc50f0a1a14140ac815b011204140758fad06e50e063458505094e1c2c42a804f0412407437c881707021efc08988df02b2041407481a512fa2434170826d0fbd1efe5e48401179d1c2e0b1850f0a0a129c06081050056097c0ac890d12fa237c10382e104da044c07b40558206003c069828904820b2c094804b001601bc38580550f5e072c3c4c7890de91ebe4cd854f13091e260e482a317b11c3632583808deb07245f443818cae0a8c5fc40558e16148402581290ada1aa4081800f01a60a2412082b5063e08bc28784a7124624dc4948549126216d4295805520021bd43fd83810a6a23c4499846f0b8e44ca02ac923070601547398e2b0c1636e2385c521009604a42b6800b00de1aa4081800f01a60a2412082cb063e143c385892312421b54028883b005a0302385c521009604a42b6800b00de040c354800f01a60a2412082cb063e0c54286870b130a262402b8c2d18022fdc5f7865f080218ac612917b04be2f0c126896e8e17143c28286d5009e015c42380c10c260414089815911a91b5661882a317ed1aa608c8103001e034c1448241059604a4025800b0a42226445988af114612fc037856d230e193c2b1c5630c25193e5108499236630b460084011849184e2ec8d3e8ac746cc61882a517ed13f603b889a8233040c00780d30512090416582b5063e0c54094804b0a1e141425385250016148424383f909a2191c08c85470f5e0e44823905f09fa226446088af1146184c345863302421964449881902b2041407481a50182228444b883305c22b9227ec5250206003c24383f90a420a2412082cb0252191c286800b0a0a1f3c823804b0ad21ebc2a3831f062a158c2e889210c2613f444a85990d0d184e6be8401038e2f3a2e8c11b0bf210046ae456393ae2624810863315890466007810301a60a2412082cb090e148429281290c8e0c7c18a804b0a0a174430981191252275c4c4811b0c661bda08cc50d051218ac29082410596149409484870c8e040c00783f90232266c08d8d5d07d2158a08cc50d051218ac44a852104820b2c2928129090e191c081800f07f20c7c18a804b0a0a002c3278921104a1aa408c811511a6056408280e9034a25bc47e90470f9e05cc0c090408d531bdc6a084c10bf6192c4c583e91b05193e292800f090e0fe408d85f90c6635746a18331080235bc1aa905d0f122f5436a801b0c9d184e00784870a42)) (q (ReplayFast.packedGroup 6 0x132444c850f029203b441d8225053e16d41b584251cdd052660e842717f904e6025800f0271046e025800f023604e62638131899e035a094c4cd0261040e00584cf00de01ac16d810282370154025800f0236035c09b8139099a0cfc1a181291c560e0c5fa41298392248a08dc11b097a015421284131c86192c4f58e3b0926356a08dc055097a104c71d81c90a4a14841988e470c8e0a5477f80411ab5040e10e81d480ab148402a84cd099e040c2b3856d043e04dc888410380aa1494264804b099e17a41e38055009604dc0eb891d038e306202ac04b001e035c02a81490206012c14c896b0592129c25e811b06fe24740e390010df2205c18886310561046e4b1896b0a4a14844ac8647023618cc6c740558206015402585250a4204a426285670ada088c1bf830d0bca0a3c29b81a6861b012c14c81490206148409484c500aa15b40e084bd12c625ac410818b0a4a2564323811b0c6617e46b2869320a504a60a4810300960a6402a85250a4217a4094895f0b1e086c18681d309460c740d383c30a72159a1e1c04b0a4a003c8ae84bf07850c36025895f0a4a17a44b5850d0a0a148402383970ace0c342b0458f80960a644af85250292040c2f4896b00aa14342908569123a0c340e3856192d2171c27c44a38436123616681d28787258c292852112b2191c2e8905e8533040c02585251c660a6408183c3078f3ce471f402b805606921e1c04b001e148409885668703003c068429980aa088c025800f053214e402a414980aa052429c80550292012c111800f0533069c14680d08293012c44f80550a1a14142928521020623040a485670ad2131425f8397043617a445788b303a617341668647114635f431982a11cb10526025889f0206230416188b900aa129c1e184c5115205241e68315063e0c740d3852b0532163c3d1857103ee226a0a4c04b113e040c46082c311720154253800f01a2035c212828d097a22cc0a482b1114618cc72982351d95052645483cd1182149400585210c62191c32c82f1102a4284194806f113208540e3889b21362fba02ac04b001e015426380d6822f0b6c2b0821f03a9040e263848c80ab012c08b814900aa25ac44f88f90592058c0c6818f0326040c158804b12d61a2c25386310cb20bc440a88190fba1f440f2893b03ee15c42be859112cd040e18c838080ab052424684bd098a148408b8055031a063c0c9817106fe15b449b8899124624b40b182f102060e0618f82aa82070b0c345850f094e0bc40818571070224c42be857b123624940f381e509ae0f1c3e8877f07550e062b882c30b220a663ec880f0cb608d471f41038b6207dc498891b079a07a480b40558206015414c837f859a338a14cc00b0a4215b40378bf680ab011c0e3805511e1052624684bd022e012c29285210c8e052447c8919112e23f4486811b0c663594081c2350205052600584bd0a42149432384c5009606340c781490ada01bc14c817106fe248214cc959123a071c36a4149831e063425e804b094e128c4b5889f12b20b241c082990291128e26284bd031a063c0ba837f1336228c4c689850586128c11a8d5b104a1e42251c1630d16143c253800f0016196c27c84a31032011c02881150fa2211446981e5207a021c49f437f897a14842928647094e0adc0a4823505420a8c2128d9682931484292864702920dfc3458381116618cc32c8aff21d90e0634581630e9e203c7a98311054e04ba1bfc8c113d6058c08d902115d63daa14ec4d705370f1c1d5414985360a746b2412987220d0a08cc21303ed040e48c8897020613e41508047038e23f447882cd02920aaa08bc04b022e0f0c08c84251c2504667078521070215b46f481c100960a8411a811912b2011c02a411780961494290811702520dfc1c0833f059a123425e86471aaa35141518563846a2562246c04b0787003c06b43818096003c098437f809614841bf81c7123a24dc11a85cd1bde24a4262856c86ff012c007852117de15b4098c4c501ad04a66a680470a1a1414005839700de07046a281198096129c11a896b113e0b2480086f9102e0c441518735078606f208bc04b001e035c2128d5080ab0b3419f404b8a4201541bf83810095040e48c84a3112d012e094848d054e0dfc25f81030252123431981191166012c08b80550b8a04c42a384a28263011c098448d86fe12fc08b82b10096003c292915d091904c60e586128253045c025800f06fe12fc158852522ba04a4098848da31e2632098c1c7054236d2094c1c71a85040e094810313ae0dfc25f89eb001e0464158852522ba266c460811b1aba0fa44f081170096013c431804700aa178c287850d0a0a17ec8b886850612117c18c80f1020a0302025c00f02320dfc25f82b1022e14948ae8129020601542f1850d0a0a129c02588c113ae266c4f582c5023604c46ae85630de212341f486fd13c217ec22f86850612036c16f814b11d9012e025800f02320dfc25f82b1022e14948ae850d0a0a228c45986330ac613441cb904705420724729456386fe045c28685050dee0e5c5ea404b8bb2197c007811906fe12fc15881170a4a4574094810300aa178c14585c5009608fc27c85470a96158c4c681c9208d158e005863313c6237c089856300d2089419482fb035e252a32fc5d900160dfc25f81170a4a) (ReplayFast.packedGroup 6 0xa441918873059a20fc05f84810a220fc429587890a6a259a3c4c4d312ba21cc4ab800f0a420c8c18b8589041e0f2427580f512c203843c4893b0b0e06042b98cf28f1301cc0fb80870ae2232c2ca82e90be31f5c0a743f1890218a456e8378841b0a2c148820d0be221cc16683e3107d0836148828b051e1d641f88873050a255c28983c504ae18cc00783e307c220fc4b3820d0fa61e2429586290bf603d44b080e10fcd1f4e41f895d001624ec049818100f62c9a3c4c323062e3e8c0fb80730ae2451a3acc3e3006517c612b828505220c7418b87350be20f8c3e9861d0eb206446eb824f1b511d663ac82271bd11d663ac80250f111d66005800f0eb11f4e1f18291050a095c39a85130c66003c005831d062e18a43d1866f044e0ab4422802510f117c61488285051e095c39a863306460c5c0fb85f10fa61e8c113892d0f46002c1f183e10126268c0f6882b18b631e44138f0c934721c4012883c905707b42b98c5b18f220ac786492d9c3e066c6d247d3862e14243e9482180f631ba39ac875004a0f8c42045f18c26060401283e310790fc628482570c66003c142829106460c5c1f880f50be207dc37a87350fa7187434447358d9a1d3c3f3824d03d224f22f8c00f05220a141f880f50c661b342898257063a0c5c2f88629173e1d3c3f3866f03260934156873512dd17c6284800f00160a1414883170fa63e8c1f1914501210fc6319800f05160a4406a83fd0a26095c302842b0bf60fc43148b77169a05d41b185f116d645043f943f1801e0a2c14880d50a261424319804b0a4a1484142831d062e17ec31486890d0a14ac1ac859f0fa6116c7d183f107c601cc15590630c8e011c33685471042089c4c9910b108920864bf910b10811f4e290859f0b0d1b365ad8b67046a2d2a12bc633051e0a2c1428291062e23e412b84810c521b3428488208deb2d5c3e98b748d9b0a3c3198481052221b414588f9050a012c007851109d603d437a892884af187c145828f11f20a1447d863300960c7418b825707c6144433884e509e619a415686cc9253347c66a823519f91f4e11a8ba484af0a3c12b828b11f218cc1428291006617ec3e9488f80f22c823e9c86d001e03d437a8b39167a08d45a24257851e0a444368165051623e414288fb04d20c7418b87d3111e17b41f183e1106e244c108868f0bf61bd415588fd044e0b8415b8256911f0a3c14887d30a12207414588f9050a18cc18b862910431a24295886d02ca23ec18e83170ae2167c489868f07c620dc1558211238a23f43ee812c8fa72074145828f11f20a44436828511f618cc0258525001e14443e98821111e3eb407a89090dea204c27283fb0cb62386127889599f610c467f488f903a012c3bdc4eb0a210eae3bd83aa904320743e980210c3a17ec7d68378903b003c14590609027341467082351a691fbe128824d16d11f9e3f38b408f5f1ebc5d087e79672064c59d47af8f461ebc66887df833633ba3d7c1910f5d1f4e025877c8f7f0f8c42447af8332093c6f247a3943206440cd8dec8adb0df40058521038205c4029854f00da15b45f1478985562112319c7890c66188c312800f001614841458291063a0c8c06a84270bb60dec1ed83e10ace075403690628f2325f44b1822713191d3e3a78b4c8f1318cc3118625001e0a2c14880d5084e289a3bfc04b09391d6615588788e9f2d6c0c98b728e6b2d645a6470d822632fa385c8f502e2246a37bc4ed08b51bd647d80e11211197e32f897901ba236a32fc0df01c22332319c6230c4a0a3c148803307c618cc32f842706e1197e025803307c6197c28846d591f617e4866897c8d9b246448688c5204623f232fc4eb09de3eb232dcce919ee10c467646338522003c8c4461390da060443845f9923e018445045d989da03c423045d18b9609dc30844a38a4a003c2514591821214422c7c2830ac30bdc13044a388fa11dc1fb4425893614847c68b030b36108e31e8566882709fc06a43cf872a0d0a1e1c00f01e643d407c437f8a4a003c1fb84e107f10c360c8801722d50c0e0e3801b06050b36010802511f214ec0d44149879e12dc0528659101e1b3209cc01f02fe3f1419e413181963e92094c3d300d9040e00780f513aa2734440897701c2402202ad14902b5012e09485210096131c262810306fe15b402a8dd10096108c081837f0096131402a81cb12460e0c6dc412980aa002c02584c50992040c1bf806f17bd040e02584130205046e18482fd08a20562081c5210096131c25e80550a4a191c081811b1319012e025800f0262012c00780d700aa13341a18db90252148426680551ba2159c2b6821f02924442094c525001e130c1fc84cd009617a402a8dd51b9a10044d1814907062f7a08dcd391b6a0a846a141038a4a1484323904680ab012c292800b0a4201542a3811b0252040c0e4891d03ae04e425e84c5099201ac10e81d5059a2564323829985420a8c6c0413980aa151c094804b039224740a481d6820704a402a85470096132c08181d7123a07348e741298096003c0948055023608d428785050272109414c841d1cdd0a661968a3d1af904e609c81498096003c3ac413980aa072408d82350a8e012c29281d723ce04e449b8549126205241a185e9183a0e0c73741498a8e479c0a48383084a30720a4c54703ae))) (q (q (ReplayFast.packedGroup 6 0x12825e4c001054642d25e3c25522b12b0e0208ac2978b04f421580f8978711345d2c3fb173f0fdc3a4cfad23e6138c25e847d0a210aa615b82270a021d24154471f814a447c38f426f84de038407f412f822a04ba570c02d15c12dce0b291a496d70b2c7d34b6989c60f4c2884aa786621a5236cc6d91e062a9a5b3c47f1e392d6e18a831f03e91e0e01f878296b342141d2904c969b08547d081a4969709fc1308315048102e611080b88f8b093c85745cf8c0e173c3e28532968b035413f88a49683041459ec03307c60dc259dc10507f20fdc06a80d308960b542618241050e42fa452c8a501a9142e127850a96730c7c19182409643064c8b24b15962a34842278e88962b11342288d10961f43f40694aff815e024257ecfad23e61df2575c5bb22452b968638fac95c3085c8d14ac785fa44ea562c7c105ca137406f86df0dfa052a55ec22305020ca2513c68b05ca43ba142c477069a0a122f8c52d226245fa088c11100fa0bac2f84a2185d2137c0a740bd842e02f250cc4e30781263e17d8684911f103c1a1482b8ace47bc2b5482788ee144240ed1c520261872405c01109e213a407948058b7610647f947e38592263a3edc2230a7246323e9c5351f011eee13b86148f13176c317474f81d6056230dc61b0a211c861518e648e3f0b940a640a780ee080c05345d188de174237cc161079601e437c470b87d2135432646f989be3fc237ac291090a3d82366c4c50c6f0f6c2884633890a0a443154629879a164a313c16508e61eb230fc5fb20e918761e891788bf317e46e381cb17b917e60e481c7181d1656815855181be0402205ccf918e10fb67818f29101608ac1f685cd0c6d0fc62c590910aa21eec3e142cd888e2b1a160c40b0a210ab60cd8ae120610a161ea837884af0f648ad419f8032007458a40bf817e13bc0cf420d846a25820cfc0bf009612041ea8510832f1fbc3a740bf84ae012c00782850522083416680bf032e067c3a782ad0a22187c23c87ef01ea1f9a156c0bf033e0834319850707e1067e0cb80bf041a095c319804b051e0a2c1428291064600cc2408feb0a220ab437a831d06460c5c33d859503ee02f40cf887312ba259c49d8573030233cc06e80e1119613b44b0419f8cf607dc0cf82c10bf206040f68c6b046a31e22fcc04b0a421c2c0ea80650ace19c433442c18582366c62d8227007e07b40df881f1dbd0b06292800f030219c427584e512960fec823419f833a36946d8824d19b906760ce81931d8e08d4727419d833a388a0cbc0bf041a18cc025828b050a0c8c18b895712ea065c2408feb0a220b044bf867b03ee24f42b98e231b4a067611a8df0832f0a441428975051602fc166820d04ae18cc025828f04d20c741918317033a00cc2408feb0a220b044bf867b03ee24f40cf81930b2a15cc0cb459586460c5c33d81f7001613cc04b42c186460ab633d85b2833b0a2c05f820d0c66012c007906107e2144205fc535033a0a44142820d0096189c28886f50c3a0b34319828b058202fc0b5c629214e2d1a05fc323041a05ac1488285051618cc12b82cd0c4e0b0405f80c1009614442958269063a21d44ab897512fe067c04382ac8583012c2888525001e0dac2758788833f255c4bf893d041e04443f087e30df21c840cf8171123e074c03280470bf225cc16084b92001067629582cd04ae0a141348323062e1b344ba853512fe083c1e4819d0e3e1f6c2ca81110ae207dc49e46cd82d6083402586270a221874166863305160a1414883230d9a0dac27587d28f2326ec3c891a08fa7012c2888525001e1e2627283fb22711bd600780f109da03d2366c00f017e2d6c3f78b3b02a603c20b5c20d0096189c288861d059a095c319800b051e0a2c1428291006605ac5ad86cd12ae1f4c3f78fa315fa2cea0b5c20d0096189c288878902d518a63f7825516ed05ae12b82851f4605ac14282571f460a4414786130066083402586270a220b34319828b0a6a1b5429085870c5225340c0897e8dab25d40c089428c5318a44ab893d0ae61bd2314c00f030213ac27980f50cbe223c46446138c2621d2166c20d04ae18cc025828f050a0a44010881d0a220b34314887510fa20c41f8853511161e247d186130da91e2600584f301211b562908fa30b0e268c2b9807b18ed18a6106804b103a1444166802104ae18cc142829107e21874275802510821494007800b1f5a03d442780e109ca13cc1fd80910cb63e8c0c089a287e318a41bc84531f590b36191820d004202fc1668257001e002c142829104d20c7418b83f10daa21d443e83c909e6025c43581f702c215c43c486751ef51e26107822705c20adc3d1852b1ea11b56191820d004202fc1f880c1059a13cc156c4eb04ae083c347850709a601cc023863300961494007800b051e0a14134831d06460c5c04b81f70ae219d4272867b0cd20ab41fd86290a561e24413897512f223344be86d5079211b4402482782ca1a3c007800b0af2235c46983c905c23d423c4c2b70586266a1f8c323041a008405f863307e20c8c1068021017e0a443c4882711151e2630e8323041a008405f82cd04ae18cc14282910f12209e0058323062e13cc04b87d78afa07da3c4c525001e25fc2758fad01ea2774070881309ca0fec32d819121890b36010820d04ae18cc025828b050a) (ReplayFast.packedGroup 6 0x3e6c4b082c304d6078a1f5c1e111b60bc432289db041a136431f89e1095a18c420489790cbe0ba413888831026078c16182c912c2032445841e38d16058432b880d10321bf43e8814d03fe01cc0f183ea90271a2c0b08289051a258448482c30cae203440c86fd0fa20534100820700e6251c0a3892a881318fc4f0868b05e20584132818304be0a042f6866f16d607dc1348283121225844a3888305860bac1008faf08111ce613281830bfa2dac2afc9df0b922582106c11505560b3c45841e191b608344bc81e119f9083632289db0c7e278425682f102c2149431882650306097c2fe866f16d607dc13489df12c217944a385c905860bac39c8cf483c30ba4121864513b618fc4f084ad001e14941fd82f102c220a43188a7b041a09140f0855f12c2204c161866f0e7208d42e68fb519ad1ce634586571a5e20640f487d1128e07fc0fb455f8a4a201c05f8289050e180c4ef8883121233840c9804c83c313644f084ad03c23e6c4b041e18b8a278434581610a4a08bc16185e50cae02fc40688190dfa1f440a781ff03c201cc1f5c32916b6251a106c00f0a4a19141fd863f052a33dc6688ced0c0602fc10683eb045e157c2f4420d99a233d4403820c87d708ac39e87391e563b941f591f707fa01946784a7b849e33aa329ccfb04aa379a2edc4810ca508e62e285db0bbe032c4f08961116209ac161823903552806007810901e5274e0058cee917301040b748af81c60a844c547e39f1a4262329c04b22dd16961508ccc8a9f032c07944fb89f6475229ac54d0a9e27ca28cc1e918dd0e0e65a8bb9070632321eec3b10a210f2e25b84b911810dce347868d13dd01962dc865d14f6178c14583dd05a60dcc032821f06520bc42a0865d0b720f2c33986770a3218842d28e528a3316cc289862c873713ac66d42ed80f22882032c5b90a820dcc294865d0a82159c2dc85e30a6a18841b98a6914023b2c53d83dd0a32363429582d30516151c2e2800b1d8e0f6c28884d30796338c1d3806501260bb41cd89c713e6218c4c1895300f606042b98c7680cb019488d43cb89ca191a1cdc6310ca620543ee839b10923f444df439b8c62194c40a87dd1f0a0e6c1078596873722e44ee885b13a6058c1e5839a8b2f0f242cb46538ca61f8c7c288ae8a33188432e85410a32159a500c5b90096445c5004ecb87a61df26c6c5b90cba178c29a86210a820dcc6c685291d8f19742a085671c33012c1ed877a9b1b14d429583730b7219742a085470b8a18c429489031212246448389130792136c1cd8653061e20543ee8596941305840b38a0885db42f4176826099c70bbc81a41ad843606b2608c2fd012d14d632e85351fb12a7e1288f428a6b29ec2dc865d0bc60a2c1ee853505a619cc1944a539912049464d45358b7219742f185410ace0dcc29a8647203e3e1c27285fb1f490e6e234839a93ff04f4215865f01c621d2329c4b30ca50e6e34584b3073514d652983dc86e729ec1ee85b90cba178c145833706e614d44ff4a538632048a4ffc5410c8e139424e850d0a1e12fc31685670cde169e10f85b28a6b29ec1ee82d319c50e6e3aa880f0ca50dce1b985b90cba14d42f143738cba15042b385b90bc61884534833307ba29ec14585a706e60db44ff81d10736280628284bf153d27fe2dc865d0bc615042b38a7b07ba1884169831913fe074a28cc5191eee27fe33c839686e715042b38333066a0f6c1b945a78cba15042b385a703a2073c1cb832509c627fa2d3c65d0a82159c16981d30632084c1d383d50efa048c80f459d897e138428843dd9efa150432e856907ba16e42f185a70b3a29a42cc8621153e12fc288459d94a60cdc7be859d097e12722cecf7d0a8219742b483dd0b72178c53d828b23da0b2c17883290b3a30422d3cf7d0a8219742b483dd0b72178c6c685410cba15a42dc85e314f60a2c2d384e513ff47b433c8e1893fb10d412a89788fcb1f9450089fd00fa27fa529cf7d0a8219742b483dd0b72178c53d828b0a52012c52991ed05e20b2c19485a70b3a36342888619153d36362838d8c94a716e42a08529009616e42a08f7d0cba15a41ee85e314f60a2c27285110c42186452986770b3a08fc1944a5394a616ca72cc4bf09c61272729c511009614a2608cf2d0b652a0e667866f1991013602684731505303e20c80d497e72eb40e58c6497972f2c6088bf3181e2a345ee46098c7618222bbc78303da15dc3924a798b16460448a8a78951700fc0f68a8a9c6716fc1fd4e2386860f5420e4e1f803e334270ec0430156298a6f7c21505e607da571c03f15c5281e0488a070125378619b85bf222d057617c815c9b63036c0ac4d9b866a02241de4d8f8bb6131c2144d8d8ce219d431683230b65360e19b8011066a17622eec2d70bb9360611181a698bf317c0c88b2a9af335b44968b649adb06440c98b9c9acb473c60c45598996156433545dd851617741204d5f87ba14426aec39107161442674d16708b216fc8bd83ad22c233a26a8c4151ffd3536223840f0a211eae3d5906a9a8316ec8bb4cf986860f6c1cf4cef87aa0f8c04844578b6e185c301844508ae1442674c47d20da280e0638a0298e312f42884c538b8245da618c10501e130b60628bfba0b614940114bf9802e3f025fbc4c908512f6682880e70feb1b743fa4bcf89c2)) (q (ReplayFast.packedGroup 6 0x2dc106800f01f233ac29280f70c06003c07c80b7041a0fac6968d0504d6102401085370b5234ac68a842d085e040447d88c5122e21b412281850aa10406217842d004200bc17f824505da23a443581010dce200430885c5046a16ac46542ed848a10bc21685950a66223442f87c70aa21db436f83470dfa0bb22cac245049206142a888310b2a1bfc3fd86110b8a08d443985ab850e2ce40d34595829e46ec03c8871232e21f20c2c24504921b7c37386fd1002053c0a5861103ce0a8411a81851e2a08aa17fc8cd10ea260417f827d0b290fae010826b0a4a03dc30180b7041a003c07c85370b520fac44a45a980960d7c57e4537801e42642518f8c881300842928603016e083400780f919c2334c1f5c24f119a21d44c088fb09ba11b413e85510dbe1bf401782ff919a002c42091bb127a0bec8cb8215012207d2135c52501ee180c05b820d001e03e4005818b03d600cc13582ff19c2334c66c824f130214b44bf8225231a15ec2be893d012e079c61b42ff801e03e410681eb0a4a180c0c98d2d07d60d7c25182ff1a250fae0f5818b0096149457e8b3d1a2645dc17fc4311a4909ae00780f701f202dc025826b15fa144432d84e5213109ae1af84a30cb507ae3f381eb04d508364ff865f10d503de025800f01ee09fc14180f304ca19c41068510828b0bfc6bc81450fce07ae0c887de828b2b2c1b983eb040207a40f5840901be23a446588e50a5a37b4119814488130dcc439888d111614b48bf8ded100608cc3e843eb9192037c43842ff84d60fac06f88e911920bfc47243eb911a222c43882ff8a5a378c0f48da284d71f9c668819919b1083600781e188fa035207bc2f70096003c12f826101e619c42c840b78096003c05b80f901e60bdc14182610ce203dc500851081ef003c05b80f905ee03cc14182610cde03dc17b82610bfa078c4a3800b041a06944848239231a078467782fe84730f8429e420d928e083411c890904d60bfc2d5853c85ff091c0f381ed1259091e12381990336316a135c00b0162023a123cc63032231ca11cc31f128e236c0058521157a088410d89dd109e023c49583db00ee26942b5806d0a9a014c5db420d928e47cc12188db001608340c58221109e023c03b8b270e3a2cb2106c94703c216ac2d4918083c324244ef89dd0a7a14b45ce81e916c506360c6820d18d506360f381ed1be102be00580ae81ef401c05bc8db00961494007852103c2262c135818d0ce219cc337825f12f2180c07b80dd1106121437a8afd0a2202dc1268227115e25842ee80cd0c8e0fdc2438d4b142a351a05bc00b047237c405b81f7128e07b463580af815e023a05bcdf1001602dc0f1808f128e07b4635423991b60374441800b047207dc4a3818103ce07a44849019190508e600580b703c6251c04781e7041b07a464141e3801633bc0fc40f784d60634339825f12f219bc46d81e113160b9407b8cd319ca34040f4894703ee046410a8217043224ac484884f13ba07240e2826d0326157207bc1e113160a840f0898b0a4a0634135867304be180c4bc822712c217744f082bd0d1619bc46d82e502c218c465e824503c622c454184bb03d2251c0fb81ff01ed078e0b082d504820ca406785c503fe27342598a26831b07844c5863104ca25e410689df03c618f411c818d05420faa0c6c63103c208344ef81e30c7a08e44c589e1057a1a2c2ed848704ca25e413588db05ca05842908d0519a6339467d8247197e044c458840905fe1bf43a681ff0386063449589091f0a0b640ea81a70a6e159a204c07303ce251c17d919703ea085c4db8079109d0bfe682826512f2236c0258525001e30ec51089b71e6e274c3be915f19fd08e64c589e1057a09944bc88db0a4a037444186330b8a0bfc11c89cd0bd212cc06486571162205c089915285ff236c1328979049a09444578d5283c709944bc898b11b6276c0f186f308110836132897904d607844c588db05fe083431e89db03c61bce0908ae8841b18141328979131614944f086f312c2179411385c904191bce4f088db04ca25e406e88830c0a262c29280cd0b9a27342f188b10b8e044c5748d6085ff181413581e11316236c204863d0de60bfc2e6870d11610bfe4f086050a4a0bfc4b046f384ca25e44c588db044e25842e688b102260faa2e6c52505aa3f8c120440984ca25e44c588db13b6078c09083eb997a093c666426b91b607844c582e502c2149418b8323063a09a405f89df04d6220c1f5896104fe0a1c4bc865f0c0624242af840905760ae415e88b1125627840e98061022e00cc29e87ae8abf080410789470fae2772204c4730d1a1bca1f5c26b110602fc4ef868d06460c5c46d81e113160b9415b83eb04ca0a042f6866f121207dc4a38201028a14ac296918d13b90fae117826b110602fc4ef81e1131614944bc865f0c06089c0f1863d13c20bfe2f2919884d702fc4ef81e113161494141828912f2180c4b0822703c618f44f085e50b92340c106cdf304aa395a0f1c98b11b6276c0908d63197e09546a241e18c7e27840f081e30e72197c441820d017e0a242af420d83c218fc4f081e30e72197c44185c50c8a003c29283fb0096201c4b085cd0b9227344ef847f08520bfc1b586f483c7236c178864513b6083426c863f13c212b431883eb13be02fc12f897905d2) (q (ReplayFast.packedGroup 6 0x3942053c0210472038c4c0846b04ee029c49e82fb03f207d48cb85710afa085c4ba897f108214b403c881c814f09ec010850903be080405382b505761a2418c918d12fe14b42f881e719610aee29086770652168c1ea8586814f0804175827b0d1a05841e286a50fa21aac40180a722fe21041f2897e84ef0584284831706460c741448fa30d12255c13b893c832f09940a582390a2614247b0831706460c741448fa30d12065c0b080e3127a26044ab827785d609dc48f81711b4e079c6344277878a14840e981d50a8e0e3c2cd856712fe18fc2aa82b712dd065e46688c9032e06046d3819b1c41058e4e980f6829723ec07188c4825f03dc0058cef019a02b407b812f05f607e40fa866f0b0a085410b8ce119ee312411c8d2d032623144818079106d04be09780cd015a052c68282770b4a24fa0a5c12f019a03dc05b85250ce619bc301825f050209a414182390eb207ac462886d11fa23d40c682a1158904be06680ad01ee1494178812f0296058c4a782770c06097c14082830472245c3ac81ea84ef33dc0f38c4882c704bc06680ad02c504be07b82f1019a02b42848185025e149434481f70306180a0c2c00b011e0f6404b414b819a02b40a58163825e07e20a5c0b7029603dc31f80cd015a47cc1e2816307b611ac34684d5136223546908941095a058433782eb03fa3fc403e899e82c702dc235868d029603dc29282f1019a02b48f984ab1a4219bc30181fd04be0a0414182390eb207ac462890317ae23d20a5c64505e218fc05680f7078a02dc46f89e713d6058426e868d08d6052c4d384b70f4a1fec8ba8f9b12c5052e1ed80f6825f19bc69040cd815a03dc1e280b70a4a003c290863101b603e407982f70506098433785fd019a0fec0b1864702963e6c345812f11be279c4b1816109ba11ac8ba82770b92200450e87ad116612cc06589ce825f0f1400584d5095a0614097846b08d20aec67783e30de207e442f86fd2376253a097c161095a135434585030f4a1c2c37d87fb057645d44af80cb113e0b2409742bb895a27544b482c3019604bc45e418591d2232c23582c322ea17243fc416385ee18c431f83d507b609ac1f08163078a0f8c0c2846b13ce23a44cb894f138627bc09085731af506161b9800b012e061446f898d1376278c42a894b134e0b942b980790df232a4258869e830b002c04b818511ae239441a88c90ae601ec650418582c206144c3899f02420b9425586ae830b05840c2893f1282048424b418582c20bac03e8ff118a2122464d414b8a2614241e285250a42191c4f589f71f361a3423585e507b623b40b0804b136212ac38589d70852388c13589c717ae254a066c0f7019a052a0b1c4dd09b6235a0a5c5090efd0336322863d001e03e417b80f3050609842fe80db015a03dc05b83e722f6052c0b181851126230426e88bd08721ddc3fb9175019a227a0c2c00f0a9d058e23580cb1179052e06d83c5030a0aec0b184dd02260b940a586ff0f2e13ec21c416382c60f1447488ed0d1a11ac25d864d09b60f5446b418582c6233c4cb899b09ba1a3423584bb0c9902b600785ed015a03e42c780f2815b17b407b91f3016e14940078265015a42641fb8645030a083421b80cb057a194c6ac88cd12de044c45042bd84a223344b788a1022635c20c2c5ed030a33ac1278cfc856714841e983d70acd0616132800b119a25bc0c28975232e0f6449e8841011e01dc3af4185919a274c3af807d05fd02b62f6826501ee47cc05b800b0a42044408088cd0566061421882bd12ea0d1c048809707be0f94056882b0bf2075c48f4347987e079c17fc079127a210417d9102857b0994005919707b224f404781e7187d061613288cd001633bc1f183d5030a310a159c0f723e602dc4fe84371cfd0616420807912e905ae00f8f8e8223196c0888435086e380a088c16b1d3904061278255112903de080800f01ee03e405b804b0016120c29b8afd0a221df433886790cea09ac04b8185119a25d449e807d18de044465289fd086e32520c2c10301c6235c8d0824d04a22a740b5c4331c0d040e32d88e11a410406025810102060d7457e4111809614443be82fe8207044407b8101030a14ac05b820d001e03e402586310a6e0d1c31e864509ca1444233847d06ce0dbc0818875130225dc4c1896f04fa0af425985c71549040e29285e30cb60fac0b584090566275408189d70bde06442e490791a190ace1f582b30802093c68644099a06093c69a4347816e03dc1068101030a003c07c85370222196c025800b1a422254127897d068e1df48cb84ef21e215ec1de847d06de14f40478fc7050e08840d243eb9a56093c67f43478cb6012c17f851108fa25dc1f48d1685ff25d4466800b0cf219d4135893d012e01f4176c1e9188d09ae00582ec822303dc08081850a5602dc106800f01f2012c292800b017e09ac57e85110efa134c27286790cea0fec32d8d21112a093c46689750fa625fc088893d05db07dc0fc8217012109ae05f800f08fe1884452418580961494338861b0c05040607b800f0096149408080bf030a19c4288861916ce22920c2c0bf1f01040605b80f7041a003c07c85250c0609ac08081a911f6231448b886d05d211ac2f78271168e33dc67081850dbe03fa0c2c4dd0dfa1ddc0a7843b007e079c186410181ee) (ReplayFast.packedGroup 6 0xc7419185710a260f142908631109e216c42f846b020620ec0ea81d30a8e0e5c2b388470c7a215426a84ab02861f8431487cd061e20f47d191970f7e01cc13b4143817e217c2358373078a1eb4313830b10620a0c1468239068e20da081c0bf10be216c18e8571078a012c29081c10206218c33683db0ad5040e2a582c722e61f644078655062217242e38833107e033c425410187ca0bfa057c0a7001602bc070c3d70d9e0336049919c816f014c8e78252815f171405680bf04d20c741918509014e1bac2b891f3078a149400780b70c7a19741fd81d5015e213c42d885f107611ac10580cd0a5a20dc140828d108203d441880e1020503368a68614815f02b418e8323016e19740ea863d014e44f405f83730b8a09a428486eb0ae202bc295853d05020a34143823b019a27744c5892b12f204044b040cd88d618543ff88010fba1b9c8e2897f04de222a057c0ad063a0c8c0ea800f0a4a0fec05f8509014e1bac2b882fd23e603340a1827f05120a1c07a8759060e01cc05741438ae20c7419181d5019a059c05f837304d2029c11b823b08d606ac0a1897f132624c44b385ef056e0b841048f748287033413480bf047611ac1b982bd0bde18443ff88030fba12441f5891d028625621f5c21102ce0fac49082b705c21f421f5c1010a9a0f6c4c242bd8a12003c47d828d228908ee1b9898113de265c499810112d106ae0d5897f132624c44b382270bde05c46d94237863a0c8c0ea828105061d6411b89131262259c4458171004a2d4211bc281063a0c8c0ea80bf04d215c411d81ab12d2265c49982b702e208da0d5c46b0a5a06ac30a423b817e245c486846b09aa059c05f83730ae20f14290823a846f0a0414181670a4202fc1b982690ae20f1411b8917121a11ac26a823b87aa161c4818fa307b601cc13b88fe846f08dc446846d004a08ea11bc46b0a5a1eec0d5d14b238903360b380bf06e609a41e289df13ba262c4958211057203344b0810112f20a0414189090eb2220c2968171004a2d52080c2b90422059c113812d0a021f743a08491039208da066c0bf13be09a413f828712f22424170852d1ea102de05680bf0a4a08f42f240af801e03d4057891711f621b42f780e11a4102be08881eb016e03344c082bd12fd02b628480a70dd615c417e91f300961494007800b0a4218c413081010a56167c17f838f0b8a46748a280f7065202b415a866107b6159c29d823f15d617a424e80cb09fe01ac0578123053606ac42388331076015c6b241ab87d647143ec880f0caa06ac2a488a887d726ac48989310ada259a15dc9731356261415d895a871f167c28985210c5614f405683d5042a161a17fc52107b2092c0438586853714842b589f310c626c414d893685db25d44df898712ba0aee34782a985c20aa2080c0a70202467214dc0530a9a17e4129cc2f08623092125c52107b2440c2c3414385c2050a080c5130c5a040405382fd04c214243758571078a01cc1d880f7034e0ca415a816303be1b3c043825312f2277c48489dd109e09c42af852d057a059c125425386e60a6c1768981138627bc42f84db04a60aea125cf51103a092c3d1425382ce083c13689c3105a0f141d586a505c2092c1298f471a890aee15d8e1502ce083c1368193033236cc30e824924090bb61e2834705fe25d417689be868f09ec420885b0bde14b41078b111c423f6c72842ff87b60bfc4b982ed13550bfe0b384db08d614241e2804b0c6209dc17f863d093a0f9c1a385ef12fe065c4c1434788d6193421c84b70eee27cc3fb917e85ff25f44f182ed8bde0af629682bb9c4237940c8881c85370dcc1e28631122e240c489883708d6136c0b383db11fe065c48c82770c7a243213bc29b095641da0f1c0211039058e1d8800b0a42024c1f2858681ef0ec400580f68203142405382fd1b6103de0f980b1012503361268db30326394205bc0db13fa10dc0808dc31d1a064c47d40af93ba213c4f091c511621f6440781aa815b167c29e836d0349029e05b80f70a2602b406680a7017e02bc132862d1a4208341b686f4828b002c10a81a515fe07d2057c0cd01ee47cc339866f028a02bc0b181e3042f08540fb41e3830a07f20cbc4b70d1e1524886865882c709ac0c2816311ae250c0cb884900ee0bb461c419781321efa0b1c26b030a31041f1814b84ee232403d8834815f03dc06680a70cde17f40a283e102c6078c057819707aa0db40a5812f042e33ac13b8c370326311213bc07d00f220f210bc84912861b5403b8c38832f0f8c07b41638dea0f8c0058cef07aa07e40a58163032e2cfc01289a3109215cc42d41978c261f9461c416399e633740c88b42829707e446288371226240c47a857300f2311a0a2c0a70bfa19bc06680f7016e083437a81e3006202bc010814b07c204bc071893d12fe0f8c1ea884112ea01dc2b9881d18de064c633412f919a23240c083e307aa20d441088d6814f033405680f7016e14940978163014e19cc337860303f2097c140826904fe0a0c11c8759032e037c23681451189065e3ac823910da2234235814587c20512053c163025e033405680f70a2602dc132820d014e0a340188f60814f099411c814b032e008405388cd11d209c423582171192060410085f107c2239210bc27105f607e40fa857d03fe239429685f1049a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc436887b028620c210cc5fb0d11050e02991cf0285056602684ed00962b4c0058a070d7a0132077c2f903ed029e077804d82b20134025851105c211f4053410d801e0aac16782cb01a1029e05382fd0a4a04340ac804d0096144415d8219001e0af430191250bda036c23388a50b8a178c31e8af313ce275425489df09aa0fa416442e1814e0bf4292810d02b2013402585110576086400782bd0c0644942f680db08ce220c23e88a5110217142f1863d110e13541f484a9059310e4203878d0f290af617e84850bfa451210cc00f1f06086215dcac7014d0ace0b3816510610a6e30c88a4843b002c10e8213012508ee005852103e6432211bc4a90e15086608480f482b313cc053410d84320c5c02680a7009613cc288810d02b108660538317001e13cc8a2827f009a012c0f08510842f22044838025109504c632e85e48207040c47f40e99af203a46d281991bc5046618a8ad881c32f940e48c2a80af086402b8922819b148437740b191562124028899e815b270c29689be80d30be410b404d814e012c00582fd015a17b433780e1016217f40348ac7233a449406d80cd009a0e8c1f1809303ee046418f8131027503a65ab8d6d16c903366f783e30199013600583e30476023402640cd801608ea057c52d229d01364e1887d137e240c13d852d009901a605680b10bfa19bc053800b07c601a411c8def015d01a61f180ad0cde029c17e800b00d20464057c3d5019901a6057806907c602c407080ad014e0f6c33782fd00160f541b280e903ee0332074c1a90a4215ac1a1804b0c620c7c7b380e9084e19b2081c9130a9a23c2080cbd10286130447e40e98a4215ac08181ab00ae04040a18836815f0f8c05680b10cde029c17e91f300160f541ba80af04be03a43ac8def0199015e10c8057113101a61f180ad0cde029c17e800b00d201ac08c83d31dfa4672076c1c917c102c600780ed0c7a02c429283fb015a180c2ee823701ad086614d804f04310a6e4198053115102c605380b123390a364208227108902a626b816701520aec36584ab091509be424816705d9094e0fe89bf12fe264c4b38227234104b648988fb11fa23e4347812c816302b407680a70cde02c211bc0bf0a261e241b18d8e8163149430180bf05fa0b7419480b10016403411b811904770f5404942378162002c098c3db00d903b629280a705fa1424007852101da451409891010c8d04c6284804b0a4e003c09840ed815a038433780a7001608dc1ed80ed03ae0f8c035421980ae211a0d5c5350355050e5f78be303222c72076c0a7015a19bc07083db001601bc11b83e3020603b410c883281db002c081806f00ae050c005810300ae01bc6b2800b020601bc49885491831015e0768057107508de17e800b0a420acc2b3856907be046406641018a42159c0eb8101043322640298d64820314842b381d701da04040a1cd65126d0406290856704760402081c5210ace002c03581d7108e22a48f380ed1ac904060eb80ed07960b240818931124204042a484c08207082429a8148820324c444c80ed22a100ae110802a81c302b433780a705fa002c1eb83e5019a08640fb40af85fa002c191825b03ee024c18340ad814e0bf4284800b0dd6040407080a7047602b405f80af13de040c18e83230a12029c3758571028624cc0ea81d30a8e011c0b44143815a02fc05789ef0206029c28486eb0ae202dc1ed89ac816f014c2a68168815f040c0b380ad017e0dcc05382fd0a121bac080831d0646144c1e2804b001e002c05b87e10fba1b4c0a1837d04a601cc1d8828d015e11ac84c84250c7a0754036813b07960af2057c0ad020602dc3f086d30286094c039828d0a12029c375816307620df43ee8167017e0dcc17e8101015e0c74191857123e60f14005826f0536011c0369011038226fc11b84db04ed0a6e1be81670096148441581d30cda0a6c25b82bd8f4e136c49289bf00a64042146c31d06462774808804700a6074c495426f88d611cc23789dd11062734808804700a2014c06581d31131094e8ce80a6828702dc08180ad014e1424375831d064615c40a183db124626ac0ea81d30a8e011c0b4823b80e646720a1c7d9101e029c17e85090dd6040405780ad063a18c41ed81c10096002c29089ab00da15ac33689b10a960b1c1888659115212b47dc89a6816f040c05382fd0a121bac08080af015a0c741918571009602dc4ee84910a8e075433683db125614d44d240b78206029c17e85090dd6040405780ad063a0c8c2b8851308d602dc0a1823b03aa074c2a38397092226aa11dc3db1245050e18e8571078a012c0a1849122e6151c33683db1361050e1ed89aa816f040c05680bf06e6029c17e85090dd60404057831d064615c41e2804b00161484318837d016e08ec0e0820900a6050c036856b102a19b43558535014a12445f7807303ce07d44a6423b86fa0c74191804b046e12442a4854703aa19b449b4237863a0c8c290893113c6108c0ea414386fa012c00585210382014c036856b0cda14d42488be313e6071425b8658816f0df40b391f3078a1494007800b0a42121c26a84ab07f61e9c3b98143038201b42b580b70bf1050e02581430a8e075433681ab9262152449b414389560f14248893103a6011c1c44103815a02fc1b980a705fa14243758101015e) (ReplayFast.packedGroup 6 0x2eb45db8a8d175504660058097023201bc80180ef00ae2eca08cc04b001e002c16782ab02760c5c036880707ca174c2884117849e09346904051809a012c02880ff88ee0f8c3bd40fd849e094467940e9825e1442066d1a1031a250a028c04d08ee0142052c1e9164d0146034804d0096002c074811705b60294028810d043e084c0a381d515a60c92058c1e918b50146026804b15a60142054c0bf0c3d0146005804b009a03a427585110c7e01a404881f901de029416d811700a2011c1b683db01620c5c8d580a8816301342758fb30a7a187c10c80cd023102a61ac836d0a560c8c05f81d50472151c82c825322160562052c0e905b6045c028804700d20134025800b0a4218c4052821b0352069c14081d500420c5c14385470aca2b4c04881470b0e03bc275863f0c7a14441e2835b04a605643c880fd02d202c42b980a91192048449f40b191ae261c090826e814b04b405280e900a201a40a580b101fe00ca0acc83f0f7e0a348d040ff809a012c292800f001613ac31e851107b601ac07f80cb07f1052e026804b15a504b6074811700d20134025800b0a4219dc08681470439043604883b907b9029607482db022e01440238069141220dc4898211014a084c0ea85470cba159408688ff0ae218a40b487dd00e6051c7d18ab105de3dc409640a592260f441088069118a23d403b80a50d961bf431f863d11fa243426c8121212d052663981e919590436074811700d223140288047009a012c0058547021a23d40fc8ad3012104364898837009601dc0b4857315a6240a074c04b025e14441f081488163002c04881f901d202c4123810d164a064c5934149839e014409781d30232012c28883c5008e01a4026800b0c6201ac16c81d503fe0c8c10d821304e608642e682170016023c292853d0bca052c0ac827b029226b44ad852d04ed09ee1b988e513de216c4b389f302c20bac13d80a5058648120a4c5250bca05244b589690a9214b4655414984ee14b442f814913ed09de63f8c63046a32ba0acc93b129a254c41e81491281052e29285e50096052c0ac8ad30161056629e804b15a60562139c00b00a204bc0e9806b05b20754109821f80960134290821d95a6161a10bc8c5106e23d448c88ff122623e403b8149858615240a441d38a420e5c2b3405180a2073e0268477024506762218510825f13ac02641239c320132028c051022e087c19f848d22220b4c29085250c8e003c0ce804c80a30134275805081df052c46b884900ee250a028c1d70a42159c16d81d306460334026804b001e014428890ff015b11ec452405183ae0334290856705b6074c59c821b064607fc18c80691056002c077808f0a8e013402583c50a26048c09d80ad025e01440e78217043a20d441e885b107e058417281ed0d1e09ca10ec069029601340258167043a01dc5698942843b01a4026863111ca232c347838105523fdc4664217843a059c10b88e51192232c34781ed05c609ce13982b71012164a10ec835022620ca10bc11309f9073e467884500ee24fa028c1d70a42159c16d804b02760c6409180ef039e085c5d68c5d0542228c42280511309085e59c821b0646085c123861f0471085e5948b330542158a0e7cc4d16460644625412f918a20dc47a88ff122623e447e889700ee0adc08984b900a24542056c51300d2002c047804d00960d6c569836d0c5e02b44628837120623f444b807902263142056c5210b0e002c034808f009a18f43448601025e094c3c881cf015a02c60a581ed128502b610b80ad01622ed210bc57318a2045444d41cf8a42161c005808f02b2052c650419da2aa035a0acc95d015a06746f1410d848e2cc207fc513020a0d6c22e4069809a11dc03440f7809604ea077c2db223501a6034804d09da012c075c3e30a21029e0758ac681472ebc5d8824f1779024e026804b0a4219740328f7d0ad211d46af406980d20134051815901d60e02034c09300d2028c026815901d6012c29285211f8e04ec87d908e812701a4051804d02b203ac025800f0702455487e406980160134276804b08ee14441ed806d01ee073c1f085210ace151c03582d9008e03bc1b980a302b203ac15983c515a6029c17e863d06520a4c0ad8073012601a42b880ff042e05a44f7888b137e04344d542178566217c4188849108e043623984d704ed03fe42a816913c503f61028211107903de005804d09da012c23b851107b601b403582d915a6046410e81d481df03bc18c804d0a42012c56984ed08ee14441f082190b0e03dc87b40ef817e028c026804b09da11dc28885250bf60bf430f862d06520d6433091bd083217a2051c00b009a13b402584770a220f6c56980a307c214842ee8567059601b408640a3809a056407580db09da012c23b851107b60f841e28ad3014e002c29082c90a8e159c066856b05ae2ce47b88f8903a60c5c13490bf0472011c035815b019e01cc04980ef0ae219bc17080ff01fa1b9435580a310be210441b885b0a5a2e8207fc0ff042d0b86446886d111620c4296910a81ff11c407f86e50fba0b8441b849112250b86012885f10b62124107852d0b2d0b2602684ed009611dc28883db15a6002c164806d05970464453821d843a056a164c04d021b056407582fd009a012c292800f0a422c3c086915521b642ec32342bb83ae)) (q (ReplayFast.packedGroup 6 0x413c3c14277849e0a8c1904273827e2f1a137c1ef15523d747e44253881a2d020d9c01f065a1c4439f800703663cca125c04d0949073e11a81ce8483007c8e5423789da1d3a10fc2a3190108761ef80ba843700fc5774219807e079c8b44217854e15da109c35716a1060e0c18ab083d70a9c50d87290c69055e35e815709e23eb20eace3b0926391a0e9c6db01cd073e0e48bc90c1506ae12781aa81cf10d412880e683870a843c241ad849e064c0d5cf1320e5067e1278160832b00247d68adb140d03360ca80cd18d906560f381ed1bf9027e30b860305ee027a0c6c235029105f602683350b72445a0b4c45922ce401c08284f100a9058600b8a4482b3168429e414d897e40a4250414b89c602dc72c84bf0ff905260cd801702f9050e01d8302825f11a411b4123a10e0192090c0c520cd047620f8fc2823714fc7ea4119865e0472089c0db15d1043610d81a6820700fc5ac410189e6046a07fc0c322c503de14381ac81df13c46cd40e9803e067a070c01f0679032e0638fba819312fc5b440b788fa1b32054c1910329029630b85b70bc60b5c76c40a389d6180a049c1d7043642c2034c3e3005e3c0202bc0411aed01460208d48809b013423b80a900a201a400580a30296015c0918f7d01260f9403680a5236a072c6b240a5918e249403c883a8127012c0744057809a012c3bd814b016e013428480a50cde015c3ac835b0e59015e028800b0296142405280a300e619dc12583db00da19bc03480ef16b602a404980b7009a03241ac91bd01ee015c1558101203618f40d58d65124503260a58509014a19bc051807300d203bc7d1867704c202a40268525001e3e04065845f01e203240a58509014a02a41ed80a300e619dc125806901de2d6c0288093016e015c005806d0556040407091cf118e01e449240e1908e038441d40cb82961424052804d015219bc1ed80cb00a2002c05180730cee092c036806901de3e8c1308b5b012602dc7de8f61057603dc02b8b190556040408181eb004a1cd406e883481970dd484e91bc8193032406585e6814701340258ad3014503862a6885a8147013405180ff09d6029605280b701520144034804d0096144404983db00160384089809681c3012c0fc891b128625044a6854d02b20d6c07580e081ff012c09780b08147048c034804d0096002c05180ff0219028e02580e9015201447be85210016012c1f0866f0b0e19dc7d18b5b220609840368119123e028c09d805682332fcc0e381c9176d0386005806d11ea246c4a0814310790296026804b0a42077c0a580a509d6161c058c3e10a210296026804b0ef6002c03481df0296025c07080a900a2142404983db001602941f1806c814b02c40a68ca106ca0d8c05281e902920ab463a40e183be01a4026804b01c213ac2888ad301df14842c383e501dd03860f680e0816f013427580b681c3079c70840b780960134569811900d203840ef804b0a22061402880b7009a002c07583db01de01b465081210ae624943df8053133d046603480e1009614440548051012602dc02687db02310536058814d124614641c1411983be061402588e512622b4c4df807d029a02c2070c04d09d6014408c80b7015201a4025851101260f8c070415982b23a0c1d28eaa82b3053463240e1830a232448d80e1074203bc630814d8392327a070c83d103e246c0c5800b00da250402980e1029a0d941b181a8829b014c8e78bb717c62fbc60080752226007c3504119816e085408c412d8542410205bc069009a012c00584eb0cee144405b821519de07d205bc04b009a13ac2888521029602b61f08586815302a4034804d09d619dc0568323025902b602680a90cde02dc275800f015a012c2908511029a168c10a821c825b012c0058521025905361c781a6816f013403480b7029a148412080a9062a04bc59c804b001604b20a6c0b7025e2ce40548069009a012c0058521062e04b6569847701d6144404883e1156502de02684eb009a11dc0258ad3015215c402880690016148428880eb078a0f6c67783e10cde15ac2c3867716b63e8c336826120ea02dc09688d5124625cc4d689ab136223fc0b082e9057e152c2aa412d83560f1a05bc8cb123a20fc4b3895d12b601e405b40a9809a46b4026804b15a602a2090c1ed03d22eba08cc2fb03ed02b623a80ac815301a4054811385f609aa066c1e9191902c60588c66815301a4026804b025e04b40548119025e002c0348097009a012c0078113031a313c464893f0242252c0669155093a0f847cb41138232002c034809700a2073c0898159123623244a1893d09be0ba40b082b9054231346258ad7029a09140e1907a82b30a840f48c4c8227209449f81e918f23c3462d40a98232002c034809700a2056405481690226073e62b8c6719720a8411a822b104a3c2a0b4c00b00d2025c028852118ba320c0c68c4f02d2246c46481210392252c640863d0ad1044e0b48113124a06bc4a1411386e6044c49881af1299044e2b9891b1192253c49e82b90416058426f82e904e2089c189857912761c0c438814d0192044c44d4169932624fc2b98986815302a40264159809601340978069025b03bc075c47701d504660058069012e01440268521039e04bc08c856b05e20aac18f82cf00de40cc005806f012e03bc02b8bb11776) (ReplayFast.packedGroup 6 0xcb41d48e5c860742748558636833b03640ce830306f60d5c177844b08820ea61b2831285b70b6c74042ef865e3a2405e8e8301ca3a2c06c847706d6118c740850509c2406c7f582ee86f703640c580bd065a0c147388e6b1b72113c6848df9000609540e48eda86070364196832f16fe0ea45bc419d81b206741818447089e10f401080e5065a10ac1d48e711a120dec1c7850f004b0094250901a8753111c21e8351062742ac28843038042036407280bd065a0cbc7458e5d1d063a24740847706f2143c1c6909d234e0bbe74386650c960b6e30389f8833b03640c5832d065e067472e8e8921560cb41978e5d06ce324c05e80e508560d8c7ce851109c213b42258d11082e0cbc7418e8b000638d412880c520361b643328e870d6e192c01389c900f223ba0cec355065a03642278d091ce2062c215814985ee37e207bc32d059e0cbc19883551cfd036619682cf065e0cc473f8355065a0b3c07b84270662036405e832f1cfe052407b832d059e0d441a6847701ca1dec19682cf0a0a0d0c26583031fca478c7c0414981ca364207bc331065a0b3c06c8e9d1d2a02f474b80e51d3e3a6c8d3864b0c0e27e48ef866481b30cb4167832f066239fc1ab833101b23a540c58b87065a0b3c198832f1cfe114c1a8841b033a0d0c2db84cb0bc617a4302822f0a661f24388814881b302f4072832f066239fc22984430ea60bbc6c0832f066239fc19682cf06a206742218753017a3a5c0728e9f1d36192c06c89f113f2132c33389af05b6153449a40d9865e0cc473f832d059e0d440ce80bd01ca114c221875305de3a5c74f8e9b0c963a545868b090c1a03641a68357083a129c8ee832d066227d44ec89c912da163407b8939080a15343c689b30eaa430c26b89ec81b30cc405e8e9701ca3a7c325822f0b960cbc1988e7f033a1164229832d059e0d5c087841d01b2133c4ec42ef86623a5c74f8e9b0c960cb4167832f1cfe0c74143866712da27e42e589d906a21072072c0e5065a0b3c1898355066203941d48e9d0626382c19682cf05de3a6c74a8e3b06ae142c5c343a987520cc40728e9901ca0cc419682cf06260e5c072833106260ec4705832d059e02f474b858b06ae292c5c343c58006297a1d8c33103d2382a1d4c32b04950e5e1aa8e9481cb1704072839687430e6c03c88610b8e21921cdc8eb0b8e23ba1cbcc53062610f42238511089a113c1968d09065a39c418982ef08560e3c1ad802516f10d761459074833b114c0ce431386260d721c0c3650a210c4e197832d18a63972177c32d065e0e041778e5d082a0c4c31d85431fca17ec1cb431385de0cbc19683131cb90e5e19782ef072e3a046b880bd1d0613ac74286890736162c18c85af1c6a0a844ca439785de0cbc1c0832d1cba16e40268fcf082a13ac31d86431fca29a46a88479018e118a177c381009a0cb4215844f089a0e5c872835505dd0e5e2dc8381089a13ac026832b072e3d5c34443978b720e04226844f009a0cb4195842b062e19dc8be85290c763f9420a82ef9ce234246fc8e6d03d20bba1c0c331065a0b3c1978e7f09d616e4026832b0a5218ec1c08fe523c617ec1aa917c8713281c06090f30632438a1c2c25505ad0e061a8841a867f01347cf4313809a3fea0a0c04d15a104ae2e080e5893242b205ec381065a0cfc1678447017a039420c901b00ca1282072c42b067e0e0419682cf089e34242268e71017a16ec2088663153e38aa05ec33f07020cb4167844f1a121134738838f069a111c23b8547085639bc1c48b7906c20d6c7348feb0a22181c5ec9051094e271407287f30fd603ec36087a90a6614bc0c582790792083c1cb8033065a2ff404c812b00e601f405e89508257137c1968b01160a0014197800307521de43a58d690ee205041c28313025601621cbc32d006635a4055813f19110e261968381067e0b3c2278d09089a39c41c7844708ee10ac01080250a222aac1c44025865a39bc738835907c639a47f5860720a2039443087eb004a29221c4c32d07022ff4010833f059e113c684844d1ce20e3c22384770a220dec0258ad1053e0c241c4438f865a0944715438987020cb402582cf067e2b441a6838901360e0c6444389a2e2210a14fc0c122b60a7c191908c87070cb47158005012a077c185873a870311dc1c0839107161dea0a4c1491b990e061a1833f08ee0d446a68427067e0cc474d838106623a6c1aa8e9506ae2e1c6e6819b0a661f24388818d1c750e0619f835506623a541a886071d3a114c20e43738662305c5c3809b19350cfe19f835d865e0cc473f4347865e0cb420b8e5c867f0cb41978e5d08ee13ac20b8d5d0685039607287f50be50cf62e085111f1a112c1fd431f8b7e45da16cd1f305b10c461988eec85cb035c17280d283633d3c3d981b10e0d0c3e797902c861728ec15382a31aad0c0e4c786850b0e0c6486b42ff8546293a177c25505de420217bc25521d20bbe86985f485db0bb400d8015169d0bb65ed8017162d0b96144810e85c306448b242d986ba14420cbc3cd032d085610a81a682ef05dc78342d7827e079c8ac42d39b5234ec6e6878719a90b3e1988e668597072439342c99f1644bc01a832d1e690b0e3b080e0857f064c36b42bb846a44d215cca3f0e350aa6196871485270b74806428da2e246547d6427b874a))) (q (q (ReplayFast.packedGroup 6 0xe5474b8393170e052c1978e7f004a065448a858b1d323eb41d9851680b7013c02c8395066202e45c38e9507b6009464d85b52322088c705819503ce23da02cc33101722e1c74a8025043a0dcc02d818b00b2162400185310d76009a02dc3310172055a02cc025043a052c05c837310a2013c1a0884d08d221741988c17170e3a5464d8b0d16120cbc73f837d065a0014001818b004e016c35a86b904161afc7ad87c700b214cc25a82c51f5a0e8c408807f0102215c26c82eb022a12543d0879f0fa21e3c307840282970cc419780b91cfe013c012802302960e341ef835506ae3a545c3837302af065441c414b82ae013a05cc04f0172098c62984bf0177139425040b9865e052c0728e8b017a3a0c6b880251926013c1ed8477215202e41b580c516fe3544743864b039a0e4c2658c0b01760c020e6c32f01ca3a2c05e8e831d0e192c288866509da112c477813f1a21052e02782ef0295055e1aa80b882970cac0278fad01db098c20b80c5097e138c7d240b7889e3eb4063844f0682052c1fa404f804a0cb4198832f1cba399c644804f01da0e8c0ab8d09018e2e942e08e731ad2052c1fa80b70766085c73641cb945639c20abc32d1c5600946448df9049a0cb4327832081db0cb4168804f87b60cb41988e67018a0cbc72e844f1a1202f41ce843d089a009464483990b3a132c262875d21720d747378d6902ae0732012c32d065e00940768e5d069a0094196832f01da39741da804f016e031418987fc81db072c0278025065e03b405e80e521523a0c7458ad3099638d406290b9060903b6076836704ad072e1aa80ed804a0f4c05c804f01da0ee40e582570a1a1ff4062804e84af013c01280c904c5072e26282c081db00941e980b9009e03b41da83531606098a076c02507a602e402783410776138c0e5404f866200941978e7f076e3a6419682cf07a60df41a9835706aa0ebc5c38e9507220e4c2668e970b5a305c2c588bb032a162c53c83f104ae013c42e4025804a0cc419682cf065e39fc1aa83db01723eb2012c025082e0b6c01283db01da0d9c1818391062b1444272826286070b6c1ed802504c630b48f540ed865e0c5416d80ed100a3a1a076c315065e3a0401283db06060b6c2e280ed072a0e4418d8369018a0fd41fb8f8d0b7e0ac41428e891fd6181c4cc431b86f2141c3fe800980120e22076c3db062a0b6c012834706d203b458191eb09ce010c7a440ed865e3a0c2e283f3063616fc745864b01d90d1e1ed83790a1a128c1cf80c520b50c5616d8fac862712fc26283f48607009416d80c706560d041fa84bf09ca3e9216dc025065e02f407280c506060b6c220844b089e3a0c74583db0b3a14446a884cb060b3a1c6b8864b054a0ac44ce4303804a0cbc1778e3485b7009416d82ef86aa0d4405c42db804a0d1c05e80c505b60dfc82d902885b742a423b83f90b7e118a012c32d06560cbc72e8e2b23c239c416d80bd089e0e74684804304a200947ac42db865a0b461978fad1cb90a1614282a1054e38e2142cd59054635ca131c4170395076620a85bb07e5073609f82ee839703141fa415d87b60dc205cc47701720de4198832f1cfe0c7c197834121520cc473f8e3501ca3a2c05e815d1d1203b42dd8d5100f6331c063866b1a2235c418a831d05a20944152826312e103b68ed82da81730d0423b835701da111c22780b90a2106560cd8dcc81db065401180bd01d9065623b83930ef50526198832f068e39fa076c3311b9a3a5c74a8e0b182e064c0e681d711e503666a68342806300c461281c71bb500c60e580ec805f3f341a1402584ca208a011c18b01b200c4011802500960cb4182844d089e039473980bd1cd60014001834d02922de40178d69032a1e6c5fe81cb054e1a6c6dc4149865a39c4684838f0a1e0084555915b06120e0a012c32d060a1134738844f1a12111c21e80e5085614441ad8b79071e0092011c4770292076406c840f004602e414242ef87362362142c0d9111e0766177803100860cbc06c828503b202f474180e51d160c0c3328e870c9620bc0628f6286072adc80d42ef850a02f467c41d9888e06761a885108047036420b803101b2031c5fd80d9065e113c60580bd1d060394745845100463a1c6b8864b0396286c39187cb214a154a0a4c0d9017a0cbc0a4836508ee067406d844f0896114458a8e8318161444142836b00f605740e58e810ea63a1c30382db03b224d20cec357033a0bba0a4c03101b2010c1bd8357015611dc0a4846309d22b6a0a4c44b075100c6215803101b20c14226832d089e34241968e7103160522018c0d9082e03640188447089e10f41ab83510a220d0c05cc4cd018a0b9203dc5bb198e132c84e4031833a01ec06c818b01ca02f41978e89050a02e41b58e8102ba008c743803105b6173c14b91cc804716ec84e80232052031c851415d865e02f474180e51d1619243258e870b76331a05cc285065e01ec6058c9316fe02e404d80d901ca02f46a0815c8603026c43242db865e3a1c744836b1fd60b6a142c41701b1067618f80d882bb0cbc7418e8b1d0e192c43291dd0cc901ee06c80e5017a0cb4197819d089a1124228843f1d1639747418c9306063a1c325837b068e0c4c287866513b20d8c14280690602272443283a100f605744aa437b81b21134224843f065e) (ReplayFast.packedGroup 6 0x1a1c3688c10814f029c02c804d0096149405e80df15322bec27786c305fa061428884850159037e02684ef0d010306346823504663dd205ec04d152d02c6007907104c9029e275804d0562029c368893e814f01348b881df00b2013415880b110ee11ec053804b0016025c0c284e90a2102c60268059001e03ec05880f102a2330a05dc1e91d6902c602682b112de003c00580b101ba2b1c46940b1804e02c405e8cd101f6009c11a8cf5017601c205ec0031e0d02ee007822f181d02c621581e9000601342928d3319ba33240208abf0a36342c79581db22ee34a204dc00f0016026c43c40ad8a4a003c5b38603017e0a6a02cc0b100b1026e4c580df11a5016605d809b009e02b402682b100961494007877d017a11f41fc807100b2030449f81e718810166292809b009e003c02580bb0efa11f41fc8071004e0134158824d00b245c4040896e80b3003c05680bd233a009c02c841319bd02ee1ea809a8163026c0268afa815b026c05883d5015902c6277809a815b012c04ec4830a21026e040804d009602ec007800b009a0ac48ce88d3130e0274025809b08f613ac28880b1127e01f40568077194102b6025847b0a22148405640b189d6003c00588d3130e01340fc8fa30afa263c17d8571132617ec8818145132e08e407b88448137045402682b1130e003c29283fb013a467404d80f90506002c46985fd132e02c40fc8b5b15c22ac47f78fa90ae221140ac899301ef23f403c82470a5a2072058c115013a0134158800f0a4a0fec24180710096148449f81e901ee161c33d80b0822b0274007919d0a4a0fec04d858f01f1027605e809c81ef079c65040e5809a012c27384a0817b0134007919d01e645c4078409d809a0ac4025800f001602740408879017a02ec4c640bd809a0ac44c3800f001602f446980e5127e01f424380f712de037462040f7809a003c292917107f50396007800b009a0ac405e88d303be060c4b780dd1982000c0138525008233540969177003e3422060c0270542009c0268f7e817b149400787810d7a0fea04ed19d013701c4026815f004e0ac4007800b01022634469809b013a124c68b82ff19350276653813f1a45026e03880271982293c6284081804e013414c4071809a057c01382b10f9e26341508dac80b3197c126820d1445013e026804b09c61282013c04f009a057c1588d5b004e07544c64027804e0a9c6ad40538006007c3de91f51ab5013e292800f00a60fe41fe8da9116e013a029c04f009a012c250837f07fa22dc6d4404f9c560134292804f004e013415885251ab60a9c4c6917703a9013e8bb815e805f01540794027809a391a012c00307da1ee2011c003159100161ad851080070cb40118e2b065a008c6fc802f000a0cb401180270e760cbc001824f049a39c46848b150049009e19680230c9d009600180c7065a0cbc0118e5d19d245ec8b385d723e60d7c2718c708047014c001c33101ee3734198832d059e0cbc73f835706623a540118099065a0b3c1978e7f005e00940018b870336013c0e081c91d2e02f41a88377004e3de435a8e9f1dca386c6ba404f805e001418781ba80470cc4011832f1cfe013c05e832d059e02047d6404f866203dc74a8e97005e37341e28e0a80470cc419682cf065e39fc64d8357170e008c74b8397066200bc0608dcc80470cc419682cf065e39fc0118357170e326c586802f004a000c2a380bd06aa3a540ca88f71202242c41c809d01360d0c1c383510eea1dc43f0804f23523eb43a480e50782243c39284d309561acc5b98028809f00bc47b8571092215f448a402386620cb4167832f1cfe0094011804f00b21f6a027c04f00e103065718f2f2061013e198832f1cfe0cb41678023009d01c61988e99004a0cbc73f832d059e008c1aa8e9506ae2e1c0c58c9b1b9a0ab47d68e97074646bc0608373068603943918f0f205a07047bc856f00e20b74213866881cb0cc40178025000a06fc0dd81c11ef23a7c06cc2a71ae9030601780030d6244a205ccb61172a064c5a94081876a0094711407783da1462017c077004a0d0c20b83b1005d01de196802f03d237e2017c32d005e39b403b8c8903ce37e203bc32d065e39741988e67076e0d3c8f08fbd01ca111c7388d09071e01da03fc097012a010c11280c106c23e5203bc32d051a1a14178830b12e1016e02690e4805f00bc0a4805a805f014c01783311d32013e0128058805f0d5c01180e5017a0d540298077009e0094198802f069a3a5c74f8e0b170e066448a8901121e24140f385490a9a12ac14e84d703d61de43ce8494805f00941a8802e80ef0cc474a4053882e016a027c04f004a01dc029834f06a20d4c06c405386aa00941a885a70b66088c11283571ba635e447989011072014c60d8043116901de027807700fe0d5405e918080ff3eb48f98a1904c501de166835106a61444207805b804a0d0a027c3550662013c74c40599f5a0ecc711404f8662013c64d81e71c15013e1988e95069e0d441ab80bd00462e1c52b8e97032a37340e488f2804b0cc419780b91cfe00941aa804e804b0cc405c832f1cfe013c1ab804f01720cc474a805900b601fc1c983951d2e062c0a58331004a02e464d832f1cfe013c7d6851700d20e8c1d984f11d3242442c587c310ba239c82480771f2101fe05c8331009e)) (q (ReplayFast.packedGroup 6 0x1d8c51483fd1db235da054c00b003e026c09282c8813b34ec05480031ad235fc6a48d5b049e026c05381251ae2037c117809d022b0454097c1052335045621890688153002c0018d691a76007c6bf8d491ab6093c04d80a7024a0d846bb81930eae08bc7c58035220a330408280d507fa22da053c09b1ab62d246b48d491a7606440538d7d080208d47ef40a79a7635245a481911ab602a40808d69014e16dc04d812504860934660837508b2462c83684850c05029e5a48191014e04060019014814f185c2db809b048609343018cc1085611646b880a71b5e08bc1fe8ed881ef000c2c140a99ad22d2400c809b1afe356c3a18d491692000c2e2824f15da2bc48968f050f6a0adc76a90eb03120b8c05440e5801614a204dca6f01ca35d42df809b07ee0ff40728d5b1aea16fc69d809b100a45dc6be8d69046a17dc07040e59afe34ec04d8d751a9203dc6ad824f020235f408a8d6901ca35dc5288cc114de04147f384171689045669d8d5b1afe352407b824f020235f411a809b1aea0cdc00f8a4303160214537805d19810216001816a80bb002c80381051e463f9c17a80331696098404280d10646017452c411389ce401a080cd750136201207bcb4901ee356c04d8d75100a35f411a816081ef093c6ad40f3846a037a075c0c7082e2cea072c23502c20dac5a440e380063cea06fc0032259029e1a4905705c1026e001809b1ae210ac775409b9aea026c6bb80a71ad2037c1ab80c91ab635f469d8b49031a066c38487b121ba0c7c6bf40df814e35a404d8d771aea10ac227844d018233046bf8d7d1ab6094482887ed0e6e422c69d40c983b242741a980c91f5903062268447087a105403d819c817f000c55740bd80064482058c5bb018e2e7c38240a79ab6026c6ba8d771a76007c6a480a70006064c40280af857635f2056c44f173e0eb204dcd5b1a7635d404d80a706aa35a2053c44f1a92000c04ec01f1f1e330204dcd75013635fc537808a8137026c1b08b49046a067c6a4409b9aea20146be40998016021c7c5408b8b7e2f0a044c44f069d021e0018a36810311648b381690116401a038c0031db9016600187b8809f0da41c0404d80162b32025c6a3030d00ae266805f0275009e2708826801f000c7a7400b8102016402682b100961494007800b014e02c4015867b0cfa021c0b18511004e264c2bd8097158e111415e913e804f013415880b10a4a00ac02580a70cf6016404381630a222d9c4c4846712de24fc17385ed00e6009c007800b0a4216241028587009e26341fc8071049a060447e8099108a022411088d309b2053c05686ff017e0a1c3fd89970ba2256204cc04d056200ac4b78027014e016404385210b12161c29280b1009619ec0b1851116ce003c02783f900e209344c6868f131219f42f6800b0132059c1e88a63025e11144c540878162029c33e867b009a0ac4015896f0ae2016403980270a4a003c2be81f313261a3c04e913f017e0ca415a80af0136021c4228167017a030447e826d0d4a092407283fb00e103060d381a50a56078a05ec04d05620164053809d0b0a261c4c584db0afa264c1e4857100e60eaa057c04d014e0274058867b0a4a00ac33e913f00b2012c005848119de144204ec0a70b0a02c433d80590096002c04e80eb0121027602682b1005625bc05885fb132e09c40538585130e15f44c983c903be19f433d85ed00b201cc013804b001e002c56381010136021c11b80db093e2114159887908ca26340388473208e09240608f44805701348b8802b014e0134158809d15f615ec49f82051325027605880a70cfa00ac02c804d0562002c04e8ac704be025c140857d11fa083c4c9409d809a0ac405880a70cf600ac02c804b001e002c12d80af013603cc677809c815f07fc290893f0b0e080447e8539034d026e0538059009a0ac42be808713260844422402b816217b40538571009a0ac4007800b22e217f44c58997005644ac563887904b6026c2c2857d130e264c1e4914f0a5614b410a88fc813709f40b28ac701b61a3423580b1014e19f433d85ed00b20134158804b127e058c288809b130e08ec26d8329056a128c23e849f1312263403883e9087207943e887988137059456380db0d1a02c42f680a700b20134158857b0112013c4c98845131a0f44097847d131100ae02682b1016217f44cb9171131611ac02c80a70cfa19ec025800f0136097c079802b02c61642015c0b10bda029c2b88059009a0ac400585850afa261c048899300560f2447e917f0a5a453204dc00f0016013415888d3016217f44cb9171131617b4053857100b201cc1348283050221e404d88fd017a0bac49f85850afa261c4c983c9015d02f626e814f0dfe1b8c3e040b1809a0c24013804d0562012c292800f0016234c05e898f05f6141c27584e515fa262c05883c307f625bc08880e3049e348205ec04d0562003c00588d3014e0164013804b127e025c0478185077215ec3be804f23261a144c98467131a25bc18b8319040a1364056811301ba22bc23d8876815b0134158896f127e0bac053857100b201cc013800f0016053c37f87010dc61cc40f88245030223f401581a510ce21e2053c04d015a1a0405680a700b2013400584f30d060bec04b40ad814e016400580ad09e619fc1358096815b029c02c804d0016) (q (ReplayFast.packedGroup 6 0xa840f3826c80eb01d4070803d21121cac38d81e7223a38f455a820f1d4605f475240e186963a0203ac07506aa150419a8247067e00f40ea8ef921121cf40708233a166083c75b40e19c5644bc7214075807a422403a8333046501d601e81d51df2397489780e100ea3a1a05cc1910171053e63e809b194608d40a7839386ae2cba174c5bd029108de5b78b8f0dc22e42119c73d0a82091c7448e350dc23c447438295024507ce0688bf701a907161268220806f006c01b418f8322005c071c00302b102fe12680e2810708dc1d281c903d200fc11b808303e608640ec8233017e071417487d5031e1b142ba855d22510cae01d839281bf037c0ba8100842b00ec19540378076071c01b81e70e361cac0c481b7044e0852041c03f03ce020c0e6427b874a09ec5e2855a83630a840d841e38b7a078a1cbc01502b10e4e00e8158871f01041c44271849e09c20a1c1e902850e0e15083828073006c01c8a4687130a840bb4049809205ce0b98070870f0a8427a81c7070708b40c081b687030104844871b221d0dfe0b9834086f7079c571437783920d021bace37039208dc63d437383d2003a1afc04105420af21aec04102b10d360f482b28697064c10c42c1802e064416091128403064c100434783260ada1a0c2cf15f10cf6063833c86630614395432f849e008a084c2a302ed03fe12880bc8057109c061800b014e0d0c1ed83790a1a042407f8b0f026a00aa196c35501810a766668cc5053a332a08ac5c102290cae00d815882ef02740ac86a702ee06f218dcf09061f061439e41ed83da0a4a184c0c501150c166c486071b2d0c0e0f9809c86030a8c14942fd806a004a177c043018a004a175cff5030d0b8e1ac851083070ccc0c142e1802e056216ec3330b6e0394338863b0836178a16dc1e9061906360c6871101390b565e9820918ad046e08d834285a307248a1809c814b0ccc0c18fe1084e02942ac8a68859b0b3462c42cf8d4e0272166c20917a90b2639982c1830a1c6a15fc193001d0af60f48292836307a41364003800606c215dc0030f550ade001900a856b000c15f4177800605da10cc00304310ace001906e855b000c38a421b8006086a14ec0031ff104b6001812c8017002c7b1429b8016378214cc00314250a5e00187b68527000c773428d8006449a0a1c003028509c6001906484db000c820426b80062bda0b6c00b02d900de001803684d3000c83e425f80161e6a12ec0031571096e0018b0a84af000c57742498006410a123c00b1ee509160018ae68477000c69b423980061d1211bc003148108ce0018ade844b000c51e422380062bd2110c0031da508760018a24842f000c7f4421580063bc2107c0030bfd0836001909e8413002c77742058016445a100c003220907fe005909483e7000c8c241f180163db20f5c003077d0796001908283c7002c7e741d980061a520eac0030d2107360018698834b000c34e419f80061eca0cdc0031dc50656001851a830f000c3da418580063d020c1c00b1dc105ae0058f8a82cf002c82d40138016004a0b1c0031e0905860018f1882b3000c82241578e663b5c793415180160cdc7b984192036190453440cb80160cdc7b986170b7a032c22686030ce618ec7b2825e816f02dc77d407b882a3f4c6a8807b179d053e00190c0829708d40cf40c986a23e5a060c0c10191052600583331ed905160058f22823f000c78640b1889e02c208ec24f01c5045622783ad018e2e7a07dc1930201039e0c880af849e040204dc42700c901d61fe80648053002c79840078006002c69d8d4900ea35dc0148d7d1ab6294466082350326001c1998f23018600d4779801b179a416c15f8c508053352469d80751aee064c01480070136356c1ab80a71ae23304054c433049a1c72053c00b0666041479180c3084e0d0c7e580d505aa00aa03ac075005334ec6a48b49002e00a46608d5b0133000c7c740299a76356c0018b49014e35dc0148d7d0d260632014c00b1a92030c0038b49002e00a419985b7084e0d0c1ed809906f21434241861901fe047458785e3045e416c1ca82971e8a314425281ef1af5029e0018007002e35240c88029015e002c19984271dc20d0c53480a50c12156204ec0030f7900a60148d7f000e352404d8d3b1ab60274660836b1aee28a438d83570eda432c6b8409d9afe35246ad809b0052001c06d8a7306ae35c483f81150e6e437a03ac36b000d012e8c190ca80930e940f7834a8053000c5a48d3b002e35240c8809b1afe001c6ad824f21d61c6c38987190d721b6c7958f410f523c0c86c8f11045e08d46be8427143e2fe40148d7101f60d5406a8d7714e6047c298843501ce082402483d107de136403a871e800f3524053809d1ad234ec0038d71009635f405480f31ab502a6121804b1afa026c6ad824d19823f9c2158f928097026c6ad801f024a051406f822f015235dc0c98f3d009610cc1fe90d1198102a604d8d5b028a037c1178ed907fa02a43b38cc0815329f409281050152034412e825b05ba0a4c19480b3034200ca0a2c09b1ab6007c0928243049a33040828fe7085602a46bb86c906920ff43b280d51e1e08bc59040a99fce10ac092836d1b5e115c1fe8a69099e3f2a003cd691ab6002c001809b015235f400f81251f1600d40408cc115de2a9c003822f1daa) (ReplayFast.packedGroup 6 0x5d602481230243007c00d812082e7010410c416982e60dca091c8b9000d0486715816717e9038e0bb800f033e040411381af1e1e05e2070c1e702d103260c980e28153234415b8b128137314c73f4087866a15040a082471d39012e73f81411d05012602480068047095401140498092031404380490192012c64d8c9d18fa064c06180a91881012e008804b01c2048474a8e990186092c68b8e9d049a026a090c04b024600445488f210326092c50f8f1e81c3012c1d281ef04de2a4488e87171dca2ad2025c011009638f45498a950496064c09f81208193032400f801702320384649839314a5038600f8017036200440ba81ab027e03840e2824b19760a545148a510e36074c75b41c59cda0d5c5c640e181b63a14070824b0e36074c74441ab80223c84548824b03263c7c65d81ab150906c673f8e6706ae2e1a0bac1ef0362093455487191e0608a40ba800e83630afc54841219c8a28d487441199c6a38ac1ab8b6e8193032408c80c303890466008803d030a1cf408c822b049632ec1194119807a06c2064c1d918f9021e02480c50092021c0648c9b023200041c48c7c823331f408c80c3188103260648017003e0484733836b170d04860648017003e0d140088121039607fc12581d501b604fc219824d08c209941838a8683ab2a1478f91190dc1072e0e581231e41072e1d281ef04de077478f813306ee285a091c433049a0b5a090ce2b06d62dba064c011024638ec1348e9d03aa092c74c404b9c822a4c54a83a50095021e0248055010e32241aa8c92810f0154008803d010e00840c882c103ca1c6c06483551c6a3a14875824b1d11032600881cb1c56092c8758e70810f0d2c02a8b7901070d8472e4055824a39fc1188e3a8093021c00b80550106012463e80c9041e328a064c6511009021e043801f010601242e091771911021e043805501060124064833705fa0802064c345188231f4064804104ad032611782350242328a053c4370dd1021e04180490b82021c00f8b2f014e3222043c049066e021c0a240558092032402a41c580820802064c337002600d417040558106012402a801f01922cb48138b2a8193007c0418049066e086c0f68013038a032464580cd057d07b600f85c103d9086e00f85c106c207b68bb8c8680ab020c597808303da324c041804900aa05ac01a8201988232741008c7c83db020c1b08c9283c7093c0bec2a102c5020e024808302fa007c00b85c122ee2de20e6cb7f204e2de20bec17d009200f40e68ee502820dec71f41cb96f20b04736417d807a05f20e2c5c122d9054668e8a291d4503866888a291d01020e0f180490b82020c00f91770395020e0f1804901c20544041822b03da19bc0e241ed825617048ce81ec82a300f40e68ee500ea07140a8821b02820dec79c41c5807a079c515825b1a41038609585c1038a0384002cba5087a111c00241c5807a069437685c100ea087421581c514562c5211bc3370495086e107821b1a3d08761fd8361090e070c68841e3809217040f1801f22ee38aa0f1c04903c608dc15c821c846f01d467e86c700b639020f6d00703da112c02741ed868a401c61882530856090c40d41e383c6007c02481ed06c2032415a8e2e8193105c06441ed83c6007c02485c122ee38a20f1c1e303b101562e0805483b300f40ec8ed5043901561d6844f020a03ac24d805481d7113c80340a7814e03aa0f1c04906c205041ba407582561704206836d0679012603a8049035b00041c441838542047a024cc7d009201d400b8b87035a012403a801f1cce060c15083451546090c1268d1703c609ec74c41ad809238ea0c1c3571cfd05a61bf800e829334640d68d1e813728a47a68a4c809707bc7e487691415012603a809b02d20d1400b80490096150c51582a11546090c12681ed03c62e442de81830292361a0f6c333049634820f1c5431fce30c423b81e30ded012e00b80010542012c11b81ed171908de5518243014e09ec09ec11f1d65012e551824d000207b468e404980ea05a4024804b0a86078c722404b80ea026c0b4801708620e145b78cfd014e390c1b58e3d0326012a024c0750136005c5b780491c8210cc21581e700020e9467e90071fce04f41218f5e80933904000804882d305a400b801f16f2072e1508aa304860934684919d186105a600f8e2a813705a403a81cb066a092c04d41cb803e150c72e81e3073505a603a809b0396005c00f816905d20cfa0e5c017003e0d2c0b4ce2b1cda39745bc8c3502d2342204dc0750706007c0f381cb07360cfc00b801f0586447438c8f0306ae026c11b439b9d1228ac71a4383802e007c0e5834b86aa0dac5bf41cb839638aa19fc377056a3a82161ce81052b39a41ab8b8880eb2a0403a422b86963a8a10ecad51c79086655f8e2a83ab00f40ec83a51f31053e1218bc4824728fc39e872b007a048c1bd82191c7e0e0c15081710455048e210876f147e1cf4395803d03ce020c10c8123029e19bc0dbce41041e3aca0a7c23321963912091c54102460a540db81c102e23ec411585991c8101d610e8c9b029e01d464f8041039242243958a2d18f9053e03a854119260cd4020833f048e31f40a78ca3194a322420086e105861cf203ac07503aa0cd401e90890e560dec71f8ab5041e3aac136c1ff1d59075601e837502fb))))) (q (q (q (ReplayFast.packedGroup 6 0x6a602481a90116069401e81850e7a0884839842b174a016c2dd8eb8834b00f40d286ed04a2070c107848720363ada0d4c01f00b639ca0a8c03d054a0912096c5bf01c9015e04e86a71515012606280491ba636a46cf808b03a6001a024c0491bd2390463e81ef011639140f5805707463ef467e405784aa0a32024c049025a04cc1818c6f194e022c003809d194a0a9402b4133803e005c6848b7900ab015402e412d809204b46378ca707fe3282096c0490606071400f8e6d07fe39ca056ca7717fa006c6dc4049818a012203accd5005233aa024c08b015a17041a2812d01b6113c50183f7000e0ff440280491bd201d46d440498092375c1348d9e8093012470a8e0d0266384a096c12d18de0124630412d815a001c0ea81ab08564264243825d0932126c01e81850e3604fc09681cb05b207e40d4815100ee29c415087a316dd075666a804919d5072e2e083f708fa0d6c3f141519c2239040a88dd2835708840d58e1504a237a2056c3090b8202b40e541d38a2a375a0e5c18304ca07140148dd31b52335408b812d000e07e453a41c59b3e007c6fc41ab8052374c6eb8cd503de09ca0c1cc89003e31820bfc2a1052504b635e8781213103ae2df844d066a47cc7d6812d01c90176063844f066a03ac7f388050e8e01720bace1f19cd006600c8b7d003a2c7a00cc0150032301a0b7c25102f905ae152816081bf093c06f41699a720a4a0abc01b180d04f61518160826708d415d412d89de16041e040ed866e03b2040c00101010156061805481d303a41764123818630c2090c5411f610436143810c81df0f640774119808204b2071c43d0395032e5a9801517c102ee127809b82fa001a038c0291b51015e39f8f10809b0cdc17740298136015c00d801f017601c40148049009a0cdc0658c5301c5032e062804d8036007c065804d14d5026e02b809b0175015e09080290232015a090c02902323a040388e950b8202ec0628bc31d4e09a4003411982ea012408c8121024604cc19b808715860562099c1931a22097c15b8bc0824701c409181751cfd048e0248071024202ec12f8c170076071c53081570e123a643f68123076e093c57241239d3a19bc74c41218232064c05d807114ca0a84020869b02c2072477a813314fd046604c80bb817601c454940f386ba001a071c20917fd015e02b8a468197308c0b38e748177032c05d834700920cdc1048bf4819701c471d407580e2012403a80899c7633f471a80891c8101d605d80710092001c03a8a67024101d602082c880e3032c091802900e2064c03a824d14521c64781822d015f0a84003407586e606aa038c075002e032c0918125002200a4548824d000e0a8461a822d1d461cdc12582c31dd201c203ac0cb0246038c04c8193002229cc05780751e3e092c79040e38196048c01480991521032e05d8123024a00440658017152a038c7228119049639043998a050e35038e0c9843505ed032e05d81930246004454a8d5b00820e040c28e410e36092c8748e44817700a471e409b8326000407140818326000a038d0cb1d4d0156040816a809b093406f4029809a00a4008805500e2026c05d8007054204f461a811f150902ee02d824b1d39026e03880550052078c537407180aa0134014809b000e004409280710542010403a813d04963adc135836b172101c67378e71046a16f412581f11cda39ac0e4809d00e21c44000817e8137015402680290136001c1aa80bb223242ca05dc1831d0d026e127812501e639ba02ac029152601541b5800703aa22e203ac04102d205ba02ac02903a62a4a026c04d00ea00a400881ff00aa02ec04d836b0196031c003831f0105032e00881ff038a29ba04dc075009a00a400881ff0136001a05dc029009a015453780c51b16399a04dc0c50a2a3a6202ac04d00aa0d5404d4055809a01d4014801103fe015406380070176032c0f1808281773a1461a8d1081073ad461a8d20809b00a403a8083002207fc02681d903da07745c880bb056507b6014807501064464859800683b300a403a808306d60136092801103fe39b45188e71009a39ac0cd81871dca3b547b79109049a29ca041c125002207fc04181d906aa06c20ecce6d069a2de2041c12506d6020a03ac02900ea2a4a02ac0551ccd01d60ec807503ab005c5b7407583b2074c0ea807503bb185c1b182dc80eb01d45188b9083b30dac0e9c1d3005107560ea83551c69075601481d5024a00440ff8e6d16f2001c0c88017070107561b581d3824a38aa0e5c44705c506c65bf834d1d0906b600b816e80eb05640c88002805300a40918007009206b42e091770052005c00f8b79009200a400f801b000e048c0d68337041201d45df8bf1186a016c60141ad803606b41998209182d06b600f81ad1c5900a60148c530052048c00381b1009107165c38e9900820b6a0d8c3330016082401a81850e1e1cac39e8c17036238ea014c02902eb2a04003408780860512025c331145900a6091800702ea071402580291cb9012e0918007009600a619a8041041e09a40c280870e562ad454d826d0051012e5bf819100820a84165804a838b05d40918007008206143958a9b06c2012a0bac1751c5506de1a78b151a2e2c1c74e41759582001a091c007024606b40ba41b180820e1a0d7c041057900a67558029036d) (ReplayFast.packedGroup 6 0x37040d58dd3016e36a20d5c1ab066a001c6d48a2b0496375a0b4c391207d049e0b48dcd1b3e36a40e28dd7049e3edc38c87f1024d07160de81aa838717540fd41ab835636a20dec66f017505b60b680ba836f0d9c28841ab9bb2016e01f805a82d302ec0b48237035505a601f8d9f03ce05a4180817f1a8506ae6cf81ab1b5105a60b48db483570cbc6eb41a99bae33540d2c4371f56439a08dc3950235066615182d0831b31043c38c8881bf1bb478180de831704040e391f0830b120c1bc40df9e520a9424981db01be08b200ac01516a1060e11f90b682fb007c00d8c0882af007c0ab41758036005c58c4131847a04c20b9c01b002e2c6a0b5c6391529058e0e4820c80ab027408f86a700aa30720a7c0172111052600f801716f104be1c780068257071c6134127886217d2091c3951fc104760928db8822b0a8c07f404b8082012a080c2a300a903fe16780558076015206dc0c701b503f60f48310802b00545ef40e9841203a207bc337010d038e0f48f1681bf053c09340bb8176374a06dc4511c6502ee05d8da88183031c20b81051f962c3c26683428177367c05bc35f000d02c652d8006813700ec536409980760e5a045c09d0546455a044c20917b9008e011800680f7037c0ac405b83ce0c0202ac1c70379008e1ab80231b52008c0b940498486048a011c005066a01540118231013a0d7435380488047008c6dc40559b3e008e560802300520c2c0b78176804737e40118aa1003e00141188c6f04be2fb40e38a2d04ce1cac117812f2281008e011878719d5012605682a11e9608240c1402386ae001471d8e670046382c6e68005003e00a474f82a502c200141a2823b044606dc64d4023800a3a6471d835f1c150016003805500460014227834f011201246d48e41069a2dba024c005018e022c02d807b01b602646eb8eb70532012204cc09902d6376204cc24f02c203dc1528b92811337a402d807b1c2e367c14c8e1280ab01540024083864e098203fcdd71b9e36a43e28b5080f70454002405b81620016184800480a33a9c5308c1e80330c8c0fb400b818a002a002c0191c8a006467e80050032016c03d802300a20d3c1db84470112008c1a7842b06b20edc12a809d02020bac36e8f3f03161814840853d03be433c03f405180f60064028407b803237a202dcde900b6014611c8e408033008c1f38345010601ec0db807b00a200140118083069e038c1b0835501322aac00c4089931e0e9a041c07b00a2020c003407b8176014670a8ceb000a01442e080c5016e2e92002c00500f6026c1f3857100460d14044409b80f63914002802300f637a41db825500b21fc4572407b800a03f4060807b00460d3c21583e7068a026c0db407b823a0304126807b01fd047600280c100f603f4011834f085609340b080bd05d60a8418240c180f6030207ec00500f60cd42dd820501820cb401183e7068a03f402c8f03036e093c8598abb199d03f603980fc81ff058c05e82a11b3103f612683350132058c05e82a106161aa400e851d0599030667580511c29026e127816105420a7203dc05b000b01ec002816f01fe37a404d8d011c9e395412a810103320d5c5ba409b813608e467e409b9ac6026c72d407b80f6030407f80fd1a62017476640fd81fa04aa07fcc5300090306002807b03d2314c08e80ff199a0a84020829280f7001403d8cbd0292030467a41498542047c668407b800a350481380511aa6389c150811f1b4d0016002807b19ca340465f8041057a0a9c683802919a501ee0028e41000a01ec0a48e4503d20aa4840416f8082001a0a4c2391c6101ee6f48005800a01ec6798d3103c6332203dc00500f633341af8cf680f7047465e817506b90016002807b1b26389405fc2a1049101ee07e807b02560264011807307ce0cd401480bf1b7904ae05e81610542365205fc01d03c6361416a407b82fa353a002c005029208e4028c25102de02f46aa4005817e01ec2e08d531bfe0144150910702c609643f780c5025600120a4ce1501ff30d41ff8d9881d700ec60f40b78256038a04dc2a7057901ee128809a8093348c6748eba804701241aa8023009203ac6528c61193a31bc0c9809d1e7e43a405b8c408047008c024807b063e375a03dc04906aa01ec01180491b9e02dc66a825502020664109402380f6012407580231c8a0d540758ea7016e0cb46908a511d6d008e024835500f6012405b832d0046052467e407b80f603fc0758dd681ff01ec0248185016e37646d480ff19a90616813804880f701ec0248355009203ac72280c11d6e3a9c0c68357172101ee0628049000e06141aa86310bda01ec1538de9023e384a0c2ce1700920c0c19c8345002e0d5c0e641339b7e00745f44049809231f401f82191b51017612680bc8093001c024805d18c2016c6538041021101760d2805d19aa031c0458dd7022a376413b8d9e80bb06941a28007007a04cc0d482a5030a031c058808b00ba0c6c75b405d818e022c0d58e131e121cf40f2805d16bd06ae1878f10830b33ac0c2873d1e223c2458a88051a3d06a60d28133000e00f40d58d230352385c0638235011609c475d41ab822a01d20d4cd2301623ae20d2c1a51b3e06a417f8dd88353016c02441a5818a001c0d280c50351069604582a5007a06ac0c281a5222906ae00f80ff1ce1)) (q (ReplayFast.packedGroup 6 0x5fc6d440158012105c01580c50666000c1048169161e00b4002836b22ee16fc02780c11a8200c456984ed002900c60048417005603141998003041205a4587802d000a0dac8bb85bf009e03046a0826301da139c00ac09503be061c00a8ed500a2045c0c4402b8666000c00480c5041200ac0608417018a001402e850f0a12144c23187fc805700246a0841700060ccc0628209000a16fc1fb87e9085611240a684a10986034c0168acf03ae0ac414285f9141e2f2a005c31d161e04ec14480d68007002420b8003079e0112001c0b7001200ac001800b01520e3477d400b8006002401580b7082e031401880d30152002c02f8efa8007002477d8009008a105c19980030056061c7748037016d000e0a2805f000500de01b800880bb015400280c11df640a4807839e80ab3bec8f58262808b01140054031800a0612015c0b70012350418f836b006200aa028ce431c8a38f40538cfc806f00146a08015082e03141a1836506d20d2421583130629005600a8e80805702dc71f8ead1716052c75740159d0e38d45288d10801f00ec5e04009801e00240b78e3b02123a7a007c009002a003c01b80b102d2029402e80550546027405e80510d4e093405c810100562f02058c333079e048c04383fd00b23c0c79480b11d72391c3568d2280a3067c0b08f0f00a10156052805500bb30841a38ea880ab0a8c02a4037801e002402e81ab006e0424052ce3d068e2fd204cc3471d21017600a8009001e0f3c1fe8007141a329c15a8ea8801f003c0528009002a01741aa8333079e0dac04383fd03621d9c68e834d167d003e1aa801506c605a40db80090666081407281df0cf6170c091836b0132032c518800f03222e42065cc0b1c6a00ec18040a58012005406580a500b900de7238ca7006e3082065c36302d206dc199820501960dac27785990a7e0c941d38147169a070a065c333040a19ec2e140b995ba0d4c0ce40b1a362001a02ec36b00ba2e340a18b18814b0f3c1fe836b00b20654794800702de46c40a78b92812f00fc0ba401b846a006a02ec191000206b200ac05d002a002404b8ea101023ac40848e3e812f025c05284271fc20df40e4819f02c63c3c3d4864901623a52052c1c9033e3c3c052808101f605e416882271c75029675f8e49039e3af204bc0a51fc20df421381c9033e058c78787a90c92025c058c19302f214cc11786050bd5025e04e86a70392025a052c1c90666067c04e83771e1e3cfc35380a51e3605e4040834705a2089c058828509a205ac10440b182fa3212052cea91d4a073c71e409781623aa202ec36b0012005402e80a50172025c0658ec11c96039c5cb40cb8012005402e80a50172025c04e86a7033e3c3c08d80d9146204ac07581ac812f067c78781c9204a2e1c0cf8f0f0392409404b80cb14622ddc07581091751032e5b68b85027a2e0a05cc0b902e63a5c0c38ee921963aba05cc19f1e1e07241bb902516522cdc09e8b3480bb005400480cb066602e4043818b0236392c761805d1a4d046e19980870235062e0cf8f0f0392025c8128b991736073c5b840b9817200c408381ad171505ce71b8c9700b63a4a065c0cb013a1a9c0c7812b963a2e8c0e380b081b317e48128b808197072404e87110d4e40940588b92817300c474b4097833e3c3c1998087039240945bf8639167d00c60cf8f0f03920ddc8128b2e802b008c1aa8009012e05bc00a8173006202e406580d90d35005604b802302de005204bc009012e3a5c0b982cf039202c204bc35500120694213835320ba0d44288816f20ba0d4c011819f013a3c3c3538097025606a204bc1c906ee06ec81281df0316010c1d7809709da3eb20d2c02306aa00240d281a902de04ae354812b057a3aaa0d4c10703520ad4170818a83533934655805b1d8906960cf8f0f004607248128d8683172cc459b8b2901020422095c0591e520d3c003842b03b63ac200ac195002a4222054c0a90256234415b8bb682570d0415a812a8153067c78781c906ee4094054417581c2056204ccc2101322e4a093c4e7024d046e74186391a35041e01f8c9e81cb05a41d3836306ce1df2012c24d19c1002600481751bb100266ec80e5016e002419980c3010e411c012842700560d4c1a88dd102d22c3c288810715ba054c22a856101f100966e68007054e00946d440e586aa046c2138fe1014a03941b383cf06c60e442888dd9031636a46e082a30351062e05b80c3161e041c05d815309d60ee407c832504c1046e05d836b001237646e8811b1b52001c823818b01960d720c5c2a1004b00946ea417d9436313a058ca1b000d00262a3800901623764072802b02eb36a402e8cd481cb376405b8333014a03946ef8dc302ea021c003904702be075c01882a705622ab20baccd71b560a8c0d240e59bae370486584310ed63ca40ed8006816337640728dd5016236a2072cdab1bba0a8c823829680130d5400481871daa008c03f4009816e0ccc2a38add06a60d4420e851102ea3f842db90e101ca13342a283b7160e008c00482e482eb001c0be8dd91b52296c6ea401b8036062a098c5b9026105ce0028e9e81db03b477d409f8b6e027a065c173019500560ba801482fb00146e6413382fa04ca0e2c5410ddd06ae01f87928007030c7e540018002000a093c4e1200d02de6308d9f024e) (ReplayFast.packedGroup 6 0x202c00880a9238600ba013c337066a1184088885312f6080c05082e70e5e1b2a006c1df001a009419980071bf20cdc7058de90f0e0a84020873b009233aa006c335001a0be4077808d09e2051c09483bc803300940068019020a009c055803307462b1c0484033804a0cdc00c810519d60cd47058a2f1c01009e19a8c6f03fa07e4013894500ee3842013ce01074a384200cc335006602ac0fe8025066e31bc05b80b3016a00f400c80110666011c01083710a5600ec013837d00c60344069822f07fa13141cc84290a8e17140c185df0bc20ca416f80451bf23f7c1038053233e015444889fb1186059413c868d058a1d4202ac1f9066e0b1c27c889d117e21a420584f70eb6123a029c8ad09f2272a022c333014900ee0e0806101a2034c11783fd01c9009e01980b5007a0cd4055806903fa009419b8c6f016e02cc00c8011001a01bc0038135026e0ca402288a501aa009c032815f05621f3c4c889bd0542467a013c51109a60ccc19a837118de16c429e8275205e009c01d8055233d00ee0fc833503fa029c4de887f139626844da8927138200ec0b28471058e065a013c337066a07f4199802700a5011628880cf0cf20112029c12700aa04448d089b8808b0cdc0414033807a00641998335001a00cc02281a702ba424a022c019007a00cc3ed805d004a0cdc199800d0a3e011c010853b00ce01ac0368053099207442b384290cba057c0224067806614ec0d0836d003200f43ed805d004a0cdc0088333008e0df426284290732060c19483370666148c010804502be197409085e5038208bc0524045866e01143e789e513d222247ee885880bb00cc012833700220ccc2918335001a011c01080d3114a035402e836d0a76178c0498067236e057c3e789e513d222244e8892f10b2082c1e8808e81270cdc006804700a607140af87cf135227944f4888913a221641e68211011f09f42378fd680bb0434065403d8032009419b80110a460cd4006850d0a26141c1dd8481007a11f401988a501aa11dc1b78007093a178c0d3810d0632471c036802f236e039a01ec0250022147c05980ab00ba02da00cc03d0032023c05b8323004a004428f8093050e00cc02ec47d06de034c8c6805c812700f400881e0807b006404780930079023e18b8011066a00340558ef70162023c2788a1115a64512049c33700220ccc14580c703e5017686a80630ad6017201ec317004a0cdc0088333066a003401e81a3050e0a0403491b92382057406a815b093a10a4029800701e2030409887ce807b009419b80b706460044199833500662cf405a853d0b6200f406880d521aa132403184291efa020e0af87cf017100f618b831d0556001c01283370022148c19a823d04fe024c06981370a22028c2ec803d022222146758155010625ea049c317066e004419985230a3e10a428284bd098e056c323809301cf1f3c06040e5827237dc0818dfc818f0ccc19a828f0522188c3128b3c818331bc675815511c500f60858317002203d40788d8302b50096012801480330c5c00c4025807a031c06080dd004902a605580111466039c8df80f501ca02a413040e7801a054c07340dd81560cdc19a800d020a28cc06e84770dee116c073c80b01210396008810b050203d206cc0d901ba46e48df40dd9fce1d1c80340d9820a004419983351682141c23b802e8183001c0208095032a03041508014819705740364025804a005401ec00702de0a840608194804b00f404a8029000e032c70e81df002a05bc150873b0aae0092065c0290cee02ea01ec0cb01ae02dc04a803c81af00340558ac7011d00f600a833702be001c01e82b10542035c4c8403d866e0ccc01e878b031a31f206bc33706662afc82a40cb83be001c00a816f054206fc39580c1018f00a40de40c1800e0cdc199815f0562264481d824120a902e64b2891102e224ba058c283050228ca054c00d05e60bd404740a7866e0cd40fe840b128902966cf833b1bf101460288158813731f411280b6809707240258014812b00a405b409384fe40da044c0030291020e06e88dc810336dc0148e64803b007c00e407f9b8a00a47484071946237d202fc0810212005202ecc6f013a1a9c7078e1100ee2b8a02ac0070082027455f86a7153637ea029c09300d9007605b801d0111014601f8c92802b00540298da8809f02dc1048be8808b0bc48f64037818e00da01dc493000d00de22885bb013e0fea018c0db22f6114408990f8805b00ec5fe402b866e04b200ac0031c55002e01f8c40801300ec00e84ae8007002403880028013000c00380090052016478190b31bad0026001802902d9000e00480c50006059c00a8009000600ac016917702d23bec1c585bf0016061c76a807e801735041b381b7053e002a016c009006210ac0158005008a061a015c0150012105c0628005005a00ac0b48efb07160614587402b801200c42158d41002a001401540319df60f6c02a402d802a00240018d4106ce0d8c18f829f005a05a4288800b882e0314587800b021e054c22580f901da020a016c00906c600546a0800500aa10ac015c19b030e067c7728ee91e1e0d241428bcb0136036200ac0090006105c06283330412001c0b7802b02d22c3c027802d002a00dc56984ed0061011677483491b8100de003826301da139c018c09503be))) (q (q (ReplayFast.packedGroup 5 0x540098011003200ac04e8abf1e7e06cc0da82ae805700940a0830a8033058408f80190a7e050419b8205005616ec7674019866e0a8c08f829b040a16ec0b08eb680270044012801900be004401280190282004c0bd80971921006601680130282006473b8a39196500660a08013005a00d400c8c55006703840194035995a01147644013805a00ec05d8337002600d40218007008e350401c404780f6055c0ac403b805a004405d800b08a2001c19b8047100a00e601c802909a2047c614805f186500de07b800a805b0cdc01680bb003e0184523402d8022000c05d802900c600b419b8055006e39f40f481191add00de0058063005a02ec01482a3023e03fc01d803701ee301201dc2a3023e063c5bd80e30075018e01680bb0022018c0018b2b019a317c000830c80c702ec029c097002100b6008802d001602ec0148003019a0c2c01886970486093c64780531cf500b6008800301760044014800d001600b4185807b01fe047c60380371809018601a801280bb001419b80471829003e002872100b9002e0058011015e0922005c00b167e00440c78cd480170014688800b1a8201d4494808b1a45002e008800f016e02540058d0f008a30f2007c00d013a003c05684ae8017002c55f401b9d0e006c7454027800a009a02ecdf70642321a017c57f14a90076017801c809f00bc027405b805e037a02ac02f01d1014e017827a809300bc1664047805e0822006c02f0019004e0178012808b016c00a403d84d20052019c223002900be00882ad004200bc126818903d20084017824d000600f40198125008a020410b8d66808b06540018045023a00ca022cf2b005200cc010812507ce00bc011905f000e0fbc21580891ce639b41a7815114a500f60ca802f140a00ce062803280772e9c6a08b7c806700f4019803b071e2a3a01ecda1007700cc01780bf000600cc0178d6b010a34f2019c0151bd500be061802f1a120494544402f800633aa00cc2a5035d005e00b8018804f00546f3402580060042010c015002100661ae8d46802337a40978d9e801b082400c8025066e0cd40068ceb08c20994088897b0022379c1288e068023004431c8a9c802301c46f5400d81ba003406c8337066a0dbc81c919d200d0036012833718de003419a846102220c1c4dc88dd00fa01e44a4885305f602cc0fa400d801a00640828010803300640128007066e19bc0af82b10f9e3da44c8400d800e003400c80250042035c19b866f02be1f3c33e80c08043001c00680190ae2009419b8335008e008423082650222252401780730156009a017c335066e04442308ceb18de04fc18388dc8023) (ReplayFast.packedGroup 4 0x2c0018005002200a40268073066e0004099804b009100060e480150546066405e809d00021a9c0c081b880170854002c04d17be00941958db8800700440018009001600146e3804d17c636ec0178d3e8017002c012804d0012300400f835d17a1002e012801100520024002800b1cf22974749400b822a0052004c009004a0504002800b001e399472f8db700be37da007c00b0012009c0a08005066e007400780190022004c064807e80270a8c02f81611d1d003e002800b00120cdc00e8dc10012009c0a08005001e004408a8098801f00240138141000a003c0098e09003631bc02b829b1c09006e01b8026802700140a0800900260c0c02e8c9880270024002805f1d01003e5f58c1500be3032005c009004e002c0a08005001e004c06d84510536027c05d801b1815004e0048005001e009c0a08013003336746e5813d1b91004e00281410012009c0098e09022a2faa009c009004e05040028215182a04f4609400f8012009c00580250282001419b80131b6e37dc00c8e63049e021c007401980120094002802702821c8400580db08a20a6c04f811f1cc1004e004802700160cdc043800500120cdc00e8009000a0142004c021002600940a080111b7205bc04e8009001602dc19b8a4700aa013c0438031054605845f340138022)) (q (ReplayFast.packedGroup 2 0xc6e0808901e5000e0128003000a37dc637803f157e3672002c003016e0094002801f00a1001605b80810066321a001c021002200346058dc10052045474540018022001404b8011001200140008003012a026c62c4009800600240088095000a002c6408cb7043e041c0bb400b80a6001605b8003804a) (q (ReplayFast.packedGroup 1 0x4003801505a601040028dd88013001c0008015054202dc19a82d30046015407e803d1ba62c1c6eb400580b60162001c00500062d7400b8d9c800b) (ReplayFast.packedGroup 0 0x10812f004a004400180011b99000e6dc8009000602ec7928dd70cde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31764 : (runProg 6 (evenMask 217) (s31764,get4 s31764 0) p31764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1206 32),Z4743,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2144,Z6996,Z2144,Z2144⟩,⟨(R u127 Z3044 127),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z323 u3 3),Z4094,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1444 96),Z5236,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z7123 u89 89),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R (R u127 Z3258 127) u128 128),(R (R Z7770 u37 37) u101 101),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z590,Z4279,Z590,Z590⟩,⟨(R u32 Z1628 32),(R (R Z6537 u37 37) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),(R Z7349 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3464⟩,⟨⟨Z941,Z4502,Z941,Z941⟩,⟨Z1937,Z6851,Z1937,Z1937⟩,⟨(R u127 Z2827 127),(R (R (R Z7467 u37 37) u77 77) u101 101),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3697⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,⟨(R u96 Z1244 96),Z4971,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2179,(R (R Z7015 u37 37) u101 101),Z2179,Z2179⟩,⟨Z3092,(R Z7621 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z374,Z4142,Z374,Z374⟩,⟨(R u21 Z1483 21),Z5298,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7148 u37 37) u101 101),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3325,(R (R Z7803 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z634,Z4326,Z634,Z634⟩,⟨(R u96 Z1650 96),Z6732,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2517 113),(R (R Z7375 u37 37) u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3515⟩,⟨⟨Z1034,Z4592,Z1034,Z1034⟩,⟨(R Z1975 u101 101),Z6872,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2873,(R (R Z7494 u82 82) u83 83),Z2873,Z2873⟩,Z3741⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4002,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5083,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2219,(R (R Z7060 u37 37) u101 101),Z2219,Z2219⟩,⟨Z3139,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3139,Z3139⟩⟩,⟨⟨Z405,Z4182,Z405,Z405⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7299 u37 37) u77 77) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,Z7825,Z3378,Z3378⟩⟩,⟨⟨Z736,Z4386,Z736,Z736⟩,⟨(R u100 Z1749 100),Z6773,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2712 113),(R (R Z7408 u77 77) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3564⟩,⟨⟨Z1095,Z4636,Z1095,Z1095⟩,⟨(R Z2027 u101 101),(R (R Z6924 u37 37) u101 101),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u113 Z2936 113),(R (R (R Z7531 u37 37) u82 82) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3794⟩⟩,⟨⟨⟨Z287,Z4039,Z287,Z287⟩,⟨(R (R Z1408 u83 83) u89 89),Z5146,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2239,(R (R (R Z7087 u37 37) u82 82) u101 101),Z2239,Z2239⟩,⟨Z3191,Z7738,Z3191,Z3191⟩⟩,⟨⟨Z522,Z4235,Z522,Z522⟩,⟨(R u32 Z1573 32),Z6270,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),(R Z7318 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4446,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1854 100),(R Z6811 u83 83),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2775,(R (R Z7441 u77 77) u89 89),Z2775,Z2775⟩,Z3639⟩,⟨⟨(R u21 Z1149 21),Z4686,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z6952 u82 82),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z2991,(R Z7551 u82 82),Z2991,Z2991⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3869,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),Z4768,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2162 u10 10),Z7000,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3055,(R Z7604 u83 83),Z3055,Z3055⟩⟩,⟨⟨Z335,Z4104,Z335,Z335⟩,⟨(R u96 Z1451 96),Z5253,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,(R (R Z7129 u37 37) u101 101),Z2302,Z2302⟩,⟨(R (R u127 Z3262 127) u128 128),(R (R Z7774 u37 37) u101 101),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨(R u74 Z595 74),Z4290,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1633 32),(R (R Z6601 u37 37) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2474 112),(R (R Z7354 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3489⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4526,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u37 37),(R (R Z6857 u37 37) u101 101),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2840,(R Z7478 u77 77),Z2840,Z2840⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3951,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5058,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2183,Z7024,Z2183,Z2183⟩,⟨(R Z3099 u128 128),(R Z7688 u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z379,Z4154,Z379,Z379⟩,⟨Z1489,Z5368,Z1489,Z1489⟩,⟨(R u48 Z2349 48),Z7154,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R (R Z7807 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z671,Z4342,Z671,Z671⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6737 u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7379,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3522⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4604,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1999 u37 37),Z6883,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2882,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z2882,Z2882⟩,Z3760⟩⟩,⟨⟨⟨Z250,Z4018,Z250,Z250⟩,⟨Z1371,Z5104,Z1371,Z1371⟩,⟨Z2227,Z7066,Z2227,Z2227⟩,⟨Z3158,(R Z7712 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z497 74),Z4198,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1535 32),Z5951,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R Z7303 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,Z7839,Z3388,Z3388⟩⟩,⟨⟨Z740,Z4400,Z740,Z740⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z6785 u37 37) u77 77) u101 101),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2748,(R (R (R (R Z7415 u37 37) u77 77) u83 83) u101 101),Z2748,Z2748⟩,Z3591⟩,⟨⟨(R u21 Z1102 21),Z4643,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2038 48),(R Z6936 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z7537 u82 82),Z2959,Z2959⟩,Z3800⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4052,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1413,Z5178,Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R Z7093 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3207 u128 128),(R (R Z7742 u37 37) u101 101),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z544,Z4242,Z544,Z544⟩,⟨(R u32 Z1578 32),Z6290,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2432 112),(R Z7323 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4458,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1859 100),(R Z6816 u83 83),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2782 u114 114),(R (R (R Z7445 u37 37) u77 77) u101 101),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3645⟩,⟨⟨(R u21 Z1161 21),Z4700,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2084,(R Z6958 u82 82),Z2084,Z2084⟩,⟨(R Z2997 u114 114),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1221 32),Z4854,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2168,Z7006,Z2168,Z2168⟩,⟨Z3075,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3075,Z3075⟩⟩,⟨⟨(R Z348 u67 67),Z4116,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1458 96),Z5262,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z7136,Z2311,Z2311⟩,⟨Z3317,Z7786,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4296,Z620,Z620⟩,⟨(R u32 Z1640 32),Z6665,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2480 112),(R (R Z7362 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3496⟩,⟨⟨Z992,Z4536,Z992,Z992⟩,⟨Z1967,(R (R Z6861 u37 37) u101 101),Z1967,Z1967⟩,⟨Z2862,(R Z7483 u77 77),Z2862,Z2862⟩,Z3715⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3974,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1311,Z5064,Z1311,Z1311⟩,⟨Z2203,Z7030,Z2203,Z2203⟩,⟨Z3105,(R Z7695 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z389,Z4166,Z389,Z389⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5603,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z7161,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R Z7811 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z695,Z4354,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),Z7393,(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3540⟩,⟨⟨(R u21 Z1045 21),Z4614,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2013,(R Z6890 u89 89),Z2013,Z2013⟩,⟨(R Z2890 u128 128),(R (R Z7518 u82 82) u89 89),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3764⟩⟩,⟨⟨⟨Z262,Z4027,Z262,Z262⟩,⟨Z1376,Z5133,Z1376,Z1376⟩,⟨Z2231,(R (R (R Z7074 u37 37) u77 77) u101 101),Z2231,Z2231⟩,⟨Z3176,(R Z7721 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4211,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1549 96),(R Z6046 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2399,(R (R Z7307 u82 82) u83 83),Z2399,Z2399⟩,Z3395⟩,⟨⟨Z767,Z4411,Z767,Z767⟩,⟨(R u100 Z1845 100),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7420 u77 77) u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3616⟩,⟨⟨Z1141,Z4656,Z1141,Z1141⟩,⟨(R u48 Z2050 48),(R Z6941 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7541 u37 37) u82 82) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3821⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4066,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z5194,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R Z7100 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3249 127),(R (R Z7746 u37 37) u101 101),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z559 u67 67),Z4254,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2436 112),(R Z7327 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3451⟩,⟨⟨Z894,Z4471,Z894,Z894⟩,⟨(R u100 Z1865 100),(R Z6832 u89 89),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2787,(R (R (R Z7453 u37 37) u77 77) u101 101),Z2787,Z2787⟩,Z3672⟩,⟨⟨Z1173,Z4711,Z1173,Z1173⟩,⟨Z2110,(R Z6982 u89 89),Z2110,Z2110⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7584 u83 83) u89 89),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1236 96),Z4923,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2172 74),(R (R Z7011 u37 37) u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3081,(R Z7614 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,⟨(R u21 Z1477 21),Z5266,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2327,Z7144,Z2327,Z2327⟩,⟨Z3321,(R (R Z7799 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z627,Z4306,Z627,Z627⟩,⟨(R u96 Z1645 96),(R (R Z6723 u37 37) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7371 u37 37) u101 101),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3503⟩,⟨⟨Z999,Z4543,Z999,Z999⟩,⟨(R Z1971 u101 101),Z6866,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2867,(R Z7488 u77 77),Z2867,Z2867⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3987,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1330 u10 10),Z5069,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2212,(R Z7055 u83 83),Z2212,Z2212⟩,⟨(R u127 Z3132 127),(R Z7704 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z400,Z4174,Z400,Z400⟩,⟨(R u32 Z1521 32),Z5733,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),Z7167,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,(R (R Z7816 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z716 74),Z4363,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1712,(R Z6765 u82 82),Z1712,Z1712⟩,⟨(R u100 Z2673 100),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3557⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4628,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2023,Z6897,Z2023,Z2023⟩,⟨(R u113 Z2924 113),(R (R (R Z7523 u37 37) u82 82) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3771⟩⟩,⟨⟨⟨Z269,Z4032,Z269,Z269⟩,⟨Z1385,Z5142,Z1385,Z1385⟩,⟨Z2235,(R Z7081 u77 77),Z2235,Z2235⟩,⟨Z3182,(R Z7731 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4227,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1559 96),Z6150,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z7314 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3427⟩,⟨⟨(R Z773 u77 77),Z4426,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u100 Z1850 100),(R Z6805 u82 82),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2768,(R (R Z7435 u77 77) u89 89),Z2768,Z2768⟩,Z3620⟩,⟨⟨(R Z1145 u85 85),Z4667,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2979,(R (R (R Z7545 u37 37) u82 82) u101 101),Z2979,Z2979⟩,Z3827⟩⟩,⟨⟨⟨Z309,Z4080,Z309,Z309⟩,⟨(R u32 Z1430 32),Z5217,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R Z7104 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3253 127),Z7762,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z564 u67 67),Z4262,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1606 96),(R Z6425 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z7343 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3456⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4490,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u100 Z1869 100),(R (R Z6840 u37 37) u101 101),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u127 Z2815 127),(R (R (R Z7463 u37 37) u77 77) u101 101),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3682⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4723,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2134,(R Z6989 u89 89),Z2134,Z2134⟩,⟨Z3029,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3029,Z3029⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1209 32),Z4751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2157,Z6997,Z2157,Z2157⟩,⟨(R Z3049 u115 115),(R Z7598 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z326 u3 3),Z4098,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),Z5242,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z7124 u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R (R u127 Z3259 127) u128 128),(R (R Z7771 u37 37) u101 101),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨(R Z591 u10 10),Z4282,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1629 32),(R (R Z6538 u37 37) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z7350 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3465⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4506,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1943,Z6854,Z1943,Z1943⟩,⟨(R u127 Z2828 127),(R Z7469 u77 77),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3699⟩⟩,⟨⟨⟨Z152,Z3927,Z152,Z152⟩,⟨(R u96 Z1245 96),Z4996,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2180 74),Z7016,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3093,(R Z7627 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z375,Z4146,Z375,Z375⟩,⟨(R u21 Z1484 21),Z5303,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7149 u37 37) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3326,(R (R Z7804 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨Z638,Z4334,Z638,Z638⟩,⟨(R u96 Z1652 96),(R Z6733 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2518 113),(R (R Z7376 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩,⟨⟨Z1035,Z4594,Z1035,Z1035⟩,⟨Z1977,Z6877,Z1977,Z1977⟩,⟨Z2876,(R (R Z7495 u82 82) u83 83),Z2876,Z2876⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4003,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨Z2223,Z7061,Z2223,Z2223⟩,⟨(R u127 Z3145 127),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4184,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1532 32),Z5879,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),(R Z7300 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3382,Z7826,Z3382,Z3382⟩⟩,⟨⟨Z737,Z4390,Z737,Z737⟩,⟨(R (R Z1763 u66 66) u114 114),Z6775,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2718 113),(R (R Z7410 u77 77) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3566⟩,⟨⟨(R u21 Z1096 21),Z4638,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2029 u101 101),Z6927,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2942 u89 89),(R Z7532 u82 82),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3795⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,⟨(R Z1409 u89 89),Z5160,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2240,(R Z7089 u82 82),Z2240,Z2240⟩,⟨Z3201,Z7739,Z3201,Z3201⟩⟩,⟨⟨Z531,Z4236,Z531,Z531⟩,⟨(R u32 Z1574 32),Z6274,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),(R Z7319 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4450,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1856 100),(R Z6812 u83 83),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2776,(R (R Z7442 u77 77) u89 89),Z2776,Z2776⟩,Z3641⟩,⟨⟨(R u21 Z1151 21),Z4694,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6954 u82 82),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R Z2993 u114 114),(R Z7553 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3870,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1216 32),Z4773,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2164,(R (R Z7001 u37 37) u101 101),Z2164,Z2164⟩,⟨Z3056,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3056,Z3056⟩⟩,⟨⟨Z341,Z4106,Z341,Z341⟩,⟨(R u96 Z1452 96),Z5259,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,Z7131,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7775 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z599,Z4291,Z599,Z599⟩,⟨(R u32 Z1634 32),(R (R Z6602 u37 37) u101 101),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2476 112),Z7358,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3491⟩,⟨⟨Z989,Z4530,Z989,Z989⟩,⟨Z1962,(R (R Z6858 u37 37) u101 101),Z1962,Z1962⟩,⟨Z2841,(R Z7479 u77 77),Z2841,Z2841⟩,Z3706⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5059,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z7027,Z2189,Z2189⟩,⟨(R Z3101 u128 128),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z380,Z4158,Z380,Z380⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5455,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2350 48),Z7158,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,(R (R Z7808 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨Z679,Z4346,Z679,Z679⟩,⟨Z1659,Z6738,Z1659,Z1659⟩,⟨Z2628,Z7381,Z2628,Z2628⟩,Z3524⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4606,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z2001 u37 37),(R Z6886 u77 77),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2885,(R (R Z7515 u82 82) u89 89),Z2885,Z2885⟩,Z3761⟩⟩,⟨⟨⟨Z258,Z4022,Z258,Z258⟩,⟨Z1373,Z5110,Z1373,Z1373⟩,⟨Z2228,(R (R Z7068 u77 77) u82 82),Z2228,Z2228⟩,⟨Z3163,(R Z7713 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z498 74),Z4202,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1546 96),(R Z5977 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R Z7304 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z7847,Z3392,Z3392⟩⟩,⟨⟨Z747,Z4402,Z747,Z747⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6793 u82 82) u83 83),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2749,(R (R Z7416 u77 77) u83 83),Z2749,Z2749⟩,Z3613⟩,⟨⟨(R u21 Z1105 21),Z4644,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2039 48),(R Z6937 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7538 u82 82),Z2962,Z2962⟩,Z3810⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4054,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1414 32),Z5183,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3208 u128 128),(R (R Z7743 u37 37) u101 101),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z545,Z4243,Z545,Z545⟩,⟨(R u32 Z1580 32),(R (R Z6307 u77 77) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R (R Z7324 u37 37) u83 83) u101 101),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3445⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4462,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1860 100),(R Z6829 u89 89),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2783 u114 114),(R Z7446 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3647⟩,⟨⟨(R u21 Z1163 21),Z4702,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6962 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2998 u114 114),(R (R Z7581 u83 83) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3876,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z4904,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2169 74),Z7007,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3077,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3077,Z3077⟩⟩,⟨⟨(R Z349 u67 67),Z4122,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1463,Z5263,Z1463,Z1463⟩,⟨Z2314,(R (R Z7137 u37 37) u101 101),Z2314,Z2314⟩,⟨Z3318,Z7790,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4298,Z621,Z621⟩,⟨(R u32 Z1642 32),Z6713,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),Z7364,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩,⟨⟨Z993,Z4538,Z993,Z993⟩,⟨Z1968,(R (R Z6862 u37 37) u101 101),Z1968,Z1968⟩,⟨Z2864,(R Z7484 u77 77),Z2864,Z2864⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3978,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1312,Z5065,Z1312,Z1312⟩,⟨Z2204,Z7035,Z2204,Z2204⟩,⟨Z3115,(R Z7696 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z391,Z4170,Z391,Z391⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5658,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z7162,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,(R (R Z7812 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R Z697 u10 10),Z4358,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z7394,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3542⟩,⟨⟨(R u21 Z1050 21),Z4615,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2020,(R (R Z6893 u37 37) u101 101),Z2020,Z2020⟩,⟨(R Z2891 u128 128),(R (R Z7520 u82 82) u89 89),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3765⟩⟩,⟨⟨⟨Z263,Z4028,Z263,Z263⟩,⟨Z1378,Z5139,Z1378,Z1378⟩,⟨Z2232,(R Z7075 u77 77),Z2232,Z2232⟩,⟨Z3179,(R Z7726 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4212,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1556 96),(R (R Z6070 u37 37) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R (R Z7309 u82 82) u89 89),Z2401,Z2401⟩,Z3397⟩,⟨⟨Z768,Z4414,Z768,Z768⟩,⟨(R u100 Z1846 100),(R Z6799 u82 82),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7421 u77 77) u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3617⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4658,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2058 112),(R Z6942 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7542 u37 37) u82 82) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3823⟩⟩,⟨⟨⟨Z300,Z4070,Z300,Z300⟩,⟨(R u32 Z1424 32),Z5197,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R Z7101 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3250 127),(R (R Z7747 u37 37) u101 101),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z560 u67 67),Z4255,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1603 96),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7328 u83 83),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3452⟩,⟨⟨Z895,Z4478,Z895,Z895⟩,⟨(R u100 Z1866 100),(R Z6833 u89 89),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2797,(R Z7460 u77 77),Z2797,Z2797⟩,Z3675⟩,⟨⟨Z1184,Z4714,Z1184,Z1184⟩,⟨Z2130,(R Z6983 u89 89),Z2130,Z2130⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7585 u83 83) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1238 96),Z4926,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,(R (R Z7012 u37 37) u101 101),Z2176,Z2176⟩,⟨Z3086,(R Z7616 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z354,Z4134,Z354,Z354⟩,⟨(R u21 Z1480 21),Z5280,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2333,(R (R Z7145 u37 37) u101 101),Z2333,Z2333⟩,⟨Z3322,(R (R Z7800 u37 37) u101 101),Z3322,Z3322⟩⟩,⟨⟨Z628,Z4314,Z628,Z628⟩,⟨(R u96 Z1646 96),Z6724,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7372 u37 37) u101 101),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3505⟩,⟨⟨Z1005,Z4546,Z1005,Z1005⟩,⟨(R Z1972 u101 101),Z6868,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2869,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2869,Z2869⟩,Z3733⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3990,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1333 u10 10),Z5070,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2214,(R Z7057 u89 89),Z2214,Z2214⟩,⟨(R u127 Z3133 127),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z401,Z4175,Z401,Z401⟩,⟨(R u32 Z1522 32),Z5738,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R (R Z7293 u77 77) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3359,(R (R Z7817 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z721 u77 77),Z4370,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z6766 u83 83),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u100 Z2674 100),(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3559⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4630,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z2024 u101 101),Z6898,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u113 Z2927 113),(R Z7526 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3773⟩⟩,⟨⟨⟨Z270,Z4034,Z270,Z270⟩,⟨Z1396,Z5143,Z1396,Z1396⟩,⟨Z2236,(R (R Z7082 u82 82) u83 83),Z2236,Z2236⟩,⟨Z3184,(R Z7732 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨(R u96 Z1560 96),Z6158,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R Z7315 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3428⟩,⟨⟨(R Z774 u77 77),Z4434,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u100 Z1851 100),(R (R Z6807 u83 83) u89 89),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2769,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),Z2769,Z2769⟩,Z3632⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4674,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6949 u82 82),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z2984,(R Z7547 u82 82),Z2984,Z2984⟩,Z3828⟩⟩,⟨⟨⟨Z310,Z4086,Z310,Z310⟩,⟨(R u32 Z1431 32),Z5223,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R Z7119 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3254 127),Z7764,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z565,Z4266,Z565,Z565⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6446 u83 83),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2461 48),(R Z7344 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3458⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4492,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u100 Z1870 100),Z6844,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u127 Z2821 127),(R (R (R Z7464 u37 37) u77 77) u101 101),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3684⟩,⟨⟨(R Z1198 u85 85),Z4724,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2135,(R Z6991 u89 89),Z2135,Z2135⟩,⟨(R u127 Z3031 127),(R Z7592 u83 83),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1210 32),Z4757,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2158 u10 10),Z6998,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3052,(R Z7601 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z328,Z4100,Z328,Z328⟩,⟨(R u96 Z1446 96),Z5247,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R Z7127 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R u127 Z3260 127) u128 128),(R (R Z7772 u37 37) u101 101),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R u74 Z593 74),Z4283,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1631 32),(R (R Z6539 u37 37) u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2472 112),(R Z7351 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3467⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4518,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1945 u37 37),Z6855,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u127 Z2833 127),(R Z7470 u77 77),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3701⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,⟨(R u96 Z1247 96),Z5007,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2181 74),Z7017,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3094,(R Z7628 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z377,Z4147,Z377,Z377⟩,⟨Z1485,Z5304,Z1485,Z1485⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7150 u37 37) u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3327,(R (R Z7805 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨(R Z643 u9 9),Z4338,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),(R Z6734 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2519 113),Z7377,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4598,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1996,Z6878,Z1996,Z1996⟩,⟨Z2878,(R (R Z7497 u82 82) u83 83),Z2878,Z2878⟩,Z3758⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4006,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1362,Z5097,Z1362,Z1362⟩,⟨Z2225,Z7062,Z2225,Z2225⟩,⟨(R u127 Z3147 127),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4190,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1533 32),Z5883,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R Z7301 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,Z7836,Z3384,Z3384⟩⟩,⟨⟨Z738,Z4392,Z738,Z738⟩,⟨Z1765,Z6776,Z1765,Z1765⟩,⟨(R (R Z2731 u85 85) u101 101),(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,Z3572⟩,⟨⟨(R u21 Z1100 21),Z4639,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2030,(R (R Z6932 u77 77) u82 82),Z2030,Z2030⟩,⟨Z2946,(R Z7533 u82 82),Z2946,Z2946⟩,Z3797⟩⟩,⟨⟨⟨Z289,Z4043,Z289,Z289⟩,⟨(R (R Z1410 u83 83) u89 89),Z5167,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2241,(R Z7090 u82 82),Z2241,Z2241⟩,⟨(R Z3205 u128 128),Z7740,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4238,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z6278,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7321 u83 83) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4452,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1857 100),(R Z6814 u83 83),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2780,(R (R Z7443 u77 77) u89 89),Z2780,Z2780⟩,Z3642⟩,⟨⟨(R u21 Z1159 21),Z4696,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2076 112),(R Z6955 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2994 u114 114),(R Z7555 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1218 32),Z4779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2166 74),Z7003,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3066,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3066,Z3066⟩⟩,⟨⟨Z346,Z4110,Z346,Z346⟩,⟨(R u96 Z1456 96),Z5260,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,Z7133,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7776,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z601,Z4294,Z601,Z601⟩,⟨(R u32 Z1636 32),(R (R Z6603 u37 37) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),Z7360,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩,⟨⟨Z990,Z4534,Z990,Z990⟩,⟨Z1963,(R (R Z6859 u37 37) u101 101),Z1963,Z1963⟩,⟨Z2852,(R Z7480 u77 77),Z2852,Z2852⟩,Z3708⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3963,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5060,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2191,Z7028,Z2191,Z2191⟩,⟨(R Z3103 u128 128),(R Z7690 u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z383,Z4160,Z383,Z383⟩,⟨(R (R Z1514 u85 85) u89 89),Z5459,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z7159,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,(R (R Z7809 u37 37) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z680,Z4350,Z680,Z680⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2646,Z7386,Z2646,Z2646⟩,Z3525⟩,⟨⟨(R Z1041 u82 82),Z4610,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2002,(R Z6887 u82 82),Z2002,Z2002⟩,⟨(R Z2887 u128 128),(R (R Z7516 u82 82) u89 89),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3762⟩⟩,⟨⟨⟨Z259,Z4023,Z259,Z259⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨Z2229,(R (R Z7069 u77 77) u83 83),Z2229,Z2229⟩,⟨Z3165,(R Z7718 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u74 Z501 74),Z4206,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1547 96),(R (R Z5998 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R Z7305 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z7851,Z3393,Z3393⟩⟩,⟨⟨Z748,Z4406,Z748,Z748⟩,⟨(R u100 Z1796 100),(R (R Z6795 u82 82) u89 89),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,(R (R Z7418 u77 77) u83 83),Z2750,Z2750⟩,Z3614⟩,⟨⟨Z1114,Z4650,Z1114,Z1114⟩,⟨(R u48 Z2044 48),(R (R (R Z6938 u37 37) u77 77) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R (R Z7539 u37 37) u82 82) u101 101),Z2965,Z2965⟩,Z3813⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4058,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1418 32),Z5184,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),(R Z7097 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3210 u128 128),(R (R Z7744 u37 37) u101 101),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z548,Z4246,Z548,Z548⟩,⟨(R u96 Z1599 96),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R Z7325 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3446⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4463,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1863 100),(R Z6830 u89 89),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2785 u114 114),(R Z7448 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3649⟩,⟨⟨(R u21 Z1164 21),Z4703,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z6963 u37 37) u83 83) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2999,(R (R Z7582 u83 83) u89 89),Z2999,Z2999⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1232 96),Z4910,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2170,Z7008,Z2170,Z2170⟩,⟨Z3078,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3078,Z3078⟩⟩,⟨⟨(R Z351 u67 67),Z4124,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1466,Z5264,Z1466,Z1466⟩,⟨(R Z2317 u37 37),Z7138,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3319,(R (R Z7797 u37 37) u101 101),Z3319,Z3319⟩⟩,⟨⟨Z622,Z4299,Z622,Z622⟩,⟨(R u96 Z1643 96),(R Z6717 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),Z7368,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3500⟩,⟨⟨Z995,Z4539,Z995,Z995⟩,⟨Z1969,Z6863,Z1969,Z1969⟩,⟨Z2865,(R Z7485 u77 77),Z2865,Z2865⟩,Z3718⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,⟨Z1316,Z5067,Z1316,Z1316⟩,⟨Z2205,(R Z7053 u77 77),Z2205,Z2205⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z7697 u37 37) u89 89) u101 101),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z392,Z4171,Z392,Z392⟩,⟨Z1519,Z5720,Z1519,Z1519⟩,⟨(R u48 Z2361 48),Z7163,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3353,(R (R Z7813 u37 37) u101 101),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z714 74),Z4359,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2671 100),Z7395,(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3553⟩,⟨⟨(R u21 Z1056 21),Z4624,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2021,Z6895,Z2021,Z2021⟩,⟨(R Z2892 u128 128),(R (R Z7521 u82 82) u89 89),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3767⟩⟩,⟨⟨⟨Z265,Z4030,Z265,Z265⟩,⟨Z1380,Z5140,Z1380,Z1380⟩,⟨Z2233,(R Z7076 u77 77),Z2233,Z2233⟩,⟨Z3180,(R Z7728 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4218,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1557 96),Z6090,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7312 u37 37) u82 82) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3399⟩,⟨⟨(R Z771 u77 77),Z4415,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u100 Z1847 100),(R Z6800 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2763,(R (R Z7422 u77 77) u83 83),Z2763,Z2763⟩,Z3618⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4662,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6945 u77 77),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z2973,(R (R (R Z7543 u37 37) u82 82) u101 101),Z2973,Z2973⟩,Z3825⟩⟩,⟨⟨⟨Z302,Z4074,Z302,Z302⟩,⟨(R u32 Z1425 32),Z5203,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R Z7102 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3251 127),Z7748,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u67 67),Z4258,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1604 96),(R Z6390 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z7329 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3454⟩,⟨⟨Z897,Z4482,Z897,Z897⟩,⟨(R u100 Z1867 100),(R Z6835 u89 89),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7461 u37 37) u77 77) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3677⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4715,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2131,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2131,Z2131⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7586 u83 83) u89 89),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1241 96),Z4929,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2177 74),(R (R Z7013 u37 37) u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3087,(R Z7617 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z360,Z4136,Z360,Z360⟩,⟨(R u21 Z1481 21),Z5287,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7146 u37 37) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3323,(R (R Z7801 u37 37) u101 101),Z3323,Z3323⟩⟩,⟨⟨Z632,Z4318,Z632,Z632⟩,⟨(R u96 Z1648 96),Z6726,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R (R Z7373 u37 37) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z1014,Z4547,Z1014,Z1014⟩,⟨(R Z1973 u101 101),Z6870,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2870,(R (R Z7492 u82 82) u83 83),Z2870,Z2870⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3994,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u74 Z1349 74),Z5071,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2217,Z7058,Z2217,Z2217⟩,⟨(R u127 Z3134 127),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z403,Z4178,Z403,Z403⟩,⟨(R u32 Z1523 32),Z5743,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R (R Z7294 u77 77) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3373,Z7820,Z3373,Z3373⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z6768 u89 89),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7404 u77 77) u82 82),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3560⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4632,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z2025 u101 101),Z6899,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2930 113),(R Z7527 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3774⟩⟩,⟨⟨⟨Z275,Z4035,Z275,Z275⟩,⟨Z1405,Z5144,Z1405,Z1405⟩,⟨Z2237,(R (R Z7084 u82 82) u89 89),Z2237,Z2237⟩,⟨Z3189,(R (R Z7733 u37 37) u101 101),Z3189,Z3189⟩⟩,⟨⟨Z518,Z4232,Z518,Z518⟩,⟨(R u96 Z1561 96),Z6162,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),(R Z7316 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3430⟩,⟨⟨Z775,Z4438,Z775,Z775⟩,⟨(R u100 Z1852 100),(R Z6809 u83 83),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2770,(R (R Z7437 u77 77) u89 89),Z2770,Z2770⟩,Z3633⟩,⟨⟨(R Z1147 u82 82),Z4678,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u112 Z2070 112),(R Z6950 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R Z7549 u82 82),Z2985,Z2985⟩,Z3829⟩⟩,⟨⟨⟨Z320,Z4090,Z320,Z320⟩,⟨(R u32 Z1432 32),Z5224,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R u127 Z3255 127),Z7765,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4270,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2462 48),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3460⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4494,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1924,Z6846,Z1924,Z1924⟩,⟨(R u127 Z2822 127),(R (R (R Z7465 u37 37) u77 77) u101 101),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3686⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4734,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2136,(R (R Z6993 u37 37) u101 101),Z2136,Z2136⟩,⟨(R u127 Z3032 127),(R Z7593 u83 83),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3868,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1212 32),Z4763,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2159 u10 10),Z6999,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3054,(R Z7603 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,⟨(R u96 Z1450 96),Z5252,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z7128,Z2295,Z2295⟩,⟨(R (R u127 Z3261 127) u128 128),(R (R Z7773 u37 37) u101 101),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨(R u74 Z594 74),Z4286,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1632 32),Z6542,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2473 112),(R Z7352 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3488⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4522,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1947 u37 37),(R (R Z6856 u37 37) u101 101),(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨(R Z2836 u115 115),(R Z7473 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3943,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1255,Z5057,Z1255,Z1255⟩,⟨(R u74 Z2182 74),Z7022,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3098,(R Z7630 u83 83),Z3098,Z3098⟩⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,⟨(R u21 Z1486 21),Z5305,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2348,(R (R Z7151 u37 37) u101 101),Z2348,Z2348⟩,⟨Z3328,(R (R Z7806 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R Z644 u9 9),Z4340,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1655 96),(R Z6735 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2520 113),Z7378,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3521⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4602,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1997,Z6881,Z1997,Z1997⟩,⟨Z2879,(R (R Z7499 u82 82) u83 83),Z2879,Z2879⟩,Z3759⟩⟩,⟨⟨⟨Z247,Z4014,Z247,Z247⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2226,Z7064,Z2226,Z2226⟩,⟨Z3156,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3156,Z3156⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),Z5943,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R Z7302 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,Z7837,Z3385,Z3385⟩⟩,⟨⟨Z739,Z4398,Z739,Z739⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z6777,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2734,(R (R Z7414 u77 77) u83 83),Z2734,Z2734⟩,Z3578⟩,⟨⟨(R u21 Z1101 21),Z4642,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2032 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R Z7534 u82 82),Z2958,Z2958⟩,Z3799⟩⟩,⟨⟨⟨Z293,Z4050,Z293,Z293⟩,⟨(R (R Z1412 u83 83) u89 89),Z5173,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2242,(R Z7091 u82 82),Z2242,Z2242⟩,⟨(R Z3206 u128 128),(R (R Z7741 u37 37) u101 101),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4239,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z6282,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2431 112),(R Z7322 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4454,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1858 100),(R Z6815 u83 83),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2781 u114 114),(R Z7444 u77 77),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3644⟩,⟨⟨(R u21 Z1160 21),Z4698,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2083,(R Z6957 u82 82),Z2083,Z2083⟩,⟨(R Z2996 u114 114),(R (R Z7579 u83 83) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1219 32),Z4802,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2167,Z7004,Z2167,Z2167⟩,⟨Z3067,(R (R (R Z7607 u37 37) u83 83) u101 101),Z3067,Z3067⟩⟩,⟨⟨(R Z347 u67 67),Z4114,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1457 96),Z5261,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z7135,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7785,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z616,Z4295,Z616,Z616⟩,⟨(R u32 Z1639 32),Z6645,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2478 112),Z7361,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩,⟨⟨Z991,Z4535,Z991,Z991⟩,⟨Z1966,(R (R Z6860 u37 37) u101 101),Z1966,Z1966⟩,⟨Z2861,(R Z7482 u77 77),Z2861,Z2861⟩,Z3710⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3967,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨Z2200,Z7029,Z2200,Z2200⟩,⟨(R Z3104 u128 128),(R Z7691 u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,⟨(R (R Z1516 u77 77) u85 85),Z5537,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2352 48),Z7160,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R (R Z7810 u37 37) u101 101),Z3339,Z3339⟩⟩,⟨⟨(R Z694 u10 10),Z4352,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6740 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),Z7392,(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3536⟩,⟨⟨(R u21 Z1044 21),Z4611,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2010,(R Z6888 u83 83),Z2010,Z2010⟩,⟨(R Z2888 u128 128),(R (R Z7517 u82 82) u89 89),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3763⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2230,(R (R Z7071 u77 77) u89 89),Z2230,Z2230⟩,⟨Z3167,(R Z7719 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u74 Z504 74),Z4210,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1548 96),Z6005,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R Z7306 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7852,Z3394,Z3394⟩⟩,⟨⟨Z749,Z4410,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6796 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2754,(R (R Z7419 u77 77) u83 83),Z2754,Z2754⟩,Z3615⟩,⟨⟨Z1137,Z4654,Z1137,Z1137⟩,⟨(R u48 Z2045 48),(R Z6939 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7540 u37 37) u82 82) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3820⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4062,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1419 32),Z5185,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3248 127),(R (R Z7745 u37 37) u101 101),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨(R u96 Z1600 96),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7326 u83 83),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3447⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4470,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1864 100),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2786 u114 114),(R Z7452 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3651⟩,⟨⟨Z1167,Z4710,Z1167,Z1167⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6966 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3009,(R (R Z7583 u83 83) u89 89),Z3009,Z3009⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1235 96),Z4916,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2171 74),(R (R Z7009 u37 37) u101 101),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3080,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3080,Z3080⟩⟩,⟨⟨(R Z352 u67 67),Z4126,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1476,Z5265,Z1476,Z1476⟩,⟨(R Z2319 u37 37),Z7140,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3320,(R (R Z7798 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z626,Z4302,Z626,Z626⟩,⟨(R u96 Z1644 96),Z6721,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R (R Z7370 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3501⟩,⟨⟨Z997,Z4542,Z997,Z997⟩,⟨Z1970,Z6864,Z1970,Z1970⟩,⟨Z2866,(R Z7487 u77 77),Z2866,Z2866⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3986,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,Z5068,Z1329,Z1329⟩,⟨Z2209,(R Z7054 u82 82),Z2209,Z2209⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7700 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z398,Z4172,Z398,Z398⟩,⟨(R u32 Z1520 32),Z5727,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z7166,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3355,(R (R Z7815 u37 37) u101 101),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z715 74),Z4362,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2672,(R (R (R Z7398 u77 77) u82 82) u83 83),Z2672,Z2672⟩,Z3555⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4626,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2022,Z6896,Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R Z7522 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3769⟩⟩,⟨⟨⟨Z267,Z4031,Z267,Z267⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨Z2234,(R Z7078 u77 77),Z2234,Z2234⟩,⟨Z3181,(R Z7730 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4222,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1558 96),(R Z6111 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R Z7313 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3424⟩,⟨⟨(R Z772 u77 77),Z4422,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u100 Z1848 100),(R Z6802 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2764,(R (R Z7434 u77 77) u89 89),Z2764,Z2764⟩,Z3619⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4666,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z6946 u82 82) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,(R (R (R Z7544 u37 37) u82 82) u101 101),Z2978,Z2978⟩,Z3826⟩⟩,⟨⟨⟨Z308,Z4078,Z308,Z308⟩,⟨(R u32 Z1426 32),Z5211,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z7103 u83 83),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨(R u127 Z3252 127),Z7758,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z563 u67 67),Z4259,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2457 48),(R Z7330 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3455⟩,⟨⟨Z900,Z4486,Z900,Z900⟩,⟨(R u100 Z1868 100),(R Z6837 u89 89),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z7462 u37 37) u77 77) u101 101),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z3680⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4722,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2133,(R Z6987 u89 89),Z2133,Z2133⟩,⟨(R u127 Z3026 127),(R Z7588 u83 83),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1242 96),Z4932,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2178 74),(R (R Z7014 u37 37) u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3088,(R Z7619 u83 83),Z3088,Z3088⟩⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,⟨Z1482,Z5293,Z1482,Z1482⟩,⟨(R Z2344 u77 77),(R (R Z7147 u37 37) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3324,(R (R Z7802 u37 37) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z633,Z4322,Z633,Z633⟩,⟨(R u96 Z1649 96),Z6729,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2516 113),(R (R Z7374 u37 37) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3510⟩,⟨⟨Z1015,Z4590,Z1015,Z1015⟩,⟨(R Z1974 u101 101),Z6871,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2872,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z2872,Z2872⟩,Z3737⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3998,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1352 74),Z5077,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2218,Z7059,Z2218,Z2218⟩,⟨(R u127 Z3135 127),(R (R (R Z7707 u37 37) u89 89) u101 101),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z404,Z4180,Z404,Z404⟩,⟨(R u32 Z1530 32),Z5744,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,Z7822,Z3375,Z3375⟩⟩,⟨⟨Z735,Z4378,Z735,Z735⟩,⟨(R Z1737 u50 50),(R (R Z6771 u37 37) u101 101),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2708 113),(R (R Z7406 u77 77) u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3561⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4634,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z2026 u101 101),Z6922,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u113 Z2933 113),(R Z7530 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3793⟩⟩,⟨⟨⟨Z282,Z4038,Z282,Z282⟩,⟨(R (R Z1407 u83 83) u89 89),Z5145,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2238,(R Z7085 u82 82),Z2238,Z2238⟩,⟨Z3190,Z7735,Z3190,Z3190⟩⟩,⟨⟨Z519,Z4234,Z519,Z519⟩,⟨Z1572,Z6166,Z1572,Z1572⟩,⟨(R u48 Z2410 48),(R Z7317 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3432⟩,⟨⟨Z777,Z4442,Z777,Z777⟩,⟨(R u100 Z1853 100),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2774,(R (R Z7439 u77 77) u89 89),Z2774,Z2774⟩,Z3637⟩,⟨⟨Z1148,Z4682,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7550 u82 82),Z2988,Z2988⟩,Z3830⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4092,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1440 96),Z5230,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z7122 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3256 127),(R (R Z7769 u37 37) u101 101),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4278,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1627 32),(R Z6529 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R Z7346 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3463⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4498,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1936,(R (R Z6848 u37 37) u101 101),Z1936,Z1936⟩,⟨Z2823,(R (R (R Z7466 u37 37) u77 77) u101 101),Z2823,Z2823⟩,Z3688⟩,⟨⟨Z1201,Z4737,Z1201,Z1201⟩,⟨Z2141,Z6995,Z2141,Z2141⟩,⟨(R u127 Z3037 127),(R Z7595 u83 83),(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31764 ok31764)
