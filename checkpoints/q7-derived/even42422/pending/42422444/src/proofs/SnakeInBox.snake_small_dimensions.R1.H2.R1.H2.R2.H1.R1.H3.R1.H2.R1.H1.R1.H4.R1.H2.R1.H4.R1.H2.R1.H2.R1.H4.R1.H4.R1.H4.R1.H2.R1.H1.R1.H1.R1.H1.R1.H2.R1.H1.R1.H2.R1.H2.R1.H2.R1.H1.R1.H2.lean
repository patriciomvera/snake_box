import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29795 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 702640709056036880) (lf 286731) (lf 286731)) (node (lf 8560081976655523119240) (lf 8855401021365870575662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328519692063694858) (lf 141298250907684) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9298262528114529304756) (lf 9224480049914646020200) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95118293082253) (lf 1135019264605519907) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856851) (lf 9372080998813587701818) (lf 12550856851) (lf 12550856851)) (node (lf 134155184308437) (lf 9127690248) (lf 134155184308437) (lf 134155184308437)) (lf 68727329235005)) (node (node (lf 1237015) (lf 7379517368183718068248) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9298239996915272777818) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 137448483930126) (lf 8523604055) (lf 8523604055)) (lf 3424537)) (node (node (lf 1319065) (lf 7895990182247599030312) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 1157552657113350158) (lf 1515681) (lf 1515681)) (node (lf 9150666052579048063176) (lf 9003056025554968707094) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162451))) (node (node (node (lf 10134610055) (lf 981868287690563608) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 8855392017465150701620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989769868) (lf 1157562554328760358) (lf 990906280989769868) (lf 990906280989769868)) (lf 135805189939383)) (node (node (lf 43432789811215) (lf 1144031961552699427) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9372062992111659581512) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101206) (lf 8559928838321111941132) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1153061708849987774)) (node (node (lf 118208171532435) (lf 9372062965723380514840) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107771) (lf 1157503178686709768) (lf 8389107771) (lf 8389107771)) (node (lf 106390194915959185433296928) (lf 738672804676943892) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227943)) (node (node (lf 810742502202318980) (lf 9371783751342576058408) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125358017413252) (lf 141303619682324) (lf 125358017413252) (lf 125358017413252)) (node (lf 68727060930605) (lf 135251071254566) (lf 68727060930605) (lf 68727060930605)) (lf 3195235))) (node (node (node (lf 110510650499207) (lf 1144006672784883747) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702671) (lf 9150512902146787754038) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378728646) (lf 1157559260223012968) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905641238745)) (node (node (lf 783713206245908614) (lf 7379472327789397770256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16577405111) (lf 9372081008709192351820) (lf 16577405111) (lf 16577405111)) (node (lf 14564270233) (lf 8560036924712169029644) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 9372026939125384740892) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091037) (lf 1107974028146950152) (lf 16980091037) (lf 16980091037)) (node (lf 876579) (lf 1107975676205760532) (lf 876579) (lf 876579)) (lf 3391797)) (node (node (lf 127005875298439) (lf 9371909852132142661672) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023044231) (lf 1107974029086474262) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584194665) (lf 137454523727976) (lf 7584194665) (lf 7584194665)) (lf 3244399))) (node (node (node (lf 7379454317793767399558) (lf 1144013269854748707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702701) (lf 8043699252721969889338) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 78074452492296) (lf 14027432137) (lf 14027432137)) (lf 69827243499579)) (node (node (lf 79724190736521) (lf 7526974227183351070744) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 9371909876321398472788) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 1125977980355641358) (lf 8389369941) (lf 8389369941)) (lf 3195149)) (node (node (lf 10551816850933027094542) (lf 9371783745845017919518) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819226783) (lf 1098966829160628236) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 108861718052886) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 89464347826477860678565896) (lf 9372026947921477763116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906183) (lf 2105452) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727597867093) (lf 9002902910864219226148) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 819734300642795536) (lf 1204359) (lf 1204359)) (node (lf 12550791341) (lf 9371927869829187059758) (lf 12550791341) (lf 12550791341)) (node (lf 14631403723) (lf 1125990077601628196) (lf 14631403723) (lf 14631403723)) (lf 69827109511223)) (node (node (lf 112711552966797) (lf 981897974504865827) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266796671122) (lf 9150512912042392404040) (lf 102266796671122) (lf 102266796671122)) (node (lf 7986667591) (lf 6125057697579801018376) (lf 7986667591) (lf 7986667591)) (lf 9445872513900345000124)) (node (node (lf 47832447049751) (lf 9371765728147973521432) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414197357364871227) (lf 9372081016405773746266) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14967070935) (lf 9076536752677232869390) (lf 14967070935) (lf 14967070935)) (lf 3440925)) (node (node (lf 1351717) (lf 9297942731852075089960) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 1157562552718147598) (lf 2105505) (lf 2105505)) (node (lf 9150666052579047833768) (lf 108862657576996) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293523))) (node (node (node (lf 13355901063) (lf 1134992876326117404) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 9298239976024551850036) (lf 11611185293) (lf 11611185293)) (node (lf 52232104534087) (lf 108862456561734) (lf 52232104534087) (lf 52232104534087)) (lf 9150697582724241866934)) (node (node (lf 43433863536651) (lf 1144034160575987747) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 8855392030659290234956) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 1125976880844013580) (lf 8120901719) (lf 8120901719)) (lf 1056889)) (node (node (lf 7896026202252887867526) (lf 8043492070646436053020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 10805641224) (lf 4094009373) (lf 4094009373)) (node (lf 2105567) (lf 82470620020756) (lf 2105567) (lf 2105567)) (lf 3375401)) (node (node (lf 1026919682631049348) (lf 9371846801737359360040) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179225630408775) (lf 17248206870) (lf 179225630408775) (lf 179225630408775)) (node (lf 13429788193594314407980) (lf 13288439878) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342691))) (node (node (node (lf 110510650499205) (lf 1080958476085461027) (lf 110510650499205) (lf 110510650499205)) (node (lf 855780697969049742) (lf 8043744286519220420662) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 134151224066156) (lf 5436465169) (lf 5436465169)) (lf 9445854497302812229816)) (node (node (lf 927837191354310790) (lf 9371765723749927010320) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819292311) (lf 9298122896727891165262) (lf 12819292311) (lf 12819292311)) (node (lf 6376087627) (lf 9224416948942327840780) (lf 6376087627) (lf 6376087627)) (lf 3350935)) (node (node (lf 51129237020685) (lf 7895963155152276619294) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 141296639574028) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1125991174495322132) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 1035927981128999046) (lf 9371927866530652176424) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035945575462789254) (lf 11006910500) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 111225898279994892218925104) (lf 135256305746036) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3441009))) (node (node (node (lf 5033287691) (lf 1116992771199516707) (lf 5033287691) (lf 5033287691)) (node (lf 11879686313) (lf 9298086856935755857978) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 675614712372822024) (lf 14027399313) (lf 14027399313)) (lf 13946297033705294348346)) (node (node (lf 7674566190327676371080) (lf 6420178589958019465240) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 9372081013107238862932) (lf 3825541145) (lf 3825541145)) (node (lf 14832853205) (lf 8559964868217642598414) (lf 14832853205) (lf 14832853205)) (lf 3408145)) (node (node (lf 86441664369572614550765582) (lf 9371864810638310735902) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499761) (lf 1157562552583929868) (lf 499761) (lf 499761)) (node (lf 66528037642313) (lf 134150485868566) (lf 66528037642313) (lf 66528037642313)) (lf 3293511)) (node (node (lf 128104447402149) (lf 9150404811357684154414) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143177) (lf 17248993398) (lf 15638143177) (lf 15638143177)) (node (lf 1675407239156768852) (lf 1098968476817391652) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506553)))) (node (node (node (node (lf 1122437) (lf 954842291477176336) (lf 1122437) (lf 1122437)) (node (lf 1523884) (lf 9298276001523035996206) (lf 1523884) (lf 1523884)) (node (lf 59928551710733) (lf 1157536166049300518) (lf 59928551710733) (lf 59928551710733)) (lf 1684415537923153974)) (node (node (lf 918828892453732493) (lf 981901273039798307) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133053390700690) (lf 8855401035659521736776) (lf 133053390700690) (lf 133053390700690)) (node (lf 65426780905495) (lf 9002920909869565952008) (lf 65426780905495) (lf 65426780905495)) (lf 8523833463)) (node (node (lf 87421443301523) (lf 9298077831044803428376) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564859) (lf 9372081032898448162936) (lf 1564859) (lf 1564859)) (node (lf 14967038159) (lf 9076707889463073259534) (lf 14967038159) (lf 14967038159)) (lf 3490079)) (node (node (lf 1315079681447600162) (lf 7600878305864728363048) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 13758963845) (lf 1056788) (lf 13758963845) (lf 13758963845)) (node (lf 7315742795) (lf 134151425392676) (lf 7315742795) (lf 7315742795)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 954849988058570782) (lf 22541666230281) (lf 22541666230281)) (node (lf 846773498580074636) (lf 9297996782744185028662) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 1157560357452955718) (lf 6375989319) (lf 6375989319)) (lf 66528440393833)) (node (node (lf 96216999387271) (lf 1144050653250650147) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638307581975) (lf 8855419052257054507084) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 91268860657676) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 13745439023113) (lf 7896026204447548293148) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 891801246032773128) (lf 12685107373) (lf 12685107373)) (node (lf 2105565) (lf 13556596756) (lf 2105565) (lf 2105565)) (lf 3375405)) (node (node (lf 1324083581899038754) (lf 7896134297435675148328) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 127007486189767) (lf 891801246972297238) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523751503) (lf 127556905664586) (lf 8523751503) (lf 8523751503)) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 981880382318559267) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719377) (lf 8855419040162426601526) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1157560360539963508) (lf 7583965257) (lf 7583965257)) (lf 69827377979499)) (node (node (lf 44531361898509) (lf 9371864802941729341456) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388695) (lf 9298140911126400680014) (lf 16577388695) (lf 16577388695)) (node (lf 138003676356811) (lf 9224479999337111142412) (lf 138003676356811) (lf 138003676356811)) (lf 3514795)) (node (node (lf 103364831715468) (lf 7379517371482252951582) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341855) (lf 17248124940) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1044946171204288532) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 57727112241189) (lf 9298275998224501112872) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 17248600134) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011328954544) (lf 7453232293481722200100) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3277173))) (node (node (node (lf 42332338626571) (lf 963872580610506787) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174686377) (lf 9298122885732774887482) (lf 16174686377) (lf 16174686377)) (node (lf 22683533396) (lf 1125974681820758024) (lf 22683533396) (lf 22683533396)) (lf 1144052860663513274)) (node (node (lf 1237139) (lf 9371657641756916432920) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 9371927891819419615318) (lf 12416639145) (lf 12416639145)) (node (lf 14832804045) (lf 90169483231246) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 999903581619609742) (lf 8855419026968287068190) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 17248141326) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098120) (lf 7305649325995941199894) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3195211)) (node (node (lf 128104447402121) (lf 9298077843139431333934) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 747687708901818404) (lf 1663051) (lf 1663051)) (node (lf 139104664576213) (lf 9224416963235979001894) (lf 139104664576213) (lf 139104664576213)) (lf 3244411)))) (node (node (node (node (lf 9597689991) (lf 1116971880478433296) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 9371765743541136310324) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 141298385125414) (lf 114912724082829) (lf 114912724082829)) (lf 136905775440055)) (node (node (lf 17043571204107) (lf 981902372551442467) (lf 17043571204107) (lf 17043571204107)) (node (lf 11363464596172608667668) (lf 8855419050058031251528) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122609976533143) (lf 5534662810227242549260) (lf 122609976533143) (lf 122609976533143)) (lf 140204578889919)) (node (node (lf 118208171548823) (lf 8855392002071987912728) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 141303619682337) (lf 1548349) (lf 1548349)) (node (lf 14966972575) (lf 1125977980356362254) (lf 14966972575) (lf 14966972575)) (lf 3309861)) (node (node (lf 99517145063557) (lf 9371765736944066543656) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295867525) (lf 141300800765972) (lf 14295867525) (lf 14295867525)) (node (lf 68727060930667) (lf 111061815083046) (lf 68727060930667) (lf 68727060930667)) (lf 3490145))) (node (node (node (lf 1188972293469110281) (lf 1144001175226703902) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3154436111) (lf 9371846809433940754486) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 1157559258209747018) (lf 114912858267791) (lf 114912858267791)) (lf 113643749955257345633878072)) (node (node (lf 96217938911367) (lf 7600770206279531741200) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544570728486) (lf 9298239989218691383372) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564368585) (lf 9396125708) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 119307280507017) (lf 9371864809538799108124) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 1157552656710696968) (lf 12685058205) (lf 12685058205)) (node (lf 1777825) (lf 16509747220) (lf 1777825) (lf 1777825)) (lf 3408175)) (node (node (lf 96218610196615) (lf 8043744278822639026216) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007083520135) (lf 1157552657650221078) (lf 127007083520135) (lf 127007083520135)) (node (lf 1648386740367212622) (lf 137452510462026) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3309933))) (node (node (node (lf 6198790635083801870468) (lf 963869282075574307) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703085) (lf 9372062982216054931510) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 6124949611188743929864) (lf 14027448525) (lf 14027448525)) (lf 68727732002875)) (node (node (lf 82209907356971112272592904) (lf 9372026932528314974224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 9372026966613175435342) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051466) (lf 909805195020632078) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3211529)) (node (node (lf 1302559) (lf 9371765731446508404766) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 891801246301208588) (lf 17114325179) (lf 17114325179)) (node (lf 16577798375) (lf 1126034055449444372) (lf 16577798375) (lf 16577798375)) (lf 3473729)) (node (node (lf 89462576903014139050622984) (lf 7527172396562072010796) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564270279) (lf 17248632906) (lf 14564270279) (lf 14564270279)) (node (lf 16846348531) (lf 9076545771971115532324) (lf 16846348531) (lf 16846348531)) (lf 3277175))) (node (node (node (lf 42334217707533) (lf 1144016568389681187) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953269) (lf 9371927876426256826426) (lf 16308953269) (lf 16308953269)) (node (lf 7852433429) (lf 91268592222216) (lf 7852433429) (lf 7852433429)) (lf 2072701)) (node (node (lf 46732801187861) (lf 7895963151853741735960) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 9298276023513268551766) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 127552879132686) (lf 14832738461) (lf 14832738461)) (lf 3211543)) (node (node (lf 270361) (lf 9372026940224896368670) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 1157516373229092878) (lf 1548465) (lf 1548465)) (node (lf 136904835915977) (lf 9224110709665224228886) (lf 136904835915977) (lf 136904835915977)) (lf 3391821)) (node (node (lf 128105521160357) (lf 8855364992568851546158) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829174300683) (lf 1157536165915082788) (lf 58829174300683) (lf 58829174300683)) (node (lf 9298276040563618513108) (lf 1098987168515063878) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3473789))))) (node (node (node (node (node (lf 17314365450) (lf 711647908310794256) (lf 17314365450) (lf 17314365450)) (node (lf 8560118005452542083208) (lf 9150548926545760272430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410416455883) (lf 1157559255659610148) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298276040562678857908) (lf 1126035154961088620) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 112710479126669) (lf 1144026463994478627) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308986039) (lf 9298077857433082495048) (lf 16308986039) (lf 16308986039)) (node (lf 1761367) (lf 134149546344456) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 30238650343447) (lf 7896026202248525037592) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 9372026973210245202010) (lf 1531963) (lf 1531963)) (node (lf 6376054815) (lf 6125057700878335901710) (lf 6376054815) (lf 6376054815)) (lf 3473689)) (node (node (lf 1319057) (lf 8043564134837543878696) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 141296774512654) (lf 2105529) (lf 2105529)) (node (lf 9150666052579048063144) (lf 1098960780235997206) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195219))) (node (node (node (lf 11208351879) (lf 1134990677302861848) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 9371909858729212428340) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1157536168196784198) (lf 1695823) (lf 1695823)) (lf 9372063017957968363734)) (node (node (lf 43433863553039) (lf 1080983764853276707) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9372081006510169096264) (lf 12685058213) (lf 12685058213)) (node (lf 1108004270018969750) (lf 9076437672385918910476) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2105473)) (node (node (lf 6715326495144419672198) (lf 9372080980121890029592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 141296371138568) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 747680004065902612) (lf 1827037) (lf 1827037)) (lf 3260711)) (node (node (lf 1026919682631073957) (lf 7600959370658021179432) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125358554284164) (lf 141303753916436) (lf 125358554284164) (lf 125358554284164)) (node (lf 62129722466349) (lf 137450094542886) (lf 62129722466349) (lf 62129722466349)) (lf 3228003))) (node (node (node (lf 92919001325703) (lf 918828887084204067) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226791) (lf 9371873831031705026614) (lf 12819226791) (lf 12819226791)) (node (lf 8191291231262545068174) (lf 1108013062487457896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641238713)) (node (node (lf 927828394321764486) (lf 7895990169053459496976) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107859607) (lf 8043744299713359953998) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 9076545758776975998988) (lf 16711884953) (lf 16711884953)) (lf 3293443)) (node (node (lf 972878685320454280) (lf 9372080982320913285148) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341815) (lf 1157560353292206088) (lf 4228341815) (lf 4228341815)) (node (lf 23757406242) (lf 909818389160312852) (lf 23757406242) (lf 23757406242)) (lf 3424565)) (node (node (lf 819750800968704134) (lf 8855419032465845207080) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1035945575865450695) (lf 1157560354231730198) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584194641) (lf 16375513196) (lf 7584194641) (lf 7584194641)) (lf 3285391))) (node (node (node (lf 7379454317793767399556) (lf 963870381587218467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702697) (lf 9371864826031473524794) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 6051171642093026263048) (lf 16174948557) (lf 16174948557)) (lf 67627146502203)) (node (node (lf 97316511015049) (lf 7895909108658213191704) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639465) (lf 8855419056655101018196) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 82472901722126) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 10551960966121102950414) (lf 7896107270340352737310) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 17114325167) (lf 1157559254048997388) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 111060741341206) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 97318121824421) (lf 9372080991117006307372) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 16375881844) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867061) (lf 9076689887159191650340) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)))) (node (node (node (node (lf 9798992004) (lf 837748699420712976) (lf 9798992004) (lf 9798992004)) (node (lf 12483674284) (lf 9150666020136072118318) (lf 12483674284) (lf 12483674284)) (node (lf 14631420107) (lf 1157562554194542628) (lf 14631420107) (lf 14631420107)) (lf 66528440148023)) (node (node (lf 774704907479523460) (lf 1080977167783411747) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133053390700724) (lf 9371873840927309676616) (lf 133053390700724) (lf 133053390700724)) (node (lf 5839052823) (lf 9076536749378697986056) (lf 5839052823) (lf 5839052823)) (lf 1153060609606779068)) (node (node (lf 1252047977422454807) (lf 7527109335172172431384) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548475) (lf 9298276037806919712880) (lf 1548475) (lf 1548475)) (node (lf 14967070927) (lf 7453232281387094294542) (lf 14967070927) (lf 14967070927)) (lf 3473693)) (node (node (lf 10773132750418941878306) (lf 9371729708147047514152) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9445588753034933305504) (lf 141297310679060) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9150666052578913616040) (lf 111061680865316) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 783713199668355102) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 9372026952319524274228) (lf 12684992653) (lf 12684992653)) (node (lf 5302214727) (lf 141300532609094) (lf 5302214727) (lf 5302214727)) (lf 9372063017957162926262)) (node (node (lf 43433863667727) (lf 1117024657037197347) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9371900864724097204300) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901717) (lf 82472767504396) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 7896026205551489900678) (lf 8855148809891132719132) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107757) (lf 738678858701897736) (lf 8389107757) (lf 8389107757)) (node (lf 1826977) (lf 11006148628) (lf 1826977) (lf 1826977)) (lf 3408169)) (node (node (lf 1368103) (lf 8855355982071061905448) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 1157515274254319638) (lf 179226167279687) (lf 179226167279687)) (node (lf 13429734148749316948012) (lf 134153707094086) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3178857))) (node (node (node (lf 92919001325701) (lf 1135001672419213347) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 8855401025763917086774) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 141303619682412) (lf 5436448841) (lf 5436448841)) (lf 9445854497302006923448)) (node (node (lf 1187857) (lf 7527172381168909221904) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 9371909873022863589454) (lf 16577454263) (lf 16577454263)) (node (lf 8255135819) (lf 1107962482066817036) (lf 8255135819) (lf 8255135819)) (lf 3416479)) (node (node (lf 10478164998020239958036) (lf 6715398556030482104350) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341879) (lf 725162012774154252) (lf 8523341879) (lf 8523341879)) (node (lf 16242229476) (lf 1044943972181000212) (lf 16242229476) (lf 16242229476)) (lf 3473719)) (node (node (lf 1035927981531652230) (lf 9150666016837537234984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575865442438) (lf 11141390374) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140753663492304) (lf 137455329034356) (lf 140753663492304) (lf 140753663492304)) (lf 3457393))) (node (node (node (lf 1197998183750402059) (lf 1144014369366392867) (lf 1197998183750402059) (lf 1197998183750402059)) (node (lf 11879686289) (lf 9371873833230728282170) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 9126969352) (lf 16174948497) (lf 16174948497)) (lf 13946306040904549089338)) (node (node (lf 7674638256168252850316) (lf 7379409281792660979736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 8855419057754612645974) (lf 8120639529) (lf 8120639529)) (node (lf 14832853197) (lf 675618016679084046) (lf 14832853197) (lf 14832853197)) (lf 3440913)) (node (node (lf 855771900802154638) (lf 7896161313535881281566) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 96718788214909369626001440) (lf 141296773791758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 135249997512726) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 97318121824393) (lf 7600959373956556062766) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270217) (lf 16778535034) (lf 14564270217) (lf 14564270217)) (node (lf 1675405039931916340) (lf 1107975676206350372) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539321)))) (node (node (node (node (lf 11074117765) (lf 963849490866135056) (lf 11074117765) (lf 11074117765)) (node (lf 1523886) (lf 9372062977818008420398) (lf 1523886) (lf 1523886)) (node (lf 12249052440094493458444) (lf 1044926383820439590) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1684412239320891446)) (node (node (lf 918828892453707908) (lf 1080980466318344227) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 9150548940839411433544) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9224416946743304585224) (lf 135804250415303) (lf 135804250415303)) (lf 8523833439)) (node (node (lf 100615582834835) (lf 9371864807339775852568) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845889723) (lf 141296371245064) (lf 16845889723) (lf 16845889723)) (node (lf 17114587351) (lf 9076842997451894620174) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 99517413531813) (lf 7896026211044618059816) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674953) (lf 141298384551956) (lf 15369674953) (lf 15369674953)) (node (lf 1007723) (lf 135250937036836) (lf 1007723) (lf 1007723)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 963857187447529502) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 7896107283534492270646) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 1157562556476244038) (lf 5302181903) (lf 5302181903)) (lf 113643749955258445950943288)) (node (node (lf 113809185431687) (lf 1144052852273938467) (lf 113809185431687) (lf 113809185431687)) (node (lf 65425170161703) (lf 9150566957436944203852) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384969) (lf 108861046964236) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 84628054252200188107210772) (lf 9371765730346996776988) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 1157533965012746248) (lf 12685107357) (lf 12685107357)) (node (lf 1810593) (lf 15570108436) (lf 1810593) (lf 1810593)) (lf 3391789)) (node (node (lf 1324087979945549858) (lf 8855364989270316662824) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 113812943986823) (lf 1157533965952270358) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523751471) (lf 13556875338) (lf 8523751471) (lf 8523751471)) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 1080959575597105187) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703087) (lf 9298140897932261146678) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1157562559563251828) (lf 5436416017) (lf 5436416017)) (lf 69827377979483)) (node (node (lf 26939175854089) (lf 7896134284241535614992) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 9371927887421373104206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967399051466) (lf 9529622542) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3547567)) (node (node (lf 120958896832669) (lf 7896026205547059920926) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819325111) (lf 738678858970333196) (lf 12819325111) (lf 12819325111)) (node (lf 2007269) (lf 111057922768916) (lf 2007269) (lf 2007269)) (lf 3375425)) (node (node (lf 26940786663433) (lf 9372062974519473537064) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593321030) (lf 13556596769) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691)) (lf 3309941))) (node (node (node (lf 42333143932939) (lf 981886979388424227) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686353) (lf 9371909862027747311674) (lf 16174686353) (lf 16174686353)) (node (lf 22683533398) (lf 82472499068936) (lf 22683533398) (lf 22683533398)) (lf 1144052860663316666)) (node (node (lf 29139004497941) (lf 6641584554839210524696) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 9150666042126304673878) (lf 12416639129) (lf 12416639129)) (node (lf 16980353237) (lf 91268994875406) (lf 16980353237) (lf 16980353237)) (lf 3178773)) (node (node (lf 8191210140627843072142) (lf 9298140884738121613342) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 1157515273717448718) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098088) (lf 738672809508896790) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3244363)) (node (node (lf 97318121808009) (lf 9371864819434403758126) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 747687706754334756) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905641205941) (lf 9076897053841562697766) (lf 136905641205941) (lf 136905641205941)) (lf 3277179)))) (node (node (node (node (lf 10134560903) (lf 1134986279256350736) (lf 10134560903) (lf 10134560903)) (node (lf 11068316686594672459788) (lf 9298059832039456702516) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 1157559255793827878) (lf 14832738507) (lf 14832738507)) (lf 136905775308983)) (node (node (lf 25839664226315) (lf 1080981565829988387) (lf 25839664226315) (lf 25839664226315)) (node (lf 11363716799950966136868) (lf 9298239987019668127816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116066455) (lf 78074720927756) (lf 135804116066455) (lf 135804116066455)) (lf 1153061709118619838)) (node (node (lf 100615582834823) (lf 8855401009271242670104) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124085) (lf 725156514947497992) (lf 4094124085) (lf 4094124085)) (node (lf 17114587295) (lf 9224470993237368012814) (lf 17114587295) (lf 17114587295)) (lf 3326245)) (node (node (lf 125906229469349) (lf 7379535391378320605224) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609349) (lf 141302814277652) (lf 15369609349) (lf 15369609349)) (node (lf 62129722712109) (lf 127554489745446) (lf 62129722712109) (lf 62129722712109)) (lf 3514795))) (node (node (node (lf 1188989886728896521) (lf 963862685005709347) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228243471) (lf 9371864823832450269238) (lf 4228243471) (lf 4228243471)) (node (lf 122609439695047) (lf 1157560357721391178) (lf 122609439695047) (lf 122609439695047)) (lf 136905775554793)) (node (node (lf 113810124955783) (lf 7895918111459421437968) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544503480342) (lf 9372026965513663807564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885013) (lf 135249326424076) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 828750302635278472) (lf 9371873816738053865500) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091061) (lf 88519813726216) (lf 16980091061) (lf 16980091061)) (node (lf 2105553) (lf 16778215444) (lf 2105553) (lf 2105553)) (lf 3440943)) (node (node (lf 127005875314855) (lf 8855401018067335692328) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 88520753250326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1648386740367212590) (lf 15570141288) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3342701))) (node (node (node (lf 7379382255801213173892) (lf 981883680853491747) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670225) (lf 9372080996614564446262) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 8559919828922833928200) (lf 14027448521) (lf 14027448521)) (lf 68727731871803)) (node (node (lf 82209907429036952849072140) (lf 9298275985030361579536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 9298276019115222040654) (lf 3825655861) (lf 3825655861)) (node (lf 137453719216330) (lf 1044913185855012878) (lf 137453719216330) (lf 137453719216330)) (lf 3293449)) (node (node (lf 34636696838159) (lf 8043618172535514284062) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 1044923633632083980) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 1126035154961088532) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 89464347826477860678582308) (lf 9371864818334892130348) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012103) (lf 15570575464) (lf 15638012103) (lf 15638012103)) (node (lf 2023667) (lf 9224119724561060380708) (lf 2023667) (lf 2023667)) (lf 3309943))) (node (node (node (lf 42334217805837) (lf 981894675969933347) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840467) (lf 9150666026733141884986) (lf 12550840467) (lf 12550840467)) (node (lf 12544308438262711230484) (lf 108860778528776) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 68727732084845)) (node (node (lf 1243039678521868309) (lf 8043537104443686584344) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622837) (lf 9372062999808240975958) (lf 16711622837) (lf 16711622837)) (node (lf 16980353181) (lf 9530343438) (lf 16980353181) (lf 16980353181)) (lf 3277079)) (node (node (lf 270353) (lf 9372080983420424912926) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 891801246435426318) (lf 1548449) (lf 1548449)) (node (lf 136904835915945) (lf 747680008763654166) (lf 136904835915945) (lf 136904835915945)) (lf 3457357)) (node (node (lf 128104447385737) (lf 9150512897748741242926) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328519692063703115) (lf 1044925284308811812) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9298276040563618513076) (lf 1126008766681940038) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 756683904920084496) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034123400) (lf 9371909855430677545006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593524939) (lf 1107975676944629796) (lf 119860593524939) (lf 119860593524939)) (lf 2023543)) (node (node (lf 112711552868493) (lf 954876376337989667) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308953235) (lf 9371864833728054919240) (lf 16308953235) (lf 16308953235)) (node (lf 5973401623) (lf 135249057988616) (lf 5973401623) (lf 5973401623)) (lf 114852675792886373586534460)) (node (node (lf 47830836387863) (lf 8855256894083166552088) (lf 47830836387863) (lf 47830836387863)) (node (lf 172627486801979) (lf 9298276025712291807322) (lf 172627486801979) (lf 172627486801979)) (node (lf 6375989279) (lf 7305649321597894688782) (lf 6375989279) (lf 6375989279)) (lf 3490073)) (node (node (lf 303139) (lf 8855220874082240544808) (lf 303139) (lf 303139)) (node (lf 1450145) (lf 1157559254183215118) (lf 1450145) (lf 1450145)) (node (lf 8855486620552901755048) (lf 1125982378402873366) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227987))) (node (node (node (lf 13355835527) (lf 1143997876691820568) (lf 13355835527) (lf 13355835527)) (node (lf 11879686285) (lf 8855419039062914973748) (lf 11879686285) (lf 11879686285)) (node (lf 44535523139655) (lf 1044943976006484038) (lf 44535523139655) (lf 44535523139655)) (lf 9372063017957968363702)) (node (node (lf 25840603750411) (lf 1117012562409111587) (lf 25840603750411) (lf 25840603750411)) (node (lf 16443220149) (lf 9298086866831360507980) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061472918) (lf 9224011624975863758860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056895)) (node (node (lf 7895918115861830975622) (lf 6862900449926877265948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 725162012505718792) (lf 4094074909) (lf 4094074909)) (node (lf 1827033) (lf 891795194289242132) (lf 1827033) (lf 1827033)) (lf 3309863)) (node (node (lf 1026915284316102788) (lf 7896107275837910876200) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125358554316932) (lf 141304022384660) (lf 125358554316932) (lf 125358554316932)) (node (lf 68726792233005) (lf 111063962566726) (lf 68726792233005) (lf 68726792233005)) (lf 3260771))) (node (node (node (lf 110512261111943) (lf 963864884028997667) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419407) (lf 7896161326730020814902) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378728590) (lf 1157560359734657128) (lf 999913480378728590) (lf 999913480378728590)) (lf 9445854497302812360920)) (node (node (lf 927837190414786694) (lf 7896026197850478526480) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802102669479) (lf 8855401038958056620110) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9003056020057410568204) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 1286173) (lf 6715371534432717832222) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 725157614727577612) (lf 4228341791) (lf 4228341791)) (node (lf 1892581) (lf 1044926379994693652) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 1035927981531660455) (lf 9150566937645734903848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 963883583378350214) (lf 1157562553255018518) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584194609) (lf 16509747308) (lf 7584194609) (lf 7584194609)) (lf 3342703))) (node (node (node (lf 1006739467) (lf 981884780365135907) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 7896134307331279798330) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9076437670186895654920) (lf 14027432081) (lf 14027432081)) (lf 13946306041455445885018)) (node (node (lf 114908697059465) (lf 8043483061248158040088) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639449) (lf 9298239993616737894484) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 6051207674188580175886) (lf 6241755165) (lf 6241755165)) (lf 3293453)) (node (node (lf 10551960982613844549654) (lf 9150485867354883948574) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325151) (lf 1107974028415385612) (lf 17114325151) (lf 17114325151)) (node (lf 1108013067185733798) (lf 127553416003606) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227975)) (node (node (lf 101716168335525) (lf 7600869301964008489006) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077641) (lf 17248977012) (lf 15638077641) (lf 15638077641)) (node (lf 66528305913909) (lf 909817291930681380) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 900799095143424016) (lf 9463472261) (lf 9463472261)) (node (lf 12483674284) (lf 9298239972726016966702) (lf 12483674284) (lf 12483674284)) (node (lf 1679437) (lf 891803996489564198) (lf 1679437) (lf 1679437)) (lf 69826975031351)) (node (node (lf 918820095555379332) (lf 1135020364117164067) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133053122248850) (lf 9298113886230101524552) (lf 133053122248850) (lf 133053122248850)) (node (lf 7986667543) (lf 9002758780282980319240) (lf 7986667543) (lf 7986667543)) (lf 1153060609204125884)) (node (node (lf 1252047979033067543) (lf 7896107267041817853976) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16845873339) (lf 9372063014101892137072) (lf 16845873339) (lf 16845873339)) (node (lf 17114587355) (lf 9224119712466432475150) (lf 17114587355) (lf 17114587355)) (lf 3359007)) (node (node (lf 1315075283132653602) (lf 9371756729744811786280) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14295867593) (lf 270356) (lf 14295867593) (lf 14295867593)) (node (lf 893035) (lf 127554355527716) (lf 893035) (lf 893035)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 837756396002107422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 9372080995515052818484) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 1157559257941311558) (lf 43435743043599) (lf 43435743043599)) (lf 9372058511608756486326)) (node (node (lf 9961593105863934074890) (lf 1135039055815114787) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1499191) (lf 9298122895628379537484) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 9076473701182937939980) (lf 8120901705) (lf 8120901705)) (lf 2105599)) (node (node (lf 7896026205551422750854) (lf 9297870667660967264284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 747686057956655112) (lf 8389107741) (lf 8389107741)) (node (lf 1810649) (lf 11140382740) (lf 1810649) (lf 1810649)) (lf 3424553)) (node (node (lf 30239724216359) (lf 9298077839840896450600) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 747686058896179222) (lf 179226167328839) (lf 179226167328839)) (node (lf 13429788191944845393964) (lf 135253218738246) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3211625))) (node (node (node (lf 110511187370117) (lf 927837185984806947) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719405) (lf 9150548930943806783542) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 141303753916524) (lf 7583965261) (lf 7583965261)) (lf 9445854496202495295672)) (node (node (lf 9346855575561) (lf 7896107262643771342864) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282290327) (lf 8855419053356566134862) (lf 12282290327) (lf 12282290327)) (node (lf 12765696389844770185290) (lf 1125976880844734476) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3449251)) (node (node (lf 10478164998020239958028) (lf 7895990176750040891422) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228243487) (lf 1157507577001721868) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 108858899480596) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 1384489) (lf 9298239969427482083368) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 17248337958) (lf 1646665) (lf 1646665)) (node (lf 140753663492272) (lf 137455463252086) (lf 140753663492272) (lf 140753663492272)) (lf 3482023))) (node (node (node (lf 1155085) (lf 927843783054671907) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 8043744288718243676218) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596500) (lf 891787497707831304) (lf 185823505596500) (lf 185823505596500)) (lf 140204578660539)) (node (node (lf 7674638256168252850312) (lf 7895918115857467949080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 9150566962934502342742) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 9076473702282449567758) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 999887088878010510) (lf 8855401012569777553438) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564861) (lf 1157507577135939598) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 137449020801046) (lf 62129453998121) (lf 62129453998121)) (lf 3457353)) (node (node (lf 101716168335497) (lf 8855337970971087274030) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012041) (lf 17249026170) (lf 15638012041) (lf 15638012041)) (node (lf 1675407238955171892) (lf 1125990074984267812) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3187075)))) (node (node (node (node (lf 1155205) (lf 981863889644052496) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802504204) (lf 1157552658723962918) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1684415537855774774)) (node (node (lf 7527046286980976582788) (lf 1135023662652096547) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325524299797) (lf 9298122893429356281928) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441649815) (lf 1107960283043561480) (lf 119311441649815) (lf 119311441649815)) (lf 8523833407)) (node (node (lf 118207768879251) (lf 7896134288639582126104) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845889723) (lf 141302814277665) (lf 16845889723) (lf 16845889723)) (node (lf 14967038111) (lf 9224416950041839468558) (lf 14967038111) (lf 14967038111)) (lf 3195173)) (node (node (lf 95119098552453) (lf 8855256902879259574312) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295834757) (lf 108862456250388) (lf 14295834757) (lf 14295834757)) (node (lf 876619) (lf 137449960325156) (lf 876619) (lf 876619)) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 981871586225446942) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 8855337975369133785142) (lf 3288719399) (lf 3288719399)) (node (lf 114912858300615) (lf 1157552661139882058) (lf 114912858300615) (lf 114912858300615)) (lf 113643749955258445950812216)) (node (node (lf 96217938927759) (lf 7895891089861657165840) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 9371927886321861476428) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 111060070252556) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 7527172387765978988572) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 1157536164036034568) (lf 16980091067) (lf 16980091067)) (node (lf 1777873) (lf 884756) (lf 1777873) (lf 1777873)) (lf 3506477)) (node (node (lf 1324087980348203042) (lf 9150512894450206359592) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127008023060679) (lf 1157536164975558678) (lf 127008023060679) (lf 127008023060679)) (node (lf 7583948847) (lf 134153975529546) (lf 7583948847) (lf 7583948847)) (lf 3195245))) (node (node (node (lf 110512261177481) (lf 1116988373152940067) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288703017) (lf 9150666024534118629430) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 1157562559697469558) (lf 7583965201) (lf 7583965201)) (lf 69827377979451)) (node (node (lf 44531361882121) (lf 8855401004873196158992) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 9150666037728258162766) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060556427466) (lf 738668406630416398) (lf 122060556427466) (lf 122060556427466)) (lf 3383707)) (node (node (lf 990895282853224588) (lf 8855256897381701435422) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 1157515273583230988) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 1126027458379579412) (lf 16443547813) (lf 16443547813)) (lf 3408193)) (node (node (lf 57727112241161) (lf 9372080988917983051816) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 13557309514) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846332147) (lf 747687705345048612) (lf 16846332147) (lf 16846332147)) (lf 3211639))) (node (node (node (lf 24740957921293) (lf 1080966172666970147) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856885) (lf 8855419042361449857082) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 9002686722688942260232) (lf 1744981) (lf 1744981)) (lf 1135045111048782010)) (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 9298239994716249522262) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 108861181181966) (lf 14832803997) (lf 14832803997)) (lf 3277077)) (node (node (lf 270367) (lf 9371927861033094037534) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 747686058359308302) (lf 2105535) (lf 2105535)) (node (lf 1621357445551554600) (lf 9002749780780306956310) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293515)) (node (node (lf 128104984289445) (lf 7896134300734210031662) (lf 128104984289445) (lf 128104984289445)) (node (lf 43435877294091) (lf 1157516374705487908) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905641074869) (lf 9224471006431507546150) (lf 136905641074869) (lf 136905641074869)) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 1143993478645309456) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410572) (lf 7822338320538517733428) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13758980237) (lf 1107976778603741222) (lf 13758980237) (lf 13758980237)) (lf 135805995245751)) (node (node (lf 43431850270731) (lf 1117010363385823267) (lf 43431850270731) (lf 43431850270731)) (node (lf 93091568025198314593222676) (lf 9372026963314640552008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568621101254) (lf 6051171644292049518604) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445881521099733975230)) (node (node (lf 118207768879239) (lf 9371909843336049639448) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094124077) (lf 1157502079175065608) (lf 4094124077) (lf 4094124077)) (node (lf 778329) (lf 9224480000436622770190) (lf 778329) (lf 778329)) (lf 3162407)) (node (node (lf 99517413499013) (lf 8855274917277769089064) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554317000) (lf 10805411860) (lf 125358554317000) (lf 125358554317000)) (node (lf 68726792478765) (lf 11140956198) (lf 68726792478765) (lf 68726792478765)) (lf 3539297))) (node (node (node (lf 1188989886728962057) (lf 981877083783626787) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11142112670088899641358) (lf 7896134305132256542774) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 113813078204559) (lf 1157562556744679498) (lf 113813078204559) (lf 113813078204559)) (lf 136905775456473)) (node (node (lf 113811198697607) (lf 8855148803294062952464) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639143) (lf 9298276018015710412876) (lf 12416639143) (lf 12416639143)) (node (lf 14564368537) (lf 137448349712396) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 972865490711134344) (lf 8855419025868775440412) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12684992669) (lf 141296371859464) (lf 12684992669) (lf 12684992669)) (node (lf 1712289) (lf 747687700647411732) (lf 1712289) (lf 1712289)) (lf 3457327)) (node (node (lf 100617059360903) (lf 9150548923247225389096) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 141297311383574) (lf 118211393151111) (lf 118211393151111)) (node (lf 1648379043382935598) (lf 134155988795496) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3162479))) (node (node (node (lf 7379454313395251101828) (lf 1116991671687872547) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703081) (lf 8855337977568157040698) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9076428662987640897544) (lf 16174948559) (lf 16174948559)) (lf 69827243630683)) (node (node (lf 82209907429036952849072136) (lf 9372080975723843518480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 9372062995410194464846) (lf 3825655849) (lf 3825655849)) (node (lf 137453853434058) (lf 78072573493262) (lf 137453853434058) (lf 137453853434058)) (lf 3326217)) (node (node (lf 52228882882575) (lf 8855274911780210950174) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 1157552656979132428) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 90170020102166) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 89464347790445215167578120) (lf 7896134299634698403884) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 13490512009) (lf 17248878696) (lf 13490512009) (lf 13490512009)) (node (lf 2056435) (lf 8560181053094384680996) (lf 2056435) (lf 2056435)) (lf 3342711))) (node (node (node (lf 9887797121270329483274) (lf 981896874993221667) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16308986037) (lf 9372026955618059157562) (lf 16308986037) (lf 16308986037)) (node (lf 16443449557) (lf 111059801817096) (lf 16443449557) (lf 16443449557)) (lf 68727732019293)) (node (node (lf 1243039680132481045) (lf 7527055291976643887128) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416524441) (lf 9372081014206750490710) (lf 12416524441) (lf 12416524441)) (node (lf 6376087639) (lf 134149948997646) (lf 6376087639) (lf 6376087639)) (lf 3326231)) (node (node (lf 1319071) (lf 7379481348182792060968) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 1157533965415399438) (lf 2105533) (lf 2105533)) (node (lf 128108608430249) (lf 8560199059796312801302) (lf 128108608430249) (lf 128108608430249)) (lf 3490125)) (node (node (lf 6789194545579406164104) (lf 9298086850338686091310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328513094859710474) (lf 1044925282161328164) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9298276040563618382004) (lf 9003056054142271029322) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 783705503086960656) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 8855419035764380090414) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13826097355) (lf 1157560355171254308) (lf 13826097355) (lf 13826097355)) (lf 69827109511255)) (node (node (lf 112711552835717) (lf 963883575726948387) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308986003) (lf 8855365006862502707272) (lf 16308986003) (lf 16308986003)) (node (lf 6376054807) (lf 137448081276936) (lf 6376054807) (lf 6376054807)) (lf 1153060609606975676)) (node (node (lf 47832447000599) (lf 9150404799263056248856) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414197357364871227) (lf 9372063002007264231514) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8523603999) (lf 7453223274187839537166) (lf 8523603999) (lf 8523603999)) (lf 3391773)) (node (node (lf 319523) (lf 9150368779262130241576) (lf 319523) (lf 319523)) (node (lf 2105521) (lf 1157560353694859278) (lf 2105521) (lf 2105521)) (node (lf 9150634525732254580904) (lf 91270471270436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277139))) (node (node (node (lf 11208417415) (lf 981870486713819164) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 9371927873127721943092) (lf 12684992677) (lf 12684992677)) (node (lf 5436465223) (lf 1157552660871446598) (lf 5436465223) (lf 5436465223)) (lf 9372063017957968232630)) (node (node (lf 43432789794827) (lf 1135026961187029027) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443154597) (lf 9371873843126332932172) (lf 16443154597) (lf 16443154597)) (node (lf 1108007568553853078) (lf 747674506507747340) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1056893)) (node (node (lf 7896026205551489900690) (lf 7895918118056491204636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107765) (lf 1157507576733286408) (lf 8389107765) (lf 8389107765)) (node (lf 1827025) (lf 1044917583901540372) (lf 1827025) (lf 1827025)) (lf 3326247)) (node (node (lf 1026919682362613892) (lf 8855337967672552390696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 10805755926) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408012) (lf 127556637229126) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3309923))) (node (node (node (lf 92918464454789) (lf 981879282806915107) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819226767) (lf 9371900852629469298742) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378695822) (lf 1157562558757945448) (lf 999913480378695822) (lf 999913480378695822)) (lf 9445854497302812360888)) (node (node (lf 927837191354318991) (lf 9150404794865009737744) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292327) (lf 9150548944137946316878) (lf 12819292327) (lf 12819292327)) (node (lf 67626206978123) (lf 9076842996352382992396) (lf 67626206978123) (lf 67626206978123)) (lf 3326211)) (node (node (lf 33537050976269) (lf 7379454321087469649950) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309039) (lf 88520081440780) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1107976775717404692) (lf 1990885) (lf 1990885)) (lf 3408183)) (node (node (lf 1035923583082487942) (lf 9298140890235679752232) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035941177416278150) (lf 11007172644) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584161841) (lf 16778215532) (lf 7584161841) (lf 7584161841)) (lf 3408241))) (node (node (node (lf 5033271307) (lf 1080963973643681827) (lf 5033271307) (lf 5033271307)) (node (lf 16174686383) (lf 8043708259921224646714) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 9224011622776840503304) (lf 16174948553) (lf 16174948553)) (lf 13946306041455445884986)) (node (node (lf 6493974569610265067656) (lf 6198817661073102192664) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 9372026969911710318676) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 7453160223793056235534) (lf 8389369885) (lf 8389369885)) (lf 3211535)) (node (node (lf 10551960982613844549646) (lf 9298077834343338311710) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 516145) (lf 1157560353560641548) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 10067214358) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 92919941079177) (lf 7896026214343152943150) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 16510099574) (lf 14027399305) (lf 14027399305)) (node (lf 68727329169461) (lf 9003056033251550101540) (lf 68727329169461) (lf 68727329169461)) (lf 3473785)))) (node (node (node (node (lf 11074084997) (lf 927820693310300176) (lf 11074084997) (lf 11074084997)) (node (lf 1425580) (lf 9372026949020989390894) (lf 1425580) (lf 1425580)) (node (lf 59928820162635) (lf 1157533967026012198) (lf 59928820162635) (lf 59928820162635)) (lf 1684415537923154006)) (node (node (lf 918828891648401540) (lf 1144027563506122787) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133053390684306) (lf 8043744296414825070664) (lf 133053390684306) (lf 133053390684306)) (node (lf 65427317907479) (lf 9076545756577952743432) (lf 65427317907479) (lf 65427317907479)) (lf 2089087)) (node (node (lf 1252047979033116695) (lf 8043699234030272217112) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845873339) (lf 9372081028500401651824) (lf 16845873339) (lf 16845873339)) (node (lf 14967070879) (lf 8560199055398266290190) (lf 14967070879) (lf 14967070879)) (lf 3408159)) (node (node (lf 1315079681179164706) (lf 7379517376979811090472) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 15369609417) (lf 1318932) (lf 15369609417) (lf 15369609417)) (node (lf 8255283307) (lf 11006738468) (lf 8255283307) (lf 8255283307)) (lf 3391835))) (node (node (node (lf 1122313) (lf 927828389891694622) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 8043618185729653817398) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214671) (lf 1107994370789785670) (lf 5302214671) (lf 5302214671)) (lf 2039929)) (node (node (lf 87420906365063) (lf 1144046255204073507) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508519) (lf 9371909871923351961676) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 90169349013516) (lf 8120901657) (lf 8120901657)) (lf 2105597)) (node (node (lf 1253401) (lf 7379472334386467536924) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 1157516372826439688) (lf 12685107381) (lf 12685107381)) (node (lf 1810641) (lf 13288128532) (lf 1810641) (lf 1810641)) (lf 3457321)) (node (node (lf 10846928735012546469922) (lf 9371864816135868874792) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 118211393167559) (lf 1157516373765963798) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523751531) (lf 137452242026566) (lf 8523751531) (lf 8523751531)) (lf 3309929))) (node (node (node (lf 110512261111941) (lf 963865983540641827) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719401) (lf 9371909859828724056118) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 141304022384748) (lf 5436448785) (lf 5436448785)) (lf 2056315)) (node (node (lf 26939175854093) (lf 9150485859658302554128) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9150566958536455831630) (lf 16577388711) (lf 16577388711)) (node (lf 138003542139083) (lf 9076897039547911536652) (lf 138003542139083) (lf 138003542139083)) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 8855220868584682405918) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 10805673996) (lf 8523341871) (lf 8523341871)) (node (lf 1908965) (lf 1107994367903711252) (lf 1908965) (lf 1908965)) (lf 3506491)) (node (node (lf 22542605918217) (lf 9372026945722454507560) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 13288874054) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753663295664) (lf 7305658340891777351716) (lf 140753663295664) (lf 140753663295664)) (lf 3178869))) (node (node (node (lf 15944059559947) (lf 954865381221548067) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879653521) (lf 8855401027962940342330) (lf 11879653521) (lf 11879653521)) (node (lf 22683500628) (lf 909801896485748744) (lf 22683500628) (lf 22683500628)) (lf 1144052860663513306)) (node (node (lf 7674638256168252833928) (lf 8855148807692109463576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 9298140915524447191126) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 9224047654872394416142) (lf 14832853149) (lf 14832853149)) (lf 3490065)) (node (node (lf 999903581619609750) (lf 9371909846634584522782) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564857) (lf 10805690382) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 6125057705276382412822) (lf 66527500509225) (lf 66527500509225)) (lf 3539273)) (node (node (lf 128105521160359) (lf 9150485876150976970798) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 747687700647411745) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905641320629) (lf 9003056034351061729318) (lf 136905641320629) (lf 136905641320629)) (lf 3219847)))) (node (node (node (node (lf 1351813) (lf 1080943082922598416) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 8043600170231632674868) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432139) (lf 91270270517286) (lf 14027432139) (lf 14027432139)) (lf 140204444672183)) (node (node (lf 1171471) (lf 1144030862041055267) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9371909869724328706120) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 9224479997138087886856) (lf 135804653068487) (lf 135804653068487)) (lf 115457138711704186634616894)) (node (node (lf 100615985504407) (lf 7896161310237346398232) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056379) (lf 17247862817) (lf 2056379) (lf 2056379)) (node (lf 17114587343) (lf 1107963581578444814) (lf 17114587343) (lf 17114587343)) (lf 3260709)) (node (node (lf 125905692598437) (lf 9150404808059149271080) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369674957) (lf 141300532297748) (lf 15369674957) (lf 15369674957)) (node (lf 8255266891) (lf 108862791794726) (lf 8255266891) (lf 8255266891)) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 1134993975837745182) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 9150485880549023481910) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300559) (lf 141300801044554) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955258445145505848)) (node (node (lf 113811198713999) (lf 7379400270195359711248) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437260579666835849238) (lf 9150666036628746534988) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564384921) (lf 127552744914956) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 84628054252200188107194376) (lf 7896107269240841109532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 1044923633363648520) (lf 12685058221) (lf 12685058221)) (node (lf 2105561) (lf 16375513108) (lf 2105561) (lf 2105561)) (lf 3359023)) (node (node (lf 100617059377319) (lf 8855392010868080934952) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 1044923634303172630) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523472943) (lf 135253487173706) (lf 8523472943) (lf 8523472943)) (lf 3244397))) (node (node (node (lf 110512261243017) (lf 1144009971319816227) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 9372026953419035902006) (lf 3288702993) (lf 3288702993)) (node (lf 101553901283135817486237712) (lf 76974940848136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 68727732002907)) (node (node (lf 82208726765350394861289480) (lf 9371927853336512643088) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651826838) (lf 9298239990318203011150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 137453853442267) (lf 747675606019375118) (lf 137453853442267) (lf 137453853442267)) (lf 3178761)) (node (node (lf 990895282853224588) (lf 9150404802561591132190) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 747686058225090572) (lf 12819325087) (lf 12819325087)) (node (lf 1876133) (lf 137447141638164) (lf 1876133) (lf 1876133)) (lf 3440961)) (node (node (lf 57727112224777) (lf 9371765739143089799212) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399367) (lf 13557047370) (lf 14027399367) (lf 14027399367)) (node (lf 2007283) (lf 9002758795676143108132) (lf 2007283) (lf 2007283)) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 1135009369000722467) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405011) (lf 9298140900131284402234) (lf 12282405011) (lf 12282405011)) (node (lf 7852499029) (lf 90169080578056) (lf 7852499029) (lf 7852499029)) (lf 1144052310303523002)) (node (node (lf 46732801155093) (lf 7379454317788934766616) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 9372026971011221946454) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 111060204470286) (lf 16980353229) (lf 16980353229)) (lf 3326229)) (node (node (lf 270365) (lf 9298239963929923944478) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 747675612126429198) (lf 1548473) (lf 1548473)) (node (lf 1621361843598065704) (lf 9076536757075279380502) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342667)) (node (node (lf 101716168319113) (lf 8043708253324154880046) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081278475) (lf 891802896977936420) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104664461525) (lf 9003056051943247773766) (lf 139104664461525) (lf 139104664461525)) (lf 3416479)))) (node (node (node (node (lf 13355786375) (lf 963853888912646168) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856010252) (lf 9371864822732938641460) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793849485) (lf 1157560355305472038) (lf 121509793849485) (lf 121509793849485)) (lf 140204310323383)) (node (node (lf 25840603766799) (lf 1135024762163740707) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 9298276015816687157320) (lf 12416622757) (lf 12416622757)) (node (lf 999917878962077846) (lf 6124958620587021942796) (lf 999917878962077846) (lf 999917878962077846)) (lf 1153061709118423230)) (node (node (lf 118209782161559) (lf 9372026936926361485336) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124061) (lf 725157614459142152) (lf 4094124061) (lf 4094124061)) (node (lf 778321) (lf 10066509844) (lf 778321) (lf 778321)) (lf 3211559)) (node (node (lf 125906229502117) (lf 9150422822457658785832) (lf 125906229502117) (lf 125906229502117)) (node (lf 116561924391044) (lf 17247862804) (lf 116561924391044) (lf 116561924391044)) (node (lf 68727060930637) (lf 134151559610406) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 92918464454791) (lf 1116985074618007587) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702695) (lf 8855364996966898057270) (lf 11879702695) (lf 11879702695)) (node (lf 122609439694991) (lf 141302814310504) (lf 122609439694991) (lf 122609439694991)) (lf 136905775456441)) (node (node (lf 113811198828687) (lf 7895963147455695224848) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639127) (lf 9372062994310682837068) (lf 12416639127) (lf 12416639127)) (node (lf 16711885001) (lf 738667311950757900) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 972878685320454294) (lf 9371927859933582409756) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091053) (lf 1157559253780561928) (lf 16980091053) (lf 16980091053)) (node (lf 9445732885817342951584) (lf 891802890870751252) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506479)) (node (node (lf 127005875364007) (lf 9298122875837170237480) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173319) (lf 1157559254720086038) (lf 127007486173319) (lf 127007486173319)) (node (lf 1648386739964330030) (lf 135255500439656) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3211631))) (node (node (node (lf 7379454317793297612932) (lf 1135006070465789987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703057) (lf 9150485882748046737466) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 5534662808028219293704) (lf 14027448465) (lf 14027448465)) (lf 69827243630651)) (node (node (lf 82209907429036952849055752) (lf 6198808653873847435288) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 9372081009808703979598) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 1107963581577723918) (lf 8389369947) (lf 8389369947)) (lf 3391755)) (node (node (lf 52231030431767) (lf 9297996769550045495326) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325175) (lf 141296640294924) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 91269531746326) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 89464347826477860678582280) (lf 9371873825534146887724) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035271) (lf 1319020) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 891802893421166628) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 95117487743109) (lf 1080976068271767587) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308936851) (lf 9372062984415078187066) (lf 16308936851) (lf 16308936851)) (node (lf 16443482325) (lf 127552476479496) (lf 16443482325) (lf 16443482325)) (lf 68727732019261)) (node (node (lf 1243039680132513813) (lf 7895990173451506008088) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622825) (lf 9150666044325327929434) (lf 16711622825) (lf 16711622825)) (node (lf 6376087583) (lf 135249460641806) (lf 6376087583) (lf 6376087583)) (lf 3408153)) (node (node (lf 1319069) (lf 7600842277067709333544) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 1157536164438687758) (lf 1515697) (lf 1515697)) (node (lf 128108474212521) (lf 9002920917566147346454) (lf 128108474212521) (lf 128108474212521)) (lf 3293521)) (node (node (lf 8560118009301034123428) (lf 9371873826633658515502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175328519691929477130) (lf 1157552658589745188) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 9150688575524852891828) (lf 1126027458379612264) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 684626310546522128))))))
set_option maxRecDepth 524288 in
private def p29795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c2f18b3e81131ab43598a570d622964785856b13321abc52d8f1100ae015448488c902f211540448a3b09c6167c10e806d01be1ba436587790829087635686b314ae1abc52d859f16be01dc78740898d5a1acc52b86b114b23c2c2b5899900aa232402b89091e263c44044838d071e087477e89d700ea3c3e77889329dfb1ab43598a570d6229642b589990d5e0e1c1be82311dfa064c301421d8d5e1ab452d86b114b2291c2f086b314ae0e1c1be8b5f16c6168430189d702bf064c11840898d5a1acc52b84550d62296425781790d5e296c03680df0dd21bac37686cb0d9a1b3c39987010eb21e5c09a815f126602244eb85a1065608720afc1010d5e1ab452d86a30a520e241ba84e7065a14841b5815f02de2562785cf0d1e1e3c2a786c6ad0d62296429b838907060bb47898f009e171ab43588a59148e12ac3578a5b0bc21acc52b8f0d0b3e28ec2d089d70d460e1c1be86390fc61b343758f1516723bfc59f88c90a9a097c30185f91e16152411881930b053c5635686b114b2291c25586af14b6178435186390fce1b3c39787e30d9a1bac3598a571e1a167c51d85a113ae0e1c1be8f111e1608c41c783ed031231040f0860303262662785c06d010a23240bd8f0a9e270bac176899900ae2422788c25d04be266402a88c89e1f1ab43598a570d5e296c1c68a3b0b3e3c3659e83ed187d3c2e22a80de9e130c9c3424eb99d7224ca783c32d09ce18e43428f058fc21fdc3fa4f039dfe23240188f018286242277fc53b07120e1c04280ee9df73bec50c4efd8d5e1ab452d86b114b2291c2f08be49df7064c1554ef98d621abc1c383830a9617ec2b1819303fd3bde5d186311735290e521850512b13bd63f6879e9de714dc1c48383027e006c0a14ef18a620e241be81569ddf07444e74eed885630ca71dc5551567175c71d47878d661ac4559859f15fd1afe23980030f0e1f0c35f46d78fda1b5a775ce5703693a063938e8107553ba614b81909dcf1ab428b853e9dcb09a40c98ecc9dc709a40c981fc9dc312a435482e1068e182c1b586371d7e1d5a76fc529088d3b761ba852902e13b6e19c8ed982fe054a762c35b036e3b12763c45b0a163b4c763853f080612e41d245d18d66119c2e84ed78a5214ac1c54ed58d661742769c4e909d60e92768c75506d53b3e2e085bc9d8f116c763853e9d9b07f4103855d03953b2e0c982069d93189c00583b7093d3b1e1ec84428c570ecc00546278c4e15243154ec585ae3b0e2ed828e9d831b4c3ce4ebf8d9a1f8a75ec36b04361d543fb87329d670d0c7594ebb82fe13e475cc08902a91e6636887990a411df627185a50442105439a879b0ef91fee3fe87fa8df31fbc37c4eb386360b6c1b58eb305313ade3fb87409d6b081401583ee9d671d043fb87549d6312fc3254eaf8a9e0e8a189c313058e17741484b5584d20cdc0c98b5516a60e2a604cc0918160e2a3a1c1811d4614dc1c54709829e0a7438487e50e853ab62ec854a9d570cdc134838a8277060409d416b82fa05aa754c17d0302239a737ce6f0df13a9e1c7854a9d4b060426081409d4706040a04ea182fa0d5c0b54e9f9cde1c7a243c7730f09121624384850a413a7618b82129d371fdc3e34e998f0a3a5e3eb87f09d2b0f6c1e14e938452022a748c5550a952a062ed854a8f671fb43d94a779cae06c24cfc7a10a85267639186fb8f861bea4cdc6b30d5e1ab450a8a0f0b3e27ca331c5310a52135a32fc01b1cf119661c3837d002e005411846578d5e1ab432b86590cbe198c584465d8d661ac44cf899b0ad2267232bc6af0d5a197453c86571501197632e865114ed3a3e73d83a89d1b1e443b44e8b855a04b2364c72708e61b243c54e898032030a743ce450e3939de35986b11ced3a1636487269d071c9c1d68e818d921daa73fc6b90ec60eb2373c7ef0dcd39f60e681d503a22d0c603800f03491e9621687a49cf71da43c887249cf300440054a558d661ac42b6856f14a939de2b6856f15e539d62448e73875a11cc738c7631cdf1fbc3c147a58b2238e23b9c7d70ee51c6e2c685428d831b2438d46b583a21ac435785430f3e1e9435a86c10e261e1c0c78471052611d42fe4e6d8bba152a735c6af0d5a151c7294e698d5e1ab42ee8e529ccf1abc35685491ca5399600a841d07491bce3f686f29cab061c72a47898f221e2272fce5f0a85398e2f38e618a8611c472fc7a51cbb1f0c3c34e5b8492084a72cc3db0b0106be0d78e578a861c7c3f787a09cab08e40da4e53862e19c2727c5951c9d39460e881b29c9f163461b4e4d802a002a725c0f71741392602282049c8f1e942a14e458fda1c4a721c5911c5d39060708019018938fe3068a129c7b182c56e4e3b8d621abc15385fa9c7338b420047758f221dd271bcbf903a230d271ac025001538ce60181d1188138c635986b10d5a274c4e585b3130d38be1ff87730d7a1aee35d80029c5b385c3b94e2b9c321dc2714c5430f4e1b0e36286c30005389e0788e258042002a711c019001538860c385429c3f0eb43b186b90d6f1adc0014e1d8a860eb470dc7a11c331fbc3b14e178d7a38563d1854293cb1ac435789e513f6178c4fe4e1395a616cc5664e118c46383e168849e9c1b1f5c3d14e0b8fde1c7a704c1870369381e35886af0d5a189c31182750a8a17ea702c5610c49) (ReplayFast.packedGroup 6 0x154461f472b845207822ccce1b0a8508860f0806d03121ab43588abf0d5e2b043598abb0d46166454284ad08a215a411089db0326287c2f1832705ce18e43f087098d961d0414d422184b2168419582210b923a6c39945998d5a1c2402a859911a11c2635686b1157e1abc56085370a621c242ef872a94870084076470983c2004c03681890d621ab455f86af158214dc1c48383133624e404984e7065a064c50f82e70e1203cc52c470982ee1c224cdc3890a620df40a94599819607840098a4283c3062435886ad157e1abc56086b3157614dc298838907060df40f085690ad62a144d7859911a2266c0bd8b190326287c193815712723c040a1891301e617045cf4f0185ce00bc02b8913095e03cc09b829d1d6e1bfa75ac53b0a6e0e1c1c180451d693b6e015820496331ab43588abf0d662aec0f08569150a15ac4d7859911a21abc560853107120df44ed823b8b422d7c03a823a93371ab43588abf0d662aec0f08569150a15ac4d7859911a21abc560853107120df42f18a1f032606644ed858b0475166629d8389070e015407741e18d5a14c41c4837d03c2166411dc1571271078611d86ad0d622afc3578ac10a6e14c40f0872b8bc2120455541e19e021acc35886ad157e26bc1758589110606240f0423b9e02220c35681890d622afc359853107120df42ef8157127216644d7858905d6078635686af15820df4298838902ae24e419684e702ee14dc1c18b1911a207840178eda83c31acc3568abb08aa09743578ac10d460e1c1ba81e10e561cb436586cd0fea1bac3ab868501ba0dac04b823b0492266a58cc6b30d5a2aec12e86b1157e1a8c29d8389070e03bc017805303c2244c39784af0d9e1f9c31c45998d5a166450f8f010d5e2b043598abb0a760e241c38193033207ec4ed80ef0b162342441c5510d661ac42ae81e90b05166635886ad157e1abc56085e30b3238ec62545999c761ab43598abb0d5e2b042cc86b1157e0b9c19385e305263c042a8818911061a8c14d87410d961f8431c84ad150a005c2a181a70afa1e8435c87630e3e1ac43568abf0d5e2b042f18b19064e3c042a888830d662aec29d8389070e160c2c081cd03f607a41e680ef183623440d881b304be3b841d583db18593c0635686af158230fc71d8efd988219ec77dce69188d1e7e3cf85429db700c452c4eb98d621ab455f86af15820e0c1be85df0bc60aac50f4aa78e0e1fdc37f4a6393e6028c5534a598286244a52bc38306fa177c1554a3b804603b251cca630cb62ad250cc38306fa0aaa4ebc00d0461162e0a282150b4201d404a8b5e8b13162c2a285889267158c62682b518311db631c83d50fce180e3e6876c8bfb180c2a385fc9193005c0088206843b0e1c1c181ff040a003c7114089811208743e3c5370a621202270c1fb0349022635686b314ae1ac452c8089147215a422886af14b61a8c29885df09c215342c085490bf623244eb82590b420cac2e487c70d961fd434284e71db624ca464c4e10a9a1ac435786b3011216042a485fb0aba162c2ef86ad070e0e0c1be8ee3032600bc118800d1192291c48448c980da1ab43598a570d6229640448a390ad212b422886a305da18e43f186cd143205e437589330102232412f80de943301b435686b314ae1ac452c8089147215a425686af14b61a8c7838a190b3e23240428a3a948f14dc1c48383027e3bcc4ccc0f100151fe609f877b81e2197a270c6ad0d66295c3588a59011228e420ac56917b9087635686b314ae1ac452c8089147215a43578a5b148e17841b4865917ca275c10e85a1187d0da61d18eaf0aa6310210ec6b30d621abc2a685f90a921602044c6ad0d6229643598a570d5e296c2708a3b0b3e022452385e1189602d635886af0aa63bf2044c53b011200bc29b80b507de159c35686b314ae138451d844d0d5e296c2cf84e30d622964351838306fa087403684150ef21dec36586cf0f8e1fe42e4836904b2097434289d71332177c2f18efa816b0e5435686b314ae1abc52d84e11476167c58b844d09c6022401786b114b21a8c1c3838307b63c0461f856b1332081c10285630396087403684151d721de436587930a4202d4521c229011d02d6356853b07120e1c07680b7016a290a10ec6ad09c228ec044802f0a760e241c380ef043a2322780c6ad0d66295c3578a5b09c228ec2cf8089005e14a41c4838707060df41ba802500520edc0b98743177a293c4ac8105121113861c686ad0d66295c2708999011200bc3578a5b0a6e0e241c18f010b423c0c4eb4f018d5e1ab452d86b114b2291c2f086b314ae13844cc856b187e312c2a68f0089c3022401786ad0a6e14c41c4838306fa13841c68a47173e050c48480f502a624ca780c6b10d5e3bf62eb85f89d73022401786ad0d62296429b8389070612bc7804a198d5e1ab452d832d09ce05ec3588a590d4618e43f086cb0e0e0532270c6ad0d66295c3578a5b0b42275c7868089005e1ac452c86a30a6e14c41c4838306fa0e3452385e10956138450c85670c721f84365878d08f6050c48480f51d71286635786ad14b60e3452386b114b217841c786b314ae022401785a113ae0e1c1c182070326180c2e08c4081131ab43588a590d66295c3578a5b070e0e0c78585670ad626640448b3d040e16842cf855713ae28ec0c9838d1432)) (q (ReplayFast.packedGroup 6 0x156c2a88b130b022bdc315810515b202845b641df8d5a1acc46c8009000a2aec48f817900da273c018825b053a056c0ef86cd0dd6037c06b8449012e2b643158abe83bf096c01886ad0d621acc58682ed095e05e4351853b0a6e1c0439687e3026a040472583ef0ace077c31b81ab0c0a2c62725c009000a1acc356852907120dd4315802515b22c840b980a112f10a7635686b311b2273c12d8abb123e00c43588b0d05da12bc0bc806d0a6e14a41c483750032006c00f817312f20a7406f86eb0d9a1c0409a8105093e2bda14ec6ad0d6614ec2948449088e2b6208dc6ad0d66236408d829d089e1124229804315b22a7400280090c5614ec294841d0881046e35686b10d662c3455d891f05da12bc0bc86a3070e0e0c128825b04ae283c4e789e10372046c09b8b230e0a006c00f86d117161fa41148b1903fe18142b38636853b1ab435988d9000a1ac45868abb123e0bb4257806d0d5e2c3c1c383831c9600bc0198031153a273c75a85671dca07f408d89e1011e0a742f0838d15cd0a7635786ad0d662c3c19581890d622c3455d891f05da12bc03686a30c721f8436587330435046e0178383070e1ab43598031139e3b940fe818900662a7475a85670d622c3417684af0d5e2c3c3518eb91dc628ac2f1811b05393b9635986ad0a520e241ba8023004e06e45b58173141e027c4bc4eb98d5e1ab43598b0f0a620e241be832d1d37054c4a04e4b82f204dc06f87010fca1baa5c1c53b0a6e0e1c1c1820507de056a58cc6b30d5a14dc294838306ea129416b8b1795ee041c0444b138d661ab429d8389070e0ef400f83b715b203b454e88d9006602845904abf8d5a1acc29d8387071203b446c85290892113c56c8043083a110a55dcef3155e03c455d800a8e8b1ff43a24abb8a6e0e241c1800d02852abe1c483830a6e04fa555c7e90f361c12468c56d11a12a16613842b1869298e011800a829f0cb40a74a3b8bc63c2249ccc1b177e0e0c1ba82d718a20ad404449138d661ab448985691271244e35986ad12262a7250fc38707063b2a395c56b0e5527ce36786ec93b71ff438647d58fde1f524d7c5550bf526a61c3837d011a08c2369cc2b09123132024c6b30d5e1ab402486d3161d25a607788d8927315bc4e749218aaa069a489c56b1351234601a8b388f972484305891c8f93182c57b47438d621abc3568b110c162bf2369c5a313c51a0605880b3044328542da8ade80931acc356804883c30e1c1c1837d06ea0074013874282b71acc35885890d5a2c3448f89cf153a15bc01b8b388093167c2d289e08087010c36985df047601b4110856703c21ac43568abf0d662aec351853b0a520e1c1c180491de6244c0bc84af0c721f8c36686eb02b61a04468825f08aa037c06d802f012e07f401581b9088e298a0adc04904421b4c2a686b30d5e0e1c358838306ea160c2a4855d0ab217ec0ad82d704ea008472d415b86fa1b4c35882210a9a1abc35985830a921ab455d89af04ba2afc2b385df00861a8c0248ef3122612bc31c87e30d9a1d5c0bc80091582056c2d089db0a620e240448291041227cc0a9834712720cb41b5404984421b4c2a686ad0d661abc02486b1157e14dc294838906ea002c3e485830a92156c2ac85fb04ee291c0788089122605bc24f8969155e040c3058bc28f9301240f086ad0d662aec3578ac102b616844ed800b04421b4c2a6837d070e08ec358853b0a620e241c185d70bf6054c13b808d07420fb407681fd048a3b92021c6ad00921ac455f82eb05ce0b844d78a1f0112010c3a0c27700151b4e0f086ad0d5e2b0402486b1157e14dc298838306fa0aac5238481143e244c55585e31c951a0629d8389070e0e0c01f8a3b03f9046e31c87410fee1f82021c6b10d5a2afc29b838305da0b8448980890086046c751415b83c20124110815b1d72312c2a685c987da0e820adc15b0092266459e86ad070e0e0c1be8375177a1d0c4898131173d056e54285c9004e008c0ad45c9967a078460086ad070e0e0c369415b8442159c35986ad157614ec1c3838901da234412f86a308aa17243e586cf0f2e1d643e486cd0fc62e0c58b86b1157e1abc560852907060df41ba8bbd0e8605cc4898969095e0bb40ae815b0c721484340836a950b012435685370a520e241ba801f003600645de817312d2291c4898105093e2aba369c1fd1832073c4d7423b8d5a1acc55d86af15820df41c381e10462276c2d08be0809308840f086ad0d5e2b043598abb0d6214c41c4838706fa08ec369823113b616845af8b3d02ae24e403a88d1008e01242c446d3847608842b381e10d621ab455f86af15821acc55d86a30a6e0e241c1806d001a3ae459e8b130286168448989db095e0bb403f863911a21fac12f845501be1b4c378423b802a08ea52cc5d70a9508ee017838703c21ab43578ac10d662aec29d853107120df411880ef13b608ec468472b80622ce2110c6b10d5a2afc3598abb044226bc2c5c56b17b908860f08221070e1ab43588abf0d662aec1c182070b161054542458b86fa0e1c0f08231001a14c41c4805502a60232110c1e10d5a1ac455f86af15821acc55d83870706276c2d08c3f0ad215ac54289af040e015402788d10b1624e40478ef083c31ab43588abf0d5e2b043598abb03c2004c11089af0ad61cac4ed81a50b42) (ReplayFast.packedGroup 6 0xcb40bb86b1161a1a8c08c8115023e04744bc808905c20d241b586ad0d661c3c0bb80450a7614dc1c483870706050c06c88d901d6025c0b040d98d661ab412d89cf0096002a069c7550e1e1bfc35786ad0d662c3c1968177008a1ac458686a30a760e241c382e7015e247c06c851d095212b457b8a9d155e046408f897901120d241b58169012e03ac46c80d30d661ab429b838306ce096c06789cf02d2015c4bc81191d45034e35686b30d622c3406c84ad153a12a457b851d0dfe02bc48f82e70eaa1c3c3578b0f065a05dc02286a3169a046408f897901120d241b5816904b6034c4e780571639045e0288053122503463c9870f0d5e1ab43598b0f09ce05dc02286b1161a1a8c29d8389070e182c044811712f2140c2908163012e034407588d881b31ab435886b3161a0b9c3578b0f0bc61a8c3f086350c721bfc057891f0a6e0e241c18143027e013406c811502262bdc3058088809b0134025891281b33bcc00540af85ce05dc25780f30265011635786ad0d662c3c3588b0d00da2aec48f8179095e0bb40228a2b015e266c0ef40af8d661ab455d891f089225e40828af7020202bc29b85290d7a1282022c6ad0d6600540228abb123e02bc35e800b01e209dc06c84e301111b1677b8ba08d7b1ac43568561059e176c312451f8f9a1cba271c6ad0d621acc58685370a522f0c25087c888930114726829d8a520e241ba80f102dd077e4a084e701e6053c5538132815f011400a89990d5a1acc55d891f015e011400a800b0d5e2c3c3588b0d0a620e241be80d91456178c0ef86cf1741077e55d80af0d5a1acc48f8045002a002c06c86b10d5e077c11bc5530bf5077e35986ad0a6e14a41c183750ba60b5c2508b1681b31acc356852907120dd413b808902de040c4bc40d79836300c0e78b3e815f0e1c1ba81df015e092205dc54f0b0102be02280bb0d5a1ac43598b0d1576247c17684af02f201b41c38383012e02bc017800d01c204d446c805900b61c041f186cd03fe1bac11480d704ae2782057c045017602bc0098229001603642ad85510a96087e13f81a881b32c9c5d786b30d5a0e1c1c18bb9040a03620efcbaf0d5a1ac43598b0d1576247c176817900da1abc58786a3141e08e411b823516da077c0578189045227841958ebc81b307544e740bb8d5a1ac43598b0d1576247c17684af02f21abc58786a30a6e14c405d802f026a1c1436887e901b2159c31c85df0bc2120457340d98d5a1ac43598b0d1576247c17684af02f202ec01781350dfe1b2c3998707175e0e1c1c18bb901b207fc7778baa81b31ab43598abb123e05e403686af161e062411489e10656086c10f82570092236402180831282139c0a640bb86ea03641c38249017503665d78bb315761acc35688af053a08cc06c8b83015e004c2a88229034a07340d887210d7a1f042dd858d1779036604b80450d5a1ac43598b0d1576247c17684af02f201b4457802f001a038409a88d900b2016c38081cd079a1b340d886eb0e4a036436284490ed20ea214ec6ad0d66283c05d81df812e1ab435886b3161a2aec48f82ed095e05e4036802f01c204d446c870104a21b3437580d6817702bc114820e815f2c9c5d786b30d5a0e1c1c181fd1756073c4e740458d5a1acc02280bb004a008405880b315b202bc5d9842b176a083c0428406815f1ab435980451576247c05d80af12f202cc56c85050162283c1a680250032008c5c185670042025c3588b0d05da12bc0bc86a31632181431b87df0daa1c340b3411b84ea28aa05dc6ad0d621acc586853b07120e1c0768041007e244c2c48bdc808b1ab4359838706ea23640ef80bb005e006400d801f003a011454e84530236159c14e8249141d0a7635686b30a520dd41c4817312f21ac45868abb123e0bb4257817900da1a8c128809f01be2db43758b190d9a18143f1863682371ab435988d903be02ec0228a9d08a600740178387070607fc0c486ad0d662aec48f817900da1abc587822913c20cac12b821b01be1ccc3fb86e88177077c35686b311b22aec48f829d01762a74019811b16422ccc35986ad0a7614a4223843315b1046e00486b30d620e1c1c180210046087459381fd163215442ac85808177077c08d86ad0d66236455d891f0a620e241c1837d1d6a159c27180970042008c05d8ad908922afc50780b912f2147c12b89e11dc628ac367c0f31d35147e35686b10d662c3455d891f05da12bc0bc806d0d460e0c1ba80db0dd61b3c36683490a3d2afe35686b10d662c3455d891f05da12bc0bc806d0d460e0c1ba825101b61bac36786cd068e147e3f180890c6e181416b40bb89c6008c04b81df1d6a159c35686b31576247c46c811b0d622c3417684af02f201b43578b0f0d4602ec05e8979141e0d3412886cf01b6035c28f844f0262010c0b4838d0e1a2b9c36a85e10fbe18e2367c6ad0d621acc58682ed095e05e43578b0f0d460e0c37586ed0d9a1b3c3f187590c720dac2f1832b14563b8c4f044e38d5a1acc55d891f11b2077c14e853b157e3b7c0ef86ad0d6623643588b0d1576247c257817900da1abc58786a315b2392c50780a304a22df406d843108561bb45bf86cf083a1e5c02184e30a41392e1c38375162706e4124429d8012001435986ad0d6214a41c4838707060dd40148025005605cc10281fd12f2))) (q (q (ReplayFast.packedGroup 6 0x7f2242c4a50235014e1c4853106fa054c029441589162ee2029c6af0d5a1ac45888045071214ec1c384151de6248c029851d090a2a8c0778eb511ba162e39589d480a71abc35686b116221054779892305da250c2ef80450d4600bc02984511545121635686af082a3bcc491800512860e2429d8537070e147455183ef090a0094076808c8a3b1ab43578ef312461ac458882ed0bbe011435183890a760e1c2b48451173600cc09888dd14862ee2247c00d0015105635686af091e2a8c02286af0d5a1ac420a8b10891f1ab4357851d145a250c3588b11008a0e2429b838300a6050c4918049002a12140498a1f0b162752242c5530d621abc35685310a520e3420e8ae90bf203d42ea8ba51732134c2658b0880a71abc35686b11622014c17582ed13aa015c491405387ba00bc2ef86af0d5a1ac458880450d4614dc2948053124612bc242856b13aa015446e825f08aa1a0c31a8605093a2bf42478ac1071a2ba407a861d172d123e0bb84e500ee037c37886ed0ebe1f343ce87030a42123c09a4683808a115412f86af0d5a1ac458884af02ee1f8c3f487e50f361bac38280df026e01dc07a8ac1071a2ba2242c6af0d5a1ac45888053124612bc1ee802f02ee177c02286a30a6e14a45cd863901ea1f8c3f48ae90fca1e6c1c687950e0a2b0409a844d09ca04042428633893e2bf2029c3dd005e05dc2a985df0d5e1ab43588b11008a1a8c029805711ba275412f84550ad6309c30e8c450c66174c3f185f90fca0e343758ac100ee037a30ec6af0d5a14dc29486050912127457e445188a215a4256876c8a3b154c35886af0526175c2fd44e3842a024a23dc0f502a6250a227c627023511262e9854d06cf15642a542e78afa152a11dc53b0a5211120efc0450d5e1ab429d8537070e0e0c10383ef13aa058e4688aa281a7034c021416180220f741d0411b8d5e1ab43a1811b15f904ce0bc82ed095e04cc555863882bf1acc358855b0b05056e1ee805e829f1ac435687ca8237041c5e140498d621abc08d8e3b0bae052c2a285fb0bf209ec005804d17c201241cc823a8297154c2a5411b842238ec02641178ac60922088c43d081503661ee805c81ab011435886ad14fe15ac4d0404d870e0df411840458d661ab4298838906fa011402681571281034e0248b5e81a30e1c1be815e809b013408080450d661abc356852907120dd40b7897901a22c0c27f8b5101b2247c081808901a603cc51580d517da09d433940d58d5e1ab43598b0f0cb609d453e40d38d5a1ac43598b0d05da12bc3578b0f065a139c0bb80450d4614ec1c4838702961c1c36586ff0f2604dc290802f01aa25a2068c04d02021ab4359853707120e0c06986ad0d660dd4294804d02020e240b789790d5e14dc298810502062bdc04480d109ae128430e867081b301340808aae81a704fc48f40d18d5a1acc1ba8529009a04041c4816f12f21abc58786b1161a1a8c29b8531095e0bb4082810315ee022425084d70c0a193c06885e30235034619684e70d063c1431a404d8222013436580450d661ab40688b4d022e197c06980d915ce0e3454e4117808a03c45a640d1822e1ab4359804506fa0e1c068823113c214ec1c48075043223645d5877b01dd045e35686b301a2013436587f50d5e2c3c19684e70d622c343518a3b0d0a295c515411181a2011435986ad070e0df4021823113c2012403d8b5e81a30444068804d0d961e3435786ad0d662c3c27386b1161a14dc1c48383022e0e3457385e1095611ec07a87f9123d045e02686cb01a2045c29b8531029e177c240414f829e011471d8b62829f1abc35686b3161e010c196804d0d961fd427386a30d0a1a0c2c788af0822150c3d086b90f7e2f6420384230b71045e00786af0d5a1acc58786b1161a2b9c2f084ab022e1e34273847a822f1acc35680f5022d0446068800f022204762ab83a2823301240214117948e247a088ce3b0f8d034635986ad009a1b2c0698ae70e0e044406886ad0d660e241c185370286247c0798a2b0a760e1c02280ef11b22a740ad80d9032601d44f041118d5a1acc29d83870712011407788d90d5e2c3c2738177029e01dc11d838d153a1ab4359853b070e0e2402280ef11b214dc1c18143164600cc48f40d38d5a1acc3c686af161e139c3588b0d0bc212ac23d86b30d5a14dc1c4838301ea034a06cc6ad0d6614ec1c38389008a03bc46c853707062c7401980d38286247a068c6ad0d6614ec1c38389008a03bc46c804d0d961c1c3578b0f065a139c0bb838d008601dc0a6404d8d5e1ab43598b0f065a05dc02286b1161a14ec1c483870dfe1f840698a2b009a247c25782ed026a04cc01780f501de2b9c46c80310066273c54e80d10312064c4f0807504ae0e34021844f0ef90346351838707060df415582070bbe159c31c404d8a6e0e241c1813f0fc2011435686b10d662c34351853b07120e1c06c8af70952013446c80ef022e014402989cf0b120bac5ae80d10c6d013635686b10d662c3406c8af7009a0bac08889ce809b1ab435980d31456036457b86ad0d661a8c3f086b1161a12a429b838907060df40a18a47001e013415585df0c7104461c483830a6e050c77986ad0d621acc58684a90f261abc58784e702ee1a8c02b804b153a114c290850312f2044400540d98d5a1acc3aa86af161e) (ReplayFast.packedGroup 6 0x2c4402281630ad627541ee80d1002e00fc1c485370a620df4523848102be054c4918ae901ea250a0b1c041004a0f74068801716721abc35683890a6e0e0c5cd8143124604c44cc8bb881a31abc35686b1162201141c38383040e27542b5815c81771acc358855b00a70f6c05d404180a603441ed80d10082014c35786ad0d622c440228387070605742b589d507ba081a068c0410d5e1ab43588b11008a2a8c2b480d102bb00fc6208bff0d5e1ab41c1837d0441034635880530d66156c05d404180a600fc35786ad071214ec29b8531070e010446e80ed001e0f7404ac48102390106029809507ba1abc3568095001e011406580410d622c44551805d0ad207ec5ee409580a61abc35683890a6e0e0c0a1892301a201b4009815d15460254591803113aa0f6c0afc03f0d5e1ab43588b11070e0e0c36286bd0409025635786ad00da05745518389070614dc0a189230196014c3588b11008a266c1ed80950b15057635686af07120e0c29b814312461ac4588815d0089034635686af07120e0c29b81431246062402980450a620df40ab81df128603d40798ae9145a155c068807500ee278c5608193071a27540af816281a31abc35686b1162201141c18375163a05740188aa313aa0e345aa80d280a700fc35786ad071214ec29b8531070e0e0c1be805301da2374068814302ae248c4a181df01ea120457441df96922c8c0668b6a826b107404640d18d5e1ab44cd806d0a760e1c1c4805301da23743588b11008a14dc1c18143124600540ae8aa301a200c44ea8095026903460298b2101a22cca0aec4af08aa097c0bd85690066037c1ea86f10ebe1dba09acb6b01a22e5a029c6af0d5a1ac45888045071214dc2948375005e05742b4856b154627540f0805700aa248c46e817905da12bc22a805301be1bb43e68703026a04040b9897b020a18ca04ac03f0d5e1ab41c1837d128603d40798ae9145a0e3415581930129014e35686af008a1ac4588815d0ad627540ef81e700a5077e03680450d5a1abc3588b1102ba15a4551856b13aa015c4918567070e0e0c0ff81df007e1abc35686b116221af436241df807e1abc35683890a620e0c1be81570556250c0798a2c82bb05741f681de84432e6c15582971459078602286af0d5a097412f89d500aa23720aec15d03bf2e0461380d18d5e1ab429d8529086603420aec6b10d6616240f880538a7614a41c3837500a504ce6258c01052e2e7a068c44715bd010629483750082007400f853b070e014e223824901a1010635786ad00822a8c1c4853b0a6e14a41c3838306ea03b446e8053005600a40a08173124625ec0198b21013e092450a4053808a1abc35686b11622010455185690a7614a40998b81184e014c61a8443085a2b7a099c53b070e010435986b10a520dd42c484471626034635786ad15be104c02240538d5a1abc29d8387071203b446e80450d622c440208aa30ad200145c08b3903be03342ab83a1083a2d72020c0410d5a1abc0298ade815f1e6c37740538012001435786ad008a1ac429b8529070e0dd42da8a15049207840de80270056248c52d8ec9090900fe35786ad0d622c4402286a30bbe014c2b380af1de6248c0bc82ed095e18e43f187e50dd603440368133007e237412f845501be00cc0188aa313aa010456f8e4b0825010629d85290766111a01fc6b30d620e2429d838701da010401f85888267034403686af0d5a1ac458885df015e3bcc49182ed00a6159c35184af0c721f8c3f286eb02f2011404b811b0d02237208dc25f08aa036a068c6af0d5a1ac458885df015e3bcc49182ed00a6159c35184af0c721f8c3f286eb02f201141c4853107060df40ab894301a2237412f8455023604cc04b802301b6037403a8077006600c44f18ac115462754771838d0bf904ce02286ad0d5e02bc06888dd1de6248c29d8529070e0dd4099815d0052009c22382490441104e2da8a1482bb05740668b6b02622db20aecb4902622d32099c6ad0d5e02bc06888dd0236011422a837d0a620e240ab89430d622c442ef8ef312460bb402985670d4612bc31c87e90f361c143f187e50f2a05e4294837516422c74591813502920404290817302ba25ea08dc04504be1a8c35786ad0d622c442ef80af1de6248c17680530ace12bc31c87e30fca11543758179071214ec294838706ea00bc00f801d0036006406e8173088e09244bd8adf01562852068c3890a760e1c077801901d502be02980af07da1abc06886ad0236291c491411b815e1ac435786ad154600bc2ef8b11008a1a8c176845081a30044057c6af0d5a1ac45888389070614dc0a18923095e0bb42ef80530ace1a8c31c87e90f361c140bc811b020204d428e87e30fca1e543f087f70ef214ec298838706fa04cc1c68ac10826055c077894311ba02bc0188077145a275406880d28827011422686af0d5a1a8c1c485310a520df4036815312861394290841307e213542648b0882671abc35686a30bbe014c2b38389070614dc0a189230d622c4408d8101026614c41be847b15d1046e08d851d0d5e1ac42a985d7072a17e208dc05302361a162ad86838aa6296208dc6af0d5a1ac41c483830a6e050c49180530aa614a424f85d70bf6187408d874114b5187635886ad0ab2188a28ec6b10706014c2a986b3070e16242c0855d1566)) (q (ReplayFast.packedGroup 6 0x1ab454b8a8f0ca62a520aac5290a62135c05885490a8a1ac435786ad0a6e001c078849f0c4e0ab41408277042617ec119848102aa102c21186cd0f7e30843b783988f7f3a3c70446cd8a8a0f341d143998d5e1ab4366863314e6194c53841558a6e14a424f853109ae14ec220815518422f1461e848b1dda1654491415582aa1dbc70487270ea21f141cc85f78856122c5da43998cae1abc2df858b0c6617da0aac6b30d5a1b343198a7314de16c453240b181622f420a9c7d70f8102c65f480b10a5203c43df8bed0cc614dc24e86ad02a61b34319869114e5054e05880f104f614dc29885490d5e151435885fb090214a424e86ad17da1efc348803f12722b842f38a2282330ad42468a4881632f44294853109ae26142b285490a8a1ac4357838306fa0dd4058840b081202f4005898107320b5c2fc801701a70aac14640b1930a2fb4294853109ae14dc24e83890a760df4220898b131208240698e4d000a02c40a9808a81a71ab41c4853b0a620df40aa842102321a4421589df1276034c03d8042931315244c4498b987610ac2658ac30f7e0084726898a930b2f44294820f0a6e12745f68be9179a1a444c285490d5a0e0c1ba802100320b5c3df828d089a02247718995835a27024b4c6b30d5a30ec21584cb12d1263e2b689c49317307c61d8b67030e165c26580671c7126261c1837504220a4416b8021130b196400549838b3e010a08ccc3b186e1a4408c49818d661ac41c383830cbe0e4400b81fd0b1125e62c98e2092d715bc56a49699c2627da366c6af0d5a1b3453649438cd6385c3f849418b26248e0c38e1c923f1acc3588a9915fe15bc4e147438d661ac43a14917830e3baa32ec6b1043a1ae432e87c70ada15ac52f49138096050a3cec7bf0f3a30c23dfc4890f7d237626284cb08162dfa46ccadd13f616cc56a46d58d661ab436a89f48ff308cc77547f5947a182456347e38d661ac4579860914951f8629b853109020e241c1813f0a5212746188ba31786314423c848b12d6291408189168f97158c0cc82cd03761cbc244879d891a2eca397c6ff0e5e16cc3bcc6b30f3906660058549070e0e0c14681c303321de23e4c2cd02591f1e37f86b30d621b1432a865d14f615bc52e46c58d661ac435786c48f2b1acc35781ad0b66273432989c28f1b1e3437f86530d221e5437647bf89162f0a3d4c5290a6e12943568c27188a2ee43488491008a281430a85b50fb63a341d647338a5214dc25286b31866311c62a8bc509221ccc3cec9bb1cee2a423c6c78d0dfe1a443cacbc3091630c237fc6b10d5a011448986ff0ada2a823c6c6b30e821a4461884730f061fbc3b183ad075616c473b89ba8efb19ac74c84728ef30044766476f89162eba3b4c1b50e4a1c9c3c887510ed21f141d485bd0ad215b4718472f8d661ac4397476d8ad615b44f747558d5e1ab44c589890ca6260a3a1ca0b130a15bc4f647418d621ab40228afb0ad62702399c5c1189d1cbe50189810ad62802395ce5f08e51c3635986b10e1a295451a856b146d1c3635986b1132a265c2b4898e8e0f395c0d94705801e0102381ca4b132615ac5264701936626d42b489a28dff1ac4356891313a51bc634885be889b1ac4356844c8ddf1acc35889fb13f215a44f546ed8d5e26fc73b8a948dab2b2c2d98ac4889b113436a86090c0e279a36ac6ad0d621134044860b14091b463f787be8d9f15a44de46cd95de195457846cb8f52150a362cb0b139a15bc54d46b98a7614dc1f78681803239e231cc6af011228bc3298a308c67198432d803e8c3b162c56985f78caa2b422f8c42b185517262a280150741162e35786ad14ce29ac3298a688a3b16dc2da804489cb061c53b44c9808a16d450444858a86386c1d4406393d62a2c2d98a8680c3018c002806088f717c42fb854a88a309ac075444f8a1a1a82226c9e91c7e280a221c46b04e603b2209c3410d150f5623084eb0a7d088623480ea82af05fc0ab41e1825a049c00d82f90285077e2ec836682bf00442a785c88283148c2938420826f12cc288845b0a7d03d61bf836f022d025601080c08083006c4cc403f808200fc35786ad0d622c441c4853b0a6e14c41c3838306fa004400a801702ae03bc155814312862374516892301e62e8459185e500662ba41ca8aa2808303d400586ad0d5e0e241c18041004214dc00c81411246008c04a80bb0a9e22cc35986b106ea04dc15682d70ab2176c2c185810c3a07341e6848302be077c0ae8baf02622cba0efcbb302622cca0afcb93172e057674081b2826f1ab4357838907060104010853700320504491809501761ac452d844f0a6e14a424f40f581ea025401f86af0d5a1ac458883890a6e0e0c09b8ba107da050c491815d15d21794516827701e20a7452d8b8b020625ea07ac0950d5e1ab41c48537070604dc1f681431246057457480f51336250a09bc0950a9e00fc29b853109020e8a04ac041012e1abc35686b1162201141c4853b0a6e14c41be809502ba2ba4255815f0ad215ac55189d507de015402b802f03c22374491817b08aa037417686ed0f9a1c0c23d813682bf2e6c35686af02ba2ba401f84791881057601f87c681a310841cf409581a2011435786ad0d622c440af8aa30ad200fc29b8531012a0572068c011002e03420b1c2450425057e35686af0d62) (ReplayFast.packedGroup 6 0x2ac45d404b8a6e14a40258561093a14ec0268097088e1524733872f042606fc148866301e2102c399879d0e0a2fb2397ce670a6e14a40258561093a14ec0268097088e1574359853109ae102c39987590fc608243d4878d0f961b4c49d872e8f531c143d48c4e8fc714dc294849d0d5e1ab436a89ff13fa27dc32987ca8eb314a429884d70a6e127435986ad04661b543ac87ca8e271ac438947e18b6625aa380c6b30d621c02381c6b30d621c0a3e5cc330912315235ac6b5183d1ea635986af158a2b242d089dc8f1b309c2448c448edf194c629476d8d661ab44fa8743940216c4502404b809a025c1ba838700960924294853b088e156429b85311cce135c20587330e86127c2be876d0ef11d0e026804b0a5214ec04b84470a62399c1ba83870492084c26b840b0e66152435886ad0c4e381c3a182d104ea1dbc4fb89e51276314a3b7c76f0472303a3b7c2390edd1de6294853109ae1acc35889f913f627dc4bf893b0ad6311a3b6c5290a62135c29d8097088e1acc3568239181e308421987599276384a3a1c5290a76025c22387330da91c4e3a1876d130e15a44be404b809630c402680970a7614c4294838706ea399c62a84470492135c20589688e0b14c429484d712711ad62448c0e8afb0e1c1c181ff0e0a08120a7c6b10d6a053a025c5370a52127402680970a8a14ec298838706ea012c7338565088e092410782130452196426b840b084206643898275034e15f41d04733885e10cc6114199812e0dd41c3824907060b5c0cc471381e2013404b8549071214dc1468edd03c11b3e15a8ba88d73303c15a8bb2835b1ab40d68995179906b63588609179a06b44de404b809a025c1c383750492012a14ecc21056a2f12025c5370a52127402680970d661ac41c4838707060dd41098e9d1dba0a7415682d7050209d42b286b9079a16240fe801b0082012c09246b98a5214c426b853b009a025c223840b0a921abc2a286b10bf61ae46078c23185a08e421789e48d7301342198bcd04721efa35ac6b10ef239dc367429d8a5214dc24e804d0333113411c8bcc809b152435786ad1ca601320a7c779152615ac4d240d5832202c62a18ef50e250136298852909ae01342b085630a6e14a424e86ad0a7602c45c48b7d088e2e1c46e869109122bc2058c04d0ac2158c29b8529093a157412280230162066435c82cd03761ccc06a878d188903560cc82cd055a15842b185370a5212742ae87cb0f5102c6109804d0ac2158c29b8529093a06ac2a485450d621abc003828104f60a7407885fb148e1f8422680b10b661a443f18489186502c635686a3007e0114044814f04a60d1c0bc82df047a1cf43e687590e960dac15b8327020e288a026c5490d5e1ab4729866301620134205843d16e101365f680b10abe03542ad86b10d5e164c49d804d170e311460f821d030e24cc35a8c5113020c0c32a8923138e15ac58246b5830e152471d86b493031054626404d81aa02c449d8b710d22164c2ad86ad004a08740058933139230544c0898504ea08440ce8bff039e2ce4006804c930b1ab4454803f0a92151435886af0bf6289c7318c4093031a442c985490522022418187c50ef924ee2658bd892671ac43568045160e15ac4e446398a6214a426941198c7218cc08c47c58d621ab4348860b160d046635780890c72195452940d581622dc45e6855b0f8a2f742af866301e20e0c1ba82d70a5214dc25080d51266315408c8bc49267248c2e08be08d6b1ad460349238d661abc0228b010caa29d206ac55f0422156c2a485450ff23be45f6863301aa247e3488be88f8b156c5ee86630a921abc2a286b104f617ec29b8531090203c414e8009000e1f1410480c907620e8a3fccbed0a6e14c424086b30d5e2f842e080450d22194c5d18c5108f22b923e2c55b0abe1514294853709420e0c1ba82d70d660e1c0d481ff0ff21f142e0804514a2270c575860d1cf91f162a286af0a921ac42fd81330f8a285a3fccbed0a8a1acc3578be10b82011434886531cfa27323e2c55f12662ef2058c5490d5e1ab472980b08f2b16347234769898a11ca058c0b116e11c6e0a987648cbb17844db4621802e069220ac5930cf61c6c3348e970f4502c60588bd082ab170461540b18a5214c426b80b102aa2fb42ac86b9043a14dc29484150906188424f865d0f2a1da42158bd88f2b00841c485370706102c05f865f0286048a3b4c5930eab248c5e6472f8b822b3232ec6b117ba17dc3aa876d0e8517de37f870d0f2a2f3220ac5590d72087435886ad0c4e0ab416885f70816108c3978213073208cc3b784150f7e19743e386330ad2263a397c6ad0d62189c16882ad0ab2152413a8e070e5e1dbc0c38593082a1fe42c981870ed21ac435687c5123e16cc01f86ff160e24ec513491f8d661ac43578b01123e289457f893b8bc631023e2c7c50dfe2f723e2c5b30ca61b145ee472f8d5a1ac431382ad0ab21b3411986ed182a30642e087788ddb3a0c70446cd8e5e2f722fbc3750a520e240b7853b08821bb43b786cd046617dc70487270ea21f142c986b10f7e2f742de85690ada26d2366c53b0a52110436640638d661ab403146ed8a7614a4220827712722a1437686ff1cee194c4dc49398d5e1ab45648acb0ca62b0a366c545041e0324063800500323bfc1d042778d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x195c2c981870a861e843f7871f032e15b449d851d085638243e28c3a832f1e8c3eb87f10b260c0c49d891f0cd5055610a8210829f065c0a78c0f1cd21af40aa473398661ab429885291846134c39984cb15a51d66166816e8e87091401180c88e831acc357818517ea38ec60d8c190cf61c062e088ac832f17dc0cb458b899639ca0cbc1970b151b5636a86b10d5a1ea2366c0270f911ad629885290c9e134c29b849d0d6a304421589388ca3009c09641978a6e14a424e804b07120e0c32881970f3a009c16680f102521c040e441978096194436987410a9614dc294849d0c9e065c3318398832f193c025853b0a6214a41c3837d09ae102c2048447071e091401186cd041e072c0cb82810462021e043800a8e83194436985290c9e14ec3a08213048a111c331840a8e83012c29d85310a520a0c26b840b088e1c16122802303951b4e29b8529093a012c1c4853b0882195c3ce8027059a03c40e5812d048a3b7232bc5310a52193c26986ad127210ac61d893b0d222bc2328c5370a5212740a783870706305460f86b50d2219443a0863103fe38ec60d46518c9e1ac435786ad0a6214a457c8afb0ca6135c5764633848a008c2a5861d8506072a0a7c14f0b1739a45f641ad89ae102a0a7c6b1035a151c02586ad0c3a1ac40d6854700961ab40a786250c46120c15681870b2618cc2c583ac8c67164c0c38598843b164c3488942829f14dc294849d043a193c0d6853b0a62135c20584090846111c1c78bdd029e1e74078802104ef0e6c005414f875a09dc3b58e850356061c1c383831cee053c0d881ff0466065c107421d8d6206b42a3804b0d5a087430ec61d0c4a188c29b85291c1d18763278154843b14dc0d685470d621ab4025821d0c4614a470786248b171474775421d8356187407885310c9e14a426c893b0b161ccc542842b18762dfc348821d1265162e29b8529093a14ec220864f0d5e1ab43828ad315a21e34328858a8c3b14a429b84a50a62193c26c853b08821acc356893b0f3a24e457885b115d5162e35986b10d5a2b4c5678acd0ad616cc272456d8b1618cc2b641ad835a17de02586b10d5a14dc29487428be319ec620456d8d5e1ab430e41559862309c61981550d2201120d6cbd1035a08440d58375070e06b47348213049208cc294853109ae14dc24e85f10816108c05e80bf0ada31543e586cf0dda03c4745456d835606b4734821306ea0e1c12485290a62135c2f8840b017e02f421182330a6e127432b83990f3a1e34078876d025a087415684e50f8e15b43df45f18a5214c426b8537093a2fb449d839912461e342e086d2889b02242d98a4a835b2f4429485311cd2135c025854b05060a1c29b849d035614ec0d6844d081610241078423088e08cc05e80bf043a002c09683910f3a053c3678c44889b06b4734804b0a9609f414182870bae0c0c0d58187070e0dd45f68759127608cc124821d0346164c2a187a10f461fbc3eb871f0fe206c43348e371c6619ec36985f1128106b629485311cd2135c025854b05060a1c0d5853b041206b43f787630eb2102c2118edf07520eb410e83cd0f1a1f2c2fb8712835b14a42988e6909ae14dc24e81ab0a761e843ac840b1dbe08744bc8c55188e1f2c22681ad0e051d66294853109ae14dc24e853b08822fb44b4844d0a3a1d623b6c53b0a6e0fbc32c80408cbf0e1c1c187270cbe07f206ac18501a91d0e2ed8e110c491c9e02586b30d62153c2c146cf8d9e1bb2380c91300151bbe4a980a111891b5635886ad0daa38f404446d58c0e1834520457d871214ec1c380ed001a03aa20ac01d1cf10efe4ab80a1118d0ed63188612836b259405088ce83331acc38081990ade15ac54341998d661ac456a856d151106463e187d880c706140c8404d8f861fca025c1b50096156c2b1838700c6120c026809706ea092410785450a923be410983030abe399c2be8199179a311462a8c51189a061c3fc8414836b06d402680970096158c1ba83870492157c2ad85310a52399c26b840b076a08e43bc842f186a30f461d8691127624ca1dacc15183e304461084cb0d2224ca0dac04d012e012c2b18375070e0924107855b071214ec1c183b1077e06d40ff82050452065407586ee836b013404b804b0ac60dd41c3824900c6120c2af855b076a061c11c8713188a113415681b51cce1c9c62387510b261b2a1dacc15183e1bfc3488e9d1841018e02680970096158c1ba83870492157c2ad83890a7614dc2948383041e018c1da81ff040a08a40ca801f01d6002c36a87e308461db236ac3891db90ed60318423009a025c025856306ea0e1c124855b0daa0ed428e842f0e2630d42058e670cc51b56031804d012e012c2b18375070e092435986ad0a3a1d0a031c04d012e012c2b18375070e0924107855f0ab60e2429d85370a520e0c03181ff040a003c114801f001603ac3f086d50fc70ed4250811500b51f860268097070e0e2429d856306ea0924107855b070607fc11480eb040a007c00783b10ddf291c02d4063809a025c025856306ea0e1c124855f0ab61ab43f086d5076a018c60a8c45047227fc3488efa80c7018c35986b10dde1bfa3f0c04d012e158c1ba83870492157c2ad86ad07620eec0a78c15188a08e450286911cce311a377c7010fc21bba3d4c7f515951db63b6872f8146) (ReplayFast.packedGroup 6 0x63474381b0948b0ab4521c293051926f60e689bc947b007c2474a3b8a6e14a407884a08f6f1edc1d64a3788460f2c24187698ed2102a307c6310c1d28d674683a8946308540c64a2f870e0dd4012802b049119ae026866a945b164c7144a2b847206c2513c01f07912806003819d051d236650086b30d621ab446c4a258d923822511c4cb08e5287e265872a941b16c45064955830e3852482c905020a2552371c0650dc5285e6238691188928562d7854294270634507c7151417382c0d94a09933e28163aa85768dbb1b743b54a0383ce27fa500c51d0d661ac43568a0b0b62284a4ffc01d038d1c4e389851d033127ee4fd8b3903a22cba4fdc1cf03ae30524fcc2f50c9527de27484d893eb005c1d049ef84ce173a4f6c02b039527ae1b0817093d3154c23e83d9002a0e8a4f2c5c112d616aa2b9c6310ae5278e06480c313c3099407749df8f1211ca4eec489075927565dc8bb70715274e2db8614939f0ad40d949c98a3205c24e3c33704c20e2a4c2c6770ce213b44c249c18c6215da4c7c0170aae263c13883a108c63b524dfc4bd027d09b613685ce937b0a4c0d349bb83221c8a4ccc55d1331231e24688c6936b12241d549a389e210824d0c45d078d26660f481c6932f0bdc1024995854e0a324c7c0170aae1744138826d03490aa61548920931711d426284709313119422847ef87da1fba4c3c6750ce20d7c227498586761a324c0c2f50c9125fe0e684e492fb120c1d5497985fe19224b5c7b30f3d25a62a983a092cb15740f782c30391255e23185ce92a711742e74943879a0e724a0ce8d075524e629a84a0924717042ba491f88f211ba489c5d50a9a152a46ec47508e1233e01587d8918f0ad408747fd88ea1fe600883dd07451fde1eb83c68feb156c1ed83c68fe7073c0c647f18b321fb23f7c0111d5d1f662ad87d88fdb10ac1d647e5856a38223f1c1910ec51f863c987da8e9f1c443a747d987b60f223ebc47507491f4625a86488f9f153c2a547cd879a11d41d147cb87a20eaa3e4c6310bd51f1e3c985428f8b10b41fe8e2b07591f0e1d083a5079a11d43e0c3ab0f6f39c423747ad8552079449047ab8aae1e423d4c4fb0682055a3d3c3cd07551e96244848d1ae11e8e0eb818c8f431e2438c479d879a108c1e346e3819a1aee35d86e300f9052e2ea814a8f37155c1d247978aae005c1d247938f1211ba3c8c01703511e3e70c83aa8f1b1754748477f87ba007c02d47798bba03c4148476d8526018a3b1c61508e61a3c26286768ebf1a9c783475d85e23b120adc01102b5036600880d88ea30bdc75546378d5218da0a6c17702991a5e35286968c6b1aa431a418d830a06320c7c185031d062e0c2818a81bf05ec06f40db82f6036a388c79b0e21000e3a880028dfb1d4437e46f78ea21bda36ec7510db9115e3c884568dcb1e4437246db8f221b6a39ec7cd0e791d263f2874880d71fdc035475b8fee1e3a3a6c7f70e991d663e187d08deb1f0c37a47578fae1eda371c7d70dc51d563f787ac8db31fbc36c47538fda1f3a36fc7ed0f55150e3d385428a431e5c29046c78f26148222bc77f08ad0dae3ad836a80d71b7c03540038d8e000a0b2c17502c9059e0ba816681bb05ec06e41b3830e06ca0d8c187036105a60ba8168889f1ab422747378d623ac2209c6af082511460c184508443060c1104135802a04d208ec0170239046e0bd811a8e670614774472d85ee3b8a393c0131d2503be0c180ee81d3060c07440e78306039a076c18301d903ae0c180ea82a305fc0a8417382fa05ca0b7c17d02dd173e35985ce8b9b1acc2e645cb8d66172a0a1c181028504f60c0813c827f060409f468d8d5e1a32326c6b10c991a8635686a08c971ac432546498d621922323c6b10c8d1916358864482db05f40b6417182fa05c234fc6ad0d3d1a76356869c8d371ab434d468b8d5e1a2a344c6af0d111a1e35786868887060c221471f867a3aea378c36b0eae1b4e3f2872c8d9f19e433a46b986d61484760875c8d6b1d4c1b5465f86d61d7c3ae465781c2023a2fbc1871ca1162e244858a8adb150c70687c0899301a43d2444d8b261bc21c4c233042506be3fe8736829f39a40a741979c321c520a7c5f7029e14ec2988529035e065c32b804b071214ec1c3844c832f06bc0cb8c3318621a44356853b0a6214a42208c2309a61ccc2658b7d15a6091426441af8a7614c429481af0ada195e22381ac8adb065c6198c310d2215b407881af0a52053c02586b30d6214c4010800b09ae197c204456d98620e0c1ba82d70d7202220d7c197181e061c6198c310d2214dc294849d0b261ab429d85310882308c26984cb15e22b4c3e2851d0ada07340d7456d8e4e053a14ec18702b9065e2fb81970a5214ec14e84470a6206b43698bec832f0a74294853b088e14c40d68196853b053c02583890a760e1c14e844d848a008c3828163041e071c140856d03e2002c060807f01dd0a7632b85290a6206b432b85370a5212740a7804b0d661ac4298842309ae1ad420487cb0e3e308462a86b307060dd416b829d089a1b3a35ac657029e012c35986b10a6214a426b84090d6a1c7e07880210016197e1c885810aa2197a35ac5930f3a1d5232bc04b0a7614a422081970e0a1d0c2b6c3890a520dd43ac419797da14c429484d30a76110429b849d0d6a)) (q (ReplayFast.packedGroup 6 0x11141e140b7879a0ea2058c04b0d621ab452f40ad8dce02b2027c557016e0e0c05883870afe081c0a78115009e07fc75a866900961af4107800b14a628ec1e54217859a048a08ac0b1016e15fc1c18387040e0154027838f0a620df476c89a881af003432b40b78a9e155c0588387070607fc103801d06fa053c05b8231002202c4334804b0a7614dc294838310aa0f2422280e11c9a045402d40b7816219a40a7885514a6083a058c757089602dc2d185c10aae19a4727854f17fe06142a980b1188102de22587570b8219a405b854f186902de32e803f089616cc3ab85c10b8a035c0a785570cd2151c02586b10d5e1ab4351853b0a5202dc1c78aa513e226b455e8881088a0ebc05f82eb0c462ab44b38607095214040ba8351180e18dc3ef87eb0ff6197c34b8217150d02de32e803f089616cc06b814f0cd21acc35886af0a7614a42c4836915b62af44e88a11153e11141cd8a2f016e017446888da86d31acc35885890cba112c3ab85c10aae1abc1e98a8307360e5c2a98369151a28642f28a1a87a71d5c22585c10aae2ffc0c28b150cba00fc2e180d7029e0e9c3348e4f0d4612b41e986031c2a39a43b98c4707f61a4c26385208897197406b814f074e155c2a3804b0d661ac435786ad16162b5c4e682eb0cde181431183af15361b1425686370fce180c2258ab90aa61c02225c44b07a519be35786b30cba035c56b814f0aae154c35786b3139a1ac4585803f0a9e19bc1c983dd075e2b9457a89830c0e301c0eb8b428cdf153c01f85470d5e1ab43628a17141219ba380c6b30d5e0e3c1cb854f0d8a260c572465d8aa62f942ab8757029e035c2a785530cba3bf43348e4f0d6614ec294867b1cd2302c0c28e1502a63b3c380801f005600944fd844513651c06119804b0d661ac429b8531038e30840e889cb0bc212044db465d8aa6153c06b87570aae19a472785470d5e1ab42e0859f17fe30d462081850cf6311c33784c50a3b38b41fd40d7829e1d5c0258423126610bc2a789fd01ae170441f8b81071e299a06bc9fd0aa624cc28e8423029e1d5c2ab804b0cba00941e3838f07260f744d58a090a8e1acc35786ad0cde1c041f98787140e091406b85e115c51c0602286b30e021dbc55849ab8d6626ac1f98a09138519764fe85530a9e24cc2178423029e155c35986b116e62e045c2871307260f7432e8b2093fb24cc28e8423029e012c35986af007e27f42d88a2f078e0e3c55c83f3160228263348a4893071abc35886b3161631042f28a19145124ce28e8423029e155c334804b0d661abc5fc8933007e27f42d88a2f139a0f1c334854f07ba30d40eb8b34926719a42ab8bf90846053c3ab86b30d62153c2a98c3518721704389839307ba2cd432ec1d70cba272a389c04b078e28bc389483f8b62260a2b6c56d08991d5e53b855718021d5c6268669186e14c4294864f0d22132c26989330a9e30fa3abc1850cd230dc727854700961ac43568623090639ac50f8c4e8e8300ac0e4472b907e2822380c6b30d622adc2f08aa88cd31c0410a8a7f17c2163435986af141a170439588ad1c2a1d5c74b85a7081a08442048303098a19a2395ca7f17c228342e080450d2219ec395855318a11cae2e080450ca61634358804b0d5a151c31184830d7a1cac0c38740941b153c5ee49fd807e1acc3578a0d13f925ae119820e8e0329fc5f08a89152229fc358804b0d5a151c380862309062f842c686bd15262a542d585ad0b8219ec4b58c150a9a306a4b5c18712d52a564ef87b895271c0435e814f15221ac402586ad0a8e18941568a7f17c216342628653081616b421e87b51c162f3472a8b70952329fc32785310a521034547c4d7081125ae4ef8a148e0329fc5f0870115161a442a98c510cf6153c2c686b30d5e31142e085a9115a25aa545c0450b3e00fa380c7010d222a262a785530be11c063808c510aaa301c0c28a868e0319ec2a786b30d5e31143808a868be3011401f85c10be12a1e2c6879f13ca1ecc62285ad0a9a19ec6284a7f8aae29fc35686af0a8e19bc6058a7f0812103435686af0a8e19bc5f08a87043210745b44a87830a16344f2854f188d2a1614782150ed929fe29885291cd2135a53ec027038d29ee0c38e571ca929de7348c4e8efb1a443be4a75891a1caa539ce4500c529c600e800a92c3194c4b04a6f883a101a536c0590afe016a535c02b079129a6114801303492996025854a8333159c42a81988c7339a431c8bec822b045409f4a5b8472139252ac5d90941294e29d8529048a111246ec00f14a52156025838707060f1c00f8eda8c730f3442a804514aa163c52d865314ca18e435988a31c8e397446e4a67804a0f1a532c53b0a620e8c1ce80150841296e42a8a5a94bf176c3114a5b8d661abc298864f0a52134c49d8b0094ab215435986af186e295431c84cb160118e6327863894ab30dc2cb8855008a193c02586b30d621ab429885290ca61a4462684d31146391c72e85db0c462366241847290ab296c1e685690b82053c2cb804b0a7614a446c8445004a0f242418a1f030e21541228c1890ab1ac435688550b6622c246cc04b14aa236252ec96b0b59296e2e08c3691930e1c1c188c894af07440d84a55945e0f1a529c1e70349294614b818e816302c43998b9a949314c429484d48ddb108c3764a4783a2) (ReplayFast.packedGroup 6 0x1a5e19f80488663084c198820e8d2b145c34f4693830a061c01882e90cff1bc40ec467d88d609cc2e7466f8d22185208cc4b30231121e200848708e519a634888a88cc721042b588b0861f0c3c108465f88360f6402546578ac600ac32b465d841e0d4c32cc2f10c39195e0e382f104260d4c31bc637042518e612182128c6f083c30ec2690662012230dc6f70f15180e0e185f186a6084a2e2c223041d14fe011853e8b87061c2e1800901e22f2c5d381850b8a2f1a2bfc183030200742bf45c3830605fc2e187270be2180c0c38bcb042e2e9a301c187179617160bf81830e4e06042be85c50aff003c2bf45f1830e2f2c0118027003a2e9c2e2c18303022e3c5948b6f169e04c406687fe8b8706145e3421782fa060410b457f83ce01622bec18302fa14fe12280c0877f122c73941bd8306234c0be88bb0156230c29f81030dde029c098881302020e041b982d7036e06f40df83bf079600dc001876b07562e5229fc18302fa060448a88b5014223b229dc2671da914de74687ae8a63158c1e3452988ce172a290c5110095140600380051c321b6470583ab007a06cc241812f055a04a2269c07d00761b6437044c78bba0a3a256c3570a1e05ba255c2a705150f562ee828c81af038400680d7011a0ede19e8ed8873303bc1cbc265041d0e2e30d8980870f0d0c16d8ed08707084c107833104d608c21bec33f0d150dd62618301028501ee1ba807700f623021bac92f00f222da173c27301dd06b62eb82a505150576261813e829f15fc173412b8aa2068a093c127001204aa09bc20f06aa0842099c093011a09ac076403f807e271a08cc03f07a9036601f8136816b00fc763404f807e1d42025c03f0a7d012601f838a808700340108139036900fe734804f008602d41c38375007e053c0248249041e14c429484d7081219641098287081618ac2eb85db179a061c359804b0d621604206821517c20edc2c985f113ca285a024c043029e14c4294843d035900fe0a780b5009600ac01f861d042500fe0a7802b007e002c255814f005602d401f800b00960a0c1cb81c8807f1af451d80b5050e012435e803f016a0edc3318285073204643068be880931af402480b5076e19ec2eb80f10cc60a1c51d8c5101b22efa024c14f0056012400580b5076e176c0788663050e313451d8bbd01b312341cc4049876e057402440bb80ca1b0a024c2450afa053c01586ad07060df400a8049002e0e5c05d80d918020aac0998c3f167a075c4c644ab8cb20842225c5ed08e2103e3c487d2876f313c35986b1070e0e0c1be8375081e061c0c28c21181238ec35e888318a631546238631076d103e0a7844b029e010c207840d080e10f45c48423189e1634027804b0a9638540a98ecf046608e41098c210056187222bc58d1c51103e0a7840f089702ec623440f989e053c2c6840f145e279410a820e881f313c021814f0b1a012c70a854313ca054c3c48215041e08cc51b8ece87a729542a543b78b8222aa1cbc0bb11910da64cf8755124508ee493810311c5010e734804317d906d6070805a833328742cf8a20829b053408d89f30e1502d60278a64816307342bb4043829e02ec0214089830e1c1a022c1d50361010e5ec85970c9e053c044804b0d5a14c429484d3008a30fc26580430d7a285c54588a90161010e0218045002a2f642658597182a061c0cc40b19c2a1dcc7238e5d01620fea022cbd90996013c31c85310c9e14a42698bd90b2e053c044804b0d661ac435786a3016a17040228aff1602228c34886930d2a19fc33d867d133e391c2a18e610eaa3974255857513360bac239893d0c6a120c0bb87e90fd60f2c3cc865f0846103c12d8456816b010c298864f0a52134c00a8bd90b2e02d40ccc14f01122f640258e471c2a398472e877308e6120c1e5842307f6103423a804f074902d63568198808714c4327852909a62f642cb86ad1276010c05a8199830e22a460c815d8d221af462640b59cc211d405a8c4b08f22e7a021c53b0a6210845ec85970d6605745ae806708220ffc021887d15621dd450a415d8a7614c42108bd90b2e1acc357815d0822066473088a70b3e228a0ccc475016a2d8c23c8b4882bb1acc2e08ab08163108c46c83ca8113053c044804f00961acc358802b02ba02c41de83b70b020da460a415d811200ac0128b790a760e1c00f80ed0a520dd40148173009e012c35986b107060b5c60f815d077a0edc2c08855182a18e40cc86ff0e1a18240da415d811200ac60f838306ea00a416b802516f22f6411d842f0da9022604480bb029d04560c38491056a0572044c14f03562f6429d85370a520e1c1c183750052007c0128ea302e603b41028115079a0ecc1db80b105ae02241cb8b6d16422e1c0ea82b5078725144c9810511e90e5e1c18375035602c416b83970e060efc0ea8b43056a2c9a1dfc9491362028445f439787060dd40d582d70a6e3a8c3588397077e2ef45938bc30b220754305872a877f0ad408481071686075447343978d661ac42178a3f132215ac520408987060dd40d580b105ae14a40b986b1070e0df45c089d5188a1b5415a80890dde181c1df4115804a061c5ec81150162120c1cb8b811cd201a462384cb0d7d0e5e0d5811501620ef41b4c3870706007c1028712822b00a429b852909420094294804b0a76))) (q (q (ReplayFast.packedGroup 6 0x1e6a32cc3530352196449049b78b1a1e7a4d8c6f50e2d26b60068e22934315643e748b78cea19c41b1844e8e9f0b041cac2a105150c2670a81531d9d02de1a283090e9e059a04dc55b07b6153c2c2407180e214cc29584d480e314e429984c50136108c20188b7135a11d403884710f0638642408553016e0e82038c4c50136100c45b89ad0a6614e423a842307020dec1c28373000a001c4d883950022120403889a109162634592844907a227524d9ce7f0f0526b604d84030f2e060c0bf8135116e108c26289ad000a001c008823b136214e41d3852b093e0e040c1817d070a060429f81fd178e2f2c5c78b29174e073c245813111f126c60be8181132604924d6c09b08061e5c0c1817f026a22dc1d385390a7a0e7c1d2854f07de08ec1c0818302fa0e1400c89670a7e07fa4d5c219031926a60318e871c1126861d68e7108d9264e2418e72932312340de4937859e261a45bcbcf0136100c44789908137060c0bf8135126e264c29c8991127a14ac0c1817d0186008424f8385128e026c1c08023040a14f41f78b29174e0f4424588b6926f264449e8bce916f060c0bf8181119a243449b89a500de22da4cdc2a71241264e04d8bda93232dbc0c1817f026a01945a7496f80c2016c00781fe92db16344f2407180e201ca48dc17d0302292c4b68103123524760be8181149e25bc081891c928b153452c493184923a72462c483024922e609181270efb00a424e41bd8b261df204dc18302fa06f4119809b018e2dba0dec983030605f40de823b0d930084061423b918a2d3a0dec8bb0a7214ac25081bd0ab63a520dec4c51176260c0c1817d04761b240de8023018506f629c852b0942131445c898d1ce6231458d8b4b168a02740de48c580ca2dba364c183030200740f889448477060c0c0823b1262251c4c684730f06386470583ab079a01840e681b116ae01945ba423b926226341b9838105ae14e4295849d0d9211cc3c18e191c16231460e8b65178208ec70448c5830606041d588c5164a00d401b88b4918b060c3f28b57165a08ec01a88c492630dcc1c082d70a7214ac24e818302fe2d646178bb1181a123415a89308d9314e4295849d132230bc5d88c0d091a1b240d8499186e60e0416b8183131a11cc3c18e190df2382c0d88b57175a2cb411d83ab118a00cc086498d8912122c5e04983830605fc09a48bb8ab2176c3e7423b830605f40bf8181047522e65ac806516f5026e0c1817d014a02a404d88b8847708ec03788ba928f060c0be8e8891ef23dc082894680e3060c0bf8071119601bc49a4967830606044a2c01100b124f60c1817d004a10f40614931918a01bc498493b83622f2a499c63b0bf524be000851d8b2e1472493c67b14b924561c08385040e00740ff48ed80162e9c00d8b2891cf072429c852b0ac2158c25248e381822c7a375cebf0dd5236e10a806291b3175c14648d381ee063a45bc183030207340188061163501ce00a8b4e80e3060c0bf807100e622da468c5dd061a19c2464c2f30391230e17b82ef03911b9e2a281f70092089c37348c187c6007c1e345ef8b06161425f82fb0bde176c32448bb9176040c45a44a780be016425984690095128e2538525094522be259849c8c6b0bc413181b704090bb61768634915b146c0b948ab803604b22e4c41d0b91227625c84b10791087e2a3821e845f148c2978444845b08b41178048911f10f4203488b875e1f9c4fa84f1023917462e889a11da9220e1308048909b1584756482f896a1912169c02705a6072a40cc48b08dd205e23480ec9027142c223480f89f63b62406c1c906b62026177803e900f155c0d3480584520842401c6870d1a148c27686a10ced200627b868a8fff0d9428d81708f0f13b43454569819a1ffc4068037100902ae055882f0f0e200a055c569100e02ac4074569813e1e1c426432d902e201c4048801101a206c40c881304a605dc19685691dc122061088213044e088c43fc24300912156114885490eb11742e541df8aa2077a434c6d10f69219e421869e90ab083c10881370e0d214e25f8622909721d445786551159212632a8661114d20fe41f884910a616dc44548498b6616c4426484386c60d64109483f911e22bc2da8856905712fc25d811c8be30d6c2f846d586c61b523fdc6730cee17543464751802e155c3a847eb8f36101a3f4c509009612cc258811c8fcf0364288811d0962012a3cdc0170aae1e6c20489f50972142c274845b00951f7e203840b078e0f2c08cc50902311f2628a89ea8f0f028c050882a8e5704dc1244707802608a453487070e5606a23b9c4cb08e11dbe00287518422083c0d281a90e1a0cbc3a8472b865e1caa3abc211041e1d461aa872b84c60122389c4f902ad1c360d482f70349103e20787c88e17003c0fb81a68e0f08a40098a6905ee06a2298c02b0a611bfe00781e70dfd1c0e31886c48e0313c402546ff834a0cdc0d346f7893604a2378c02b07951bbe11382108dcf06a4370c32f0421169622c84448b3f167c43f88430b4222022cfc5a50b46167c42545a59092169445643338666022a36ac5170d411b16434889d0c1a22c235fc867115e182445546bd813e2072359c2fd02451ac600e81ed03851abe2b189ec8d5b04c401e46a38c6214dc2bb44878996121a0ddc1bb041e0cc4301826b0091) (ReplayFast.packedGroup 6 0x249e0c389258996165c730430f84560c3a20fc41f0095244629284d689c703fc399814509c51b9e00786e68613163418441bb830606ea3dcc0270f711db6178876c8bdf15242f7469382f61a4a1b4c58d06d119662aa86589117155c445438786360e1a383c3550e0d197e1eb865e921f06143ca490b830a1b0a3d9c4590f65180e1218602873327ec1cc46578cae1aba47ec23f0b8906d600681b48b0715642c148ed8046281a101c55513850806101837f0401087e003821e85db12bc176474f8bae1d3a10bc0f1042d12ae2eb84aa91c30d8c350415b803e056a367c0270d9d1aee07886ba8b5b0d642d646f18ac61bc2460c55b11810d961b289c6915b0d9445648d78ac629aa1c5c4b507150b9e23582e682bb0c040ae437d89ee0df245ec55713e921fe0138964882713ec20948698392072c0f281e310fd1fee18582a305151f1617e813e8f7f117c07547bd867e13ce279868a8f77158c2a547b9859a1ee446184dc8f730b3407884dd05221ed619782aa8f6714bc29a845b07420e7c2a984808f1b0c2c490476d8a920d6c13182d7009203c4185828f009e084226ec0f10519136e26e852309b51c8623c8e608dcb054c39046cf8ac20b540e546bb8bb60b4414646738bae17fa32dc4ed0d110b960bc82e51da117562a284170742116c20345ad8cda16ae286869e89ff17045dd44e78b2a38a21fec7530bd90fce0be8181000a001c09241558ac2152a0a6c40b17a902de1b983851cb501f6153848080ef05540a6817f17be16ac5ea8591012201dc0c185d5178e1c9c5a78067016e139c5f586750cf216b43da87b91c161b943ba83fd00fa108c0be80a107e62dbc3a1893a89cf16ac0488bdf17aa16442e18a5d0c9e139c2d580910a560dcc34f8672816f05fc2d58bd503061c9c5a7806709ce05345ef8591012201dc295837b0a660e140c086bb0d9e242c48788e109fe196c18f8beb016e1fec33a8097013e1a3447e8a170f191b3e3678031001e2ca235dc5c30d75196e1bd85330302193c32d868b12211b3e0e68183030200c459480590012006400f88ed16de2f3c08287c48ce728e4329865514c1160e2a6863b0b0517560c484e7144e0842273c14d02fe2f7c2d58bd50b2202440c1837b0a7a14cc21080150116085427385d517d61fec33a82130d1e19e451782330b5a2f6c3da85c10b771b442dd45d58a660dec327868b0b5614f4273855302fe108400a8183011608545ef8727178e05345ea85910b86150c3cf87891c8a1db430084750ee5139e0bf853d0a6616ac21080150306022c10a8bdf0e4e2f1c0a68bd50b2202441bd868d17c619d45f5867b0b5a1eec3608733171d05360bf8bdf0b562f542c880910b8614ac0c1837b0a7a14cc1c283730b9e17545f386a10ff61a2c5f58691099624fc53c8ab516062c2446b831f0842139c0368e2f00d205322eac53d070a173c5ef85910b8614ac1bd853306e617642e9868b17d61a7c5f1867b09962c0458485b1125e38ba2d5cbdf0b860dec299840b0426084421184090466085420685ab0d1a2f8c2ea86730bb2169c5f5467397be16342e1852b06f614cc1b98be70d4215b43fd8bea8bab2f7c33a8beb0b86169a2d5cbdf0b1a10341088215042608cc211852b0a7a19cc5e58245088e158c2ea854b0a9a2f6c2e08ecf10d216aa2eac5c30baa174c5f5856d17cd19ce1c282130466108c108818306e606040d58249127a02f45e785d70aa6152c2d480170ce60f3408e805b08ea2ca41e88bdb0ab22f9c24487b68ce7175c3df82ad095516a60c1817f06f60e1409a82308b4f163c493407780ee16a42d3853306f61a345ef85c1145e2f6a048c18302fe103451080910e4e289a2d3c5a90b4e14ac1b98a288b5328dc2d3c17d0a560dcc5f585a70d3e16a432d865512e916a64b0895a8b4f05f45f5853306f61a2c295837312e6257c330869f12f50fce119818302fa108c494407782fa0dec29e8533070a01dc3458beb0b9e25744b8865b12ed01de51b83f3124a14ac1b986a10bb21b3c5ef858d02fa060c29e83850b9e22f4347817f0b721ef43d985a70b52103403b821501222d3a1f9c92506f614cc33987fb0a7a0e142e78423030605f445e83f3129e24a60638a3a87e705f40c188bd12e21a3c5ef82330846060c0bf858d0b761ef43d985a70b52103403b83f3042a10140488cb48ce714ac1b986790ce524960be817f0a7a0e1449285cf125524960be817f125224942958373147e24b432d8beb0ce719cc514ca290d4128fe5ef85c117b60dec299868b0d1a28bc3fd4a3b81462dba51bc37b0a661fea30bc52b06e6185c3504a2f8a560dcc22486a09453176433a49d783060dec1c2818100c2016c0fd89d6944f060c0bf837b070a08c400a808c94432f545a7841117bd287e20e801514de102444780b507412876244891e943727c43b583a8943322740254a1786c609242b086a0942b098411844ef89de3b62508c4ef076d0d76078851902de0db41b7835d06ae0aac1454a0d86160842504c2f9097a050a503c245038d27f6100820705e21c124fdc26b01dd27ce23e847f009527c60c380029397165403489ca93db061439982970a8616742f649e58812116420549d180220e7a4e6c3dd144d272e2178e38938f146c34e49c3854e175c3004921848e0904024479b8806)) (q (ReplayFast.packedGroup 6 0x1e244f643f78a863a343c484e308e60fdc7144333866613e254bce8d14f12a1e2ab8d8e9127224c0624a6d8a32102a510c51902dd035e51080f101ae155c6ae40d781ae28840788cab0aa635a468f8d67052e2a1a510c54f15362a5c2ab8a6d1a56363c23c89b31442061c2198a72953b01946784a9b8aa62a5c54cc5571b212a5e0c285530a8a002453687190a862a5c54c858d1b8634d452b8a510e6636740e6821503920a041084a999b7a34cc5488dba952f29b406b8cb9030a28824f6c7d30e3227b254ac0f11ac92a4e0788d1e952308643994a739b0e29cc6784a8d8aae379a545c47910312a1e10c858d01a92a0e3928e08941f283c0c74a738012197206bc557083a102453783a701ae142c0038a7294af074438c8725031b063449d8a5694ef08cc3f249ed88f227b2539c0970b3929b62458e8d0f121da427149fd8b1a36ea4d8c42309c52596149818e92bb1dac3c5894e921704bc07e485388660efa32ec57d0a8a091438288ed0cba058a372c1c703960bc4103461b8b1a164c6f645e583a229422e5c1d70bc9121614b8479090916763d98446889711c4730844b0f021674539435d8012001c53640d794ee0d742a980d68b33242c4b240d781e2035c2a78d8918f634bc2cc8d608b731e845284599826236ac2cc8da68b3704c42ccc29708f2075c242c0fd1362294206bc0f10dca035a1aec0f114ee0d7424280d70aa603c42e5859b0b32347c2cd818501e231cc2a78d691aca359c0eb85910d961b045284599830a16e4635854f1a6634d41e885910b3229e22dcc8530c36153c2dc8dbc90a7122c0c289fc8b3703c46b1818510a631bc2a78d511aa6075c1e88a790ec2386472286df133e1e8c2cd857490a731f430d854f1bfa16e61e885b90dba29e22e5c0f11b163574695842b10a636420dace190fd9035e2e585230a4a035c1c780e10012001c0da47c5862e0842372c35d01e21f12242c5530dca108c1ae80f10f8a153c4ae8a831a3e06145438d671aca16441e88484950f35f46bf81d707a2065c5284a83830a2a0c5438d350b2216642714a87950606146a98d5103ae0f441b44a838c3636f42dc86dd09c52576639818518d6122c4ae89fd99022a0c641495d9922214e23c89b28c3704c423c82971032186c07e46e58aa60d7407880070f8a31dc3d9854f08821b942928511071e04f46ae848b1b1a0f4448681311a551b963d986e50882149424088528f8b002407080070f661b9422080d70a4a0e3c0dac1b500bb1f1402e46e58a4614bc22045bd8b7a1b9452b485387de0e7a347c2cf0e090d762a9835c8b9700244fe45b987a2075c35644e389160eb21aec5cb01e2151c4ae854f14de0d7420e8409098a29bc21b8423030a002400384e31bee37e44db83090b1a1b7c119899f1cc20304368847501c22a1c1e6839e89c7102426281850012001c2a3854509c634946a58d4d0b821e54184858d1cba08cc4cf8e6108e6030436884750906123407085b9073e353c1f7868f10a5138e23c8409098a11c43c086f31c8a001c14b84e292bb25742e54a878a8a3b3c4918233039a07440eb81c7191925762a3854f14de0d74211818501e200240038a87083a25742048d271a5213144db83090b1a1b5c1198e61018211d406580e1073e2a2c6344a878a8e153c537835d084606140788009000e2a1c20e895d081236046c184c5136e0c242c686d7046639840608475019603841cf8c7515170f340eb803a950f001c14b8479083a102426284710f021bcc72284e29367122c4d9881893fb038472088939126030a2e5c5530b95224e1b0816e8b97151c2a28a871bc234fc23c854f1bba29bc20e843706ba377c20485cb098a16342e08721030e224c6e789610a7e23b406b826f13f92a1e078854512ba35d4690841d1ae610242c684c50e42061c6b7816305021c124aec48b14de1074211895d081129de2a98cf514ee2a1c6784a899006261a543c0f119c606142458cfb19ee33f46698a838b2211e43e34a7f885639ca53cc48b075524a670589291d3929de0038a6f083a1ecc409840894d708ac5064a678a4614b424f44f98116023c27c8ed894cb012476b8a618a72127a52fc4830de129761e6848311ad29662ca86ca94ab10640258435080d294e2a3831105220d6c1094a4f8816101c28484eb09ad292e21d841894930bec32647f18b2a1fc220fc17f0306022a19cc339066e107c1bc8339066e03b40454a41880e142c26b4a3f8de603f20e2c2cf038928ee2a2800904f6230c108833705551b8619b86e0832f065c1d4441f8126119404544198832107a1dbc3b7011d28e61a983550d5d28be19a880e8d67124468445218816279429042c3804e0b0c35981c8858b01241628a2e946f00740e44a2f83da0722514ccf7085633d209fc2f3027d289e046833d011d28862c68542942f0d8c34f4a078eb217aa4fac5950a85271e0f8805e93870b3c31449bb859a13724bdc7ed19b125de0c286cb0d82073c3f98975927613924b9c58d0b2634624b8c4cf081125ae01483e1092a0f224b2c719031d258627484f10811257e15a81b313760ed24aec4c51ce5256e7468789129f0eb43b4c4230ed124fe0e787f3036224ee10a896a925f3a7c23743e3803e0f8c1e4492d893600a41e445e5831e17942bb492b93e21b2a494c23314ad) (ReplayFast.packedGroup 6 0x2bc40a8165106a027c0c382c719e5059642880af102a059410941dd90ca061c08080f1056e0aec14882e105be18142eb88a51042130c3244165823e01e42e1818706160c44750804902e2040416c82bf0a32219444482b701461d2c39e823c823f0d3c1a688a90ffe20d206ec07901b902be03c8e9d10a202bc45180dd88d6173a057c5b30b6a22a444488430d29022e18f830480f301e440a82731146022c42883710b6616d445488891d3a1a5203cc08b10a20de4125818701ba20f41348271108e228c0b28835013e0d3411e873f015e046c036807500f2209c389887c81bb0dc408f80dd02e622b458188a881bb0dfc08f821b039a022c428824b030a061c41a809f069a08f439f873b015e1b4c18e8d0318c603740ee81d913fe114c2b382eb0ac221ec39b88a4843700c410d8820863b022c4288187049620d404f834d047a06bc0bd83790446211c47e8b77063a219416e83290d690c76423808b10a2061c1258835013e0d3411e81af02f62ddc18e827510b60c8c17186b4863b022c105411f839a022c4288379049606140c38169063a340c111884702ca20d45bb811e863b022c428809f02ca20d20b4c027059a070a08fc329023d0596045885106e21ffc0b888a90a3216dc444411f820205ec0c3809f069a08f406f873f035e208438886b502d20b742818865023e2262045c37104c2022c0b288a90f8a1a7a133cdd90d22376a0b2c37101160984132881504c620f413388a30d5605c441a8351108e059408085071042040c349886506460c74195885a8a0f0984132881504c620f413388a30d5605ec423837f06f2092c194821b08aa0bac0ae88a488ab06140c3867e843700bc01a8ea510f505961bc8847049620541a880df10420ca41bf8165104e3b640a8852d09f200340a141658a0e0d440c2807504361cc44ed8164865709d4439432986560ca4174c8a7101e209a06fc185030e00c4174869303b20c8c18e872910b621cc3a28275056e2192045c5250a46099440a826711461154131883d04c208fc1bf837901be3b6440a8185030e1c9c045800d160e322206fc5250a46211c41e837f06f2092c0c28157104e01d4194821b0e6a02bc06f802f160f00c40a18820960b0de476c4b038a3222242db885104ce16c62d888a28cb319641474b0186b6099c0244645897e191257fc08d08be02cc0994495805212540a181228a4312c42904afd89d212c4284804a95f72794773840a95f30bbc17a85fa95ef1444222470187460e84258870095eb10741d046e78432018a162c561058907060f986e6837707040dd457f803a15fa202c45b08092ace2a48ab28edb06fc3b645ef8a8e17ba349c25b0d252ad61f88aca9407007450143e18ab60f8254cc5531531271e00e89c692671534499477f80221dfa4b5c55b12d50f8e2ad83e2925b157c4964217804e085a347c5610d1d284e0e88a12946f004c55a446788ce09b232ec0230cb920362a8880c8afb00ac2be41f18aba07c451b4af383f6003c0d34aa7804a2a9a499c5d312652bc60788d5e8e373b3c38d83a895db061c0c280f11add23762c68de48dff108c3db457f8dfe15fc0f388dd04462bb2577c17702f203ea576c60300912b1637e8e8515892bae2c382710b9d2ba6244846e901b157440641558ba605521b3c5db06cd29fe24584cb14fd2b9e2c9858d1aad2b962c98ae38b1a37ea570c42b0b152b7e0328caa95bb164c6e64adb8b262b0a4afc48d12bd139e0c284e6955312345544ad98956266c1ad82f105ad2b5e0c288971b261a446ca4ad5830e2b4e0c28d8685970b2c2554aa9856a2aa2568ce6f08dd11862c984609553132c3378aa908e52b3e098810c959b164c6e54acb8b2a164c6dc4ac98b26321a0c6ce850d82063253bca771d3928c6289869e923328c41054641826224621f0c3e10c821602497c7e5091a24ba42acc1d10aa330a563c0f11ad52b1646387e5014a000a230ce47032219ba202c52f0a4e118426b8404940715fc5014ac18ba62b02561c0f11ad92b0631d85fe957f0f343564793891a1e4a55ec22903512aee31d81a90f7b17fc3de85fa94071bfc50181e711ba07240d3826106b626664618048901b26640f481a7101a069255cc8c3007d2ade1ac86a0956b2154114841e8afb15f4122865695670024142821f044e21a2558c5cd0446099c1074aaf81e23582556c0f11ab92aae2c68ece8b7b16342de40fd826203f252ac0e109f10b1611f82c4831b07440c6456d8b2615b2525c7c51d3a08541198a46858b090c162475b8e4a06ca363c54500122a9a267ca4b09a2133c52a44cd899a1d6c5e98bd70d8d1f863f083b495531e243ed4a4b8816292c2044aa7887a24f43ef4aa5891a1f1a54dc40b080e124e201853102321bc2225c4930791035e2ab80d708962a1a06bc44b01ae27b60788d6681af035c0c2844b13da2a6c551c5531b852a6e23c8a8b07ee26cc3c583f9000527b62258d3481af112c06b8db28897112c07889ed1ab929ce23c847093db27b42c8844b1a56122c2a98d9108f226cc3e3842d030e29ca4f6c44b01ae362a225c9ed0aa603c40c280d71ad2347c6b1829708f2164406a844b042a132c3e28d6c93db154c06b8a9b1a6227b46da4aa185ea193254fc0f11ac52a6e2c8818507ed16f62e085bc87ef122c1fb49ed9516))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24820aec051048a2b52079c3110425037e03c805101be0bdc2e18213062218da06fc86510a20d1c04b8185030e20f412782dd047a1cec369874903b20adc04080f305f2037a079c101005e06140c3813b01bf34f409888208103008c0e1407990ca014404b85c3030a061c03c82a3053e0a9c49088511d3a0d1c040823d0e761b4c3a480df107a0b740ec81db056e0ae401785670202181409d864710422294081815c81cf03cc41a40df80a2170c151829f1242064c1074081849e093441e8193108d01e64328051012e170c0b280790622022c040882101ce1cec06f88511242082417e819481bf170c0c3823d01be092c02440e781022084432807901160c5c42d82db030e1d2415c860501ce0c040ee88a502bb20d430480f386ca22a2073c86500f2022c0c3885b05b61d2415b81010102208418881650b860124111819503e604ea040c86500f2022c188885b05b6059402880970b86061c0bc808112420124428824b044608f44238195035e0c8c13886b50d56228a040c86500f2022c42d82db00a2025c0c280810e961d1c39e8eb701be21441048847032a0c8c17f82990536229407985e3104e28bc45340df86fe061c11e824f04a6094441e88a3102a07e404fc46b1da9022e18b831106960d2445488350a361a7a040c311030e077415b88350202041c0b78515113101e60b2885b10ca01442e1818705160a2408f85470bb6001c1098805034e2484123815105fa0bfc0f388271042229445480f30c12351a028c08101be0144151816480a3037c432808100a2027c03c85c3030e039c43984ab068605dc14f804906c20d8c41a88a902ea1a940ae882105be040c04582b682bb1a940ba886510e60d0c0c3815d114a0b8430482b901171d1c3a2874d0d6a022c19082e882bb057426180f10c9207de2ed829082ef037c43280e710e60d0c04084ab00a2061442d828b05120b6c2ee80f1100a1a1c0a888a7104e1a9c0bb8eb3015e03cc15d40e781be020404f80790b860c441048049053e06540f282fd104201e42e183110092020406f809f04120a7c0ca81f710b6211c0c385570e0e039c40a8151104e01d40798ca6832b068c0d0854702f7001c14640df8102027c03c85c3030e0d6c0b58049057a0a7c17a82f305e2216c4528821107a037c43983170412068c0d085550026003c34380e7114e20542f180311919037e03c809f06b6170c040816b00920bd445286a9057e037c41a829f05e6208442d805106360d140ca82e482d70c2c37741658616089c3fd821f0511047e2e1828b15660a2206fc35b02d503762a484dc815f061419385e30e123b42040c08100f2170c06e80af057a012437080790102170c06e80af057a012404f81b7107a0b3c166805110b60b8c0b5830b10e60c640c2883502ea0d145e48ed10e9a022c18388270c9e0d0434d8849115102be06e808100a2027c03c85c3030a219408f883502ea0d24057830b0412012442382d903ba1d2c3a2851f01be216c1918bc90d69037e16c8349030a061c17c82fb05ee2084452883d02061aa40ec81db01be00bc2b588150886228a057c0dd023e20d4432808100a201e42e1818502ca0024078817b009202bc0e485490ac6158414584a305f6226445281090c1635da0bdc86502f622a40f3821b8dc20a2a0f3c5db0bba1a6a0bdc31910e620d41a481750d4a05ec42d8387032b1d34182417b90e6061413f833b0cea05ea0b2c87310ca170c0c28291051215242ed85dd0d3622a40b28049067605ee4248d94823f219404080790b86033c08f8291051215242ed85dd06ca22a40b2816d8dc201220b2c18505f20bec4618821114a009c00e8609191635dc0988d40823f020404f80790b860c2c75089eb0ffe012443f85270a3222a476a85b111110376040809f00f20922067c0f102d5020604f824315a9014604f8079030a061c028881504be228c04080cf06c2090c41a8d030142254c44440cf80a2205412d883d04ae211c04080af00f2170c024822b030a33c40678cae815f06141bb82fd05ee208442d8d2b01e603dc413889109ea3b62040c09f00a2205412d883d00f202041b781e504910206028881504ae211c12d883d0326089c04f820910e6097c45180790b86061c0248b0111020d841b1828b106a27bc4a988a90bba14bc444868b014221246864051813e01e42e1818701ba228c12c825d108e20f4040822703260654114885b01d6039c297852700a201040fb81e7104205b40248157106a0d6c413886501e6040c6914081813e082403c85c3030a2b540db8243009e216c14585d71a56020402881ed10420124079833d104d020607380ed010214bc29a8827090203e4448409f90a2027c12982511146037440a409f90a2047c03c85c3030a061c057881502ca20d404f823d0e761b4c3a4817b06160c4402482d903ba219417882f3107a208401881d883bb0b640c382b70572042408186051132208418088a50c1222a42898ab682f721440c3811f015e20540b28835013e08f439c874d035e05ec03c8e9d0b8621cc04588270436104c45386a706421ad416c81dd0091086e19e820c83bb214408f8165106a061c0578815013e08f439c874d10e6022c413873b0e9206bc0bd8e9d043621940ee88730826229c35383210d6a0b8416f82bb914a0574410421b90a2) (ReplayFast.packedGroup 6 0x27c0c2821b0522176c2ee81e702ba087c32d811e8437084c121823f0b8602e402482bd047a014403c80af013e0614004821b0c9e057432d824f11861584227811f9a5636441108479023d08860c28220849f0af411e8185051615240f381c905fe0bf46958d9103b2217c41180f7112908f62eb8394843700241098243047e170c05c8049057a014403c80af013e087c2ee828b1186158422789848173084c121805100f202bc04f80b9047a087c2ee821a847b06b4370828b0bb6079c11e40b98dc202e2120c1850482088205cc21304860144167844f01722344125c33f141902e6109824300a20b3c2278079015e027c0c280b9051e175c6ca823d847a0614120cd8f0cf6364211ec18504220cfc110c8b303b71a446c940b98426090c02882cf089e06fc1bb823f00f202bc04f82850a96084419e833f043e154c0ae81dd017205743e785cd03b5087e0c28d9483b7061442581d903b507760c28829112a217c07c8d2a83b3076408f41db9bd2170454641d98bce178442e415d89d22444240411f90de195444b40b98a9e191a04fc5c3013e090c11f80a102d60122050c29f057a047a04fc0b9013e001c07886ef0f0e02842eb82a70aaa12ac56c85fb0c32152a050c6ef09b6201410882230b861e1c003818702ba11d408e879b0aae3b4c11084d70a1a0654050882d106e19546a484791be902860c381af03b221b4050880a83b3061c32a881b111a02860508cf2835f061c6d1415d8dde136c40282110446170c3c38007030e1e6c3f5841701d6155c76984d70a4a14342408897106221bc44a8885102219540508d0c813f02e404f8289051e0d6c2a38211044605743ae8165802e069a04fc5c3030e0a7c153809f0522151c2ed8211033a064c01f836309b61e6c3f58ed3149e105c26b89ef0a4a17bc240864902ca06bc23c8d470e0635120d7c1871be637d46f786910cc61afa0b2c1870116225a04fc29f0b86027a05cc5c30bba02e42638291053e027e1ad809e817317742e186ef0f8a088c05c829f054e26141b180488173001c2ee85c305160d6c02482f1100d02be03c821300a2170c12280af017205940d786ef124207642ee817782ee0a2a0ecc007030e155c0d382f10516176c04541af830e084c1228ad282cb02e4028821300f202bc1228185030e05942ee828b1b0e05de2ee80f1000e091c12285c30dde24840bb82c11511059605c8051042601e405780f1000e091c12285c302ca1bbc490878702ee16ac0cac1871166368c6cf867b1b3905de3a78ad882cb03c40038185030e2bb469e8ddb02ca375c2eb855305163b4c26b85250a1a142409f8839104a04144504165830a061c2a0847908e21e1474b86650cf6375205cc187042609140c281951b0d02be12285c3015e06540d781770172176c14882ef02c906be12385c30bba1f14404829082ef091c2d58176832b170c377829f124105de41c82450b8606140c386e112420bbc17c886b104a040c6b78021019f0afc17c8122815f09041238245015e057456a40af848e0a3c0f385d70a8e3b0c2638289048a06140c3875d05ae0ddc16c82f505e6196c0678839116621e44308841116220940ba83450d4e0c8405785e30d2609746eb8df5103a212c402870b05cd033e76184c7030e022a05cc185030e099a045cda10d22368a03cc21300a2033c05f80b906c2170c0bb89210a1e05e40b7808b057e0be403c8779149e04a20bcc0f102dd05de05f83610a1e05bc28780f10dc2022e263808b02e7135c0b6c4eb080d05762e186ef00920a7c073c2bf0511033e1098361019e0144287817301ce05462e182cd004e08fc14882890a92230c0b640e784260d8412482610421037e34888570d7a20e2045c4c709b501e614885dd09b5014606f821300a2022c06f86ef00f2170c122824712420a7c17a82f1114a0844403885b10e6061c0038a01098e175c0f386871152229c42485e31be9037e045807900a2039c06f412b91fa0122073c3110616170c16080e6818b030451080c481bf0c44185808b00a2170c06f80e79242171402440df862e037c428812b069e0d34073412b80f20bc441e80df10a2093c179882102f20bd445286a905b209d442d831700a2025c0c3823d015e06bc45386b508260c9441340df80f20bd445282f3104212bc178883d05b209d442d83170616022c1048847025606840d180130aaa2ac40a886871146209c45380df0ad6178c3af40df8b42168c453880110f9027e01f821081172b540288245042601e416382bd0b860c2c02480510d1e091474e869b1152214416685b70b6622244518273144214fa03cc0510b860614432807901be022c74e809f0d1e1abc38280810a92084c10784dd06221874251869b05fa226445488210c1a041c6bb409f81163a7403c8185030e027c2ed82131bb20c440ae409f80f2037c0458e9d05160c4404f815d8c0a061c0c28ddb0d3619a204fc865011621441a380df10b60b6c03c8051012e06140c38dd90572176c3a5873d047a092c12982511146205423589a11da9022e43280df10b60b6c03c8051030a061c122824704822fbc5f9815d09ba0a2c6b78303062e022c1048ddb108e0c8c4c88dd9057226843a28dd30d6a171c12b88a3013e20520aec185030e176c2ee81e71bb219a46ed40df80f2057406f41658dc2)) (q (ReplayFast.packedGroup 6 0x131404580790172102420580010b86084c1088163047e1c7c1be8ab90d2a077411080df015702ac29280cf0c92260417f81c8819f175c4a289f9051502ae4f2844711ae12fc20c823106ee192c4a28648811701e405c8051098a102420580010b861444055808b001203c406e80cf0426084438f837d15721a540ee80df096a12842ed82cf0515037e0c28d950bfa06140ec8d9081bb15842b184a2819f0144262840b00f202e4045800905021a54143830b0b8602ac00081850a96072c0e4823f00920bfc7028d2b153211e456b408b80f202e42e1808b0a92176c06e8283019e195c0e580270945033e02884c50816144403c80b90116152406e82830e0a05c418585db0d3a175c2e18001047e012406784a10a5a1a24120821e81bb01e405c8051098a102c288808b0bb61a742eb85490b86102405589e500020614109821102c6054438f837d088e128401584b5157207746c881d91b2902e6188863881170144262840b0a2201e406e80b905f60bbc17c829101161a540408e0502e222e425040b980f2037405c85c300a213142058511009208fc32b82130c6e09d40b4808b093d037605c85c3051a26ec15e82cf0946012411f865681730c2c370828e811712dc25a85c300a21314205851100f20a3414886e106221a54702808102e2022c25186570ac600ac11f89988103091406e80808117009c091407995aa000603c829f011600042eb89af05fe0bd40bd82a88003095403c80a10172047c14f836f00a213142e18187042a08a42ab81650e1607e417f82f102e6102c20484170fce1034000812b04120a2c2ed86d501bd00060b281cd023a0f340c38173000231e465884d3019a33cc21f869f0c4e037a095c079053e155c385822906fe014426281870142059417881730812105c07780b90b86102c3f381f9131e0bfc1bb815701160dbc1c6832d02560024240852502f2030463c8cf3019a32c2095c18700a201e4050829f02ca0bc40b98213098a102420b80b90b86102c3f381f905fe047c14685db0902149455b80df830e36843818d9a814304ac05040b980a213140c3817308361022045c07906ee1a1c03c829f06ee175c34580b90f5a0af40bd40798b8601e4045830b0622012447e868b01730144262818709ee10240b9408b80f202e4377868680f3094403c85c3110101e61288079011614942918051098a170c0c3817315f606540d786610ca621da03cc5c301720c2c18880788173084c2aa82a70bae170c05c80df051e1bbc0038049044606a206fc0b90b860c2c104804904c6068a05cc31106b612aa045c051098a170c0c38255044608a41138049062203cc490824306b60d8c0b9840b0812279422389530f7e093c0ce819f032602e42a5855f0116065205cc051098a061c0b9840b023e09fc2ed85ef001618ac32383bd003e04745048cf304a61b1406f8631017237c2129c18710aa15a4647424f8b860a2c14485490012106c3f3865f079105ce6d184cb1b31047e0c38d9e8157258429040798092088c3ab81a280a302ac2e1805100f20c5c08f8173049e1e6c4fb8796849f13ac20184d883470a9c2aa81a283cf0b4431641bb91562824093417380a201e408f831701eb05cc26d40ab81562b5206ec3110b860bdc3c686368157047c03c831100a2170c05584ad02e20b3412280810e0a1524107804f137502ae06e807906220c2c2e180ab048a14fc07a82bd0376012413788ec81eb0374055853f0e86117c32e8245023e01e418b8311061601442e1808104de012410786b113f601fc76984d681bb01e42d680508157047c03c831706220c2c02885c3030a02ac104823f00920af40f380f5005607240f785d109b6135c24984ed0b3e363a067c2bd01e2009c16180cf01b9079e03c811f062e014426b852f09d6111c20384da81bf1b14303860b10d502ae2e180df0cae02aa06fc07906220c2c2e180f1059a009c091816905fa093a055c0df0156047c24f40df823e14d42238253041d02ae08f8079062e170c0c2821b044202ac0f3845d08be116c46b825701be364a12bc8a1109e16cc44d40df830a095c67280df1af1095e0c284911b11079e32b84468157088410d81850de2079c41f867d015634143598ce484a709b441f411f80a21434285852700f2047c129837f053e05940fc825704123b5441f4257823e09562e1875084a701e408f825186220c2c2e1804904461d42127c61d0ead05962ab816482570c4418585c311fa012415e83110616170c47e804903ca0a7c09585450a920a3400381a682570c4418585c310d20014095854704fa1dbc0d3820903ca18da095c5c3061621a40048311051a0a7c095411f80a214242868ad5023e08862ed82cf0ac218b208fc05115aa142c2e18079062e136c54d80510a1e142410d850b0e86061408f8d091aee214c6f1411f80a2143c284821b0a1614340c2811f0f4a079a10dc0f10d99079e44388a10b6e213a08fc0510a12143c286807906220c2c2e18185041208fc02482d9057a047c3d284731066228442288630f0605d435283510c12386436282fb05fe0c0442c883b103e0c8c12a8455020600dc1d58d70823f03c432840b9913e228432a8870815f1dc4368844c813f00fc3e2407980a2084c03c80af013e2b541098243047e170c05c8049057a08f40288079015e) (ReplayFast.packedGroup 6 0x8459282ad056a07dc5a0402180ea03c40be818100420b440d78b28804301f4039821701e23a741c2837300160084124407388e201d403e8073062e1de415680f1098e0a4c3e28e9d042a067411989a9165501ce03983cd042e006c22189d70f8901f603e8073079a0fcc1b28075165101f629c852b0efa120c03e8be6824b3914528407d82fa06040788123055a01f40be818101e2048c156847100ea01cc1e681830366395470481cd04660184471407d8e4606443378bea80eb085c5e58075039a073c5e38073079a14e4299816500fa047203ac07301e214e4295817d030204945e783d100ea2f6c2a7829d05520d9c45c42a9855a0b440d98be70e4a12244ef429d8a9e03c429c852b02fa06042628077062e2fac2658bd508160d9c15487cf050622e2092c073079a03c40be8181005224b4092812317ce120c15681b30e4a1c8c3c481910c2a11cc2628077062e1a445f5427588ea04720c5c40d117902de18b80b680eb03c40be8181053901ce03a807316dd025618b807680e7062c01480f100e6002a03ac17d030203c40c5802902460ab40928483072a025403a8217012e08ec5e58be7169e2e3c4f884530f161f7400084c508de184c0e7807708ea11e4317828304ea2f8c54c85fe8317062c5e7409583162f3c07880291c9901d60c580f10a7214ac0be818100ea2cc400d8395093a049203ac18303021dfc594407382fa06040788029024604940c182bb012a0ebc1dd8073127a0df4141820900ea0e6c2a5429d80422314078817d030200841bb82ad0245062e0c583a701e2085c29c852b030605f40bf8181093a22e409282ad0042006c5e58b2916de2f9c24489b5053a1dac0e78e85178e3824393872f0476286a0c5c0f102fa060416881af03162ca2235c1cf031d062e078846b08e21d847228e19072a008400286bb0526062c11d82e88317060c0bf8727083e2f1c10a818a88e3085c5e5446b82fa0b440c0897d024d0ae623582b918251136606844d165911ae0e781d517f5118614c87248317073c0c5445d9cba0b9222bc29915050dde010818302fa02541bb80c288ab386416f4453882211ca1b2c18303020d9203dc07300eb060c0bf807b126a232c03a89d8889f1a344c3444d87a2304a221c38103060e140c0801b12dd106650582e888270f6c757441180061e2a1cac17d03020e52161c4110585100e0be81810806240447581091219100e2018a33020a2542201c1070206258a1fbc9071206181c484439585a2048a1c3c3b503220b921bec52b0a66135403b437784661bb21b4c107021223a21b2c01b00b5047e26c80768003000408f40bb800202ea1afc0010fe10d460008ac4869f0004230434d800224aa1a5c00112490d1e0008aa4868b000452c4343800229d219ec00108ad0cb600089f4865700041fb432980021c82193c0010b4d0c860008e28863f00044e5431d8002398218dc001136d0c2600083088633000471c430d80021e52183c00106d10c1600087c685e700042b642eb800225b210ec00104390ba600086b685cf000436542e58002391a171c0010f3d0b86000854285bf00044cf40038002000a16ec0011c3d0b6600084c88587000472142bf800228b215dc18302fa1b2215cc1d703aa2fc215bc0010dc50aa6295853d0ab6111a14dc55f15010a6600086c2850b110406142738182031c012844084e3000428e426780521bda12fc55115e5096e2ed828c84b309a410242578bae265212ac4bd0279094e278848083cb079414f816484a3005c0b281a903c61a5a127c54f0b0d092e23c87e084831444250423d9056192a11bc3d10aee14dc1d54221854e155433940a18aae005c0f980a100c107162b081c4843f1584167821b8392098c0e5413f897a04fa0eec4b51491076e13780ee83b3154427041af8036048a0cac9690901061e18684c6830b36940bdc4cb1b5d05de1a982d682af155c0d241518452082a095c22303e6069208fc0bb0eb502ae2eb82a70cb1028613581a4813f158c501408b85aa009c0e440798bae0a3a028c55b0a9500062e180010bba0c5c045805102c63a744908ad5053e05dc26340518116000402884c5062e177433b85c300f2027c145835f0422220c109409f80023a7403c800100a2131418b85dd0cee170c1b1809e80f301e4000836f06fe24c203cc08b0002177402884c5062e19d42e18079048608fc02480a1057a08f4148828b14762134401408b8002177402884c5062e092c33a40799d3a00060288185000201e4040cd950996362a03cc07900a21314205840913ca02e40558549011609140b1843f0662083c08f853f02de0b3404089ba823f170c042826b13f60124067c2bd0d61022e02884c5081601e405c80ab0d2a158c2b0808b13ca000422385190436033a055c08b00f202e402884c50816037c05589c9043502ae03c80ab01bf058c32e8632815701e402884c50816279406f808b01561024223802b00160e4446b40df80a2131404580790816000428b843b0442033e0c2821f1b1235740ed848b114102ae02884c5011601e405c89e50812102c00085c30012037c109821102c6033c11f837d1572258434a82210156047c29284810bae08da08fca19088d037e02884c5011601e4204840b0002170c0c282870a96035c6c488d70876197a067c00900a2))) (q (q (ReplayFast.packedGroup 6 0xab4081855700e6158c357807b04121e4413e854a80f739b40d740738206005c2ab83810302060c3bf8385055a041410281a500b214ac29e853306e61a8476a8095010e16cc03d824900e6082449e811e820b040c00b85390a661f64209800904ae1202081c18103061dfc02c80210a7214ac1c0838506e612840a782d703fa04140848103016d053e29580210a720164250818103061dfc1c0817d0a7a0e1429f85630056235c37888cf040e07242228073035e053c1418ea6820b14ac0108539094206040c1877f07020e141b982d703fa0414084c1090a9e156c1ed87d90762161c00280090bae104c2fa828c82130ae459b8b2b03a22cb2082c0b702fa06041e14103820604240838ea8820702dc0be818111f2040c4a4407d86e614ac35080b700fa24742d989e680fb0dcc29586a102fa01f44a585b312b101f629c83810c9602dc0c0810500fa0fdc47a856b1885021e05b817d0302021c482891a80f702dc0be818100f60d9204ac0b702fa060448e8109020e23c2043c0b702fa060448d8109020e23ba03dc0b702fa06041b4407588560b72018c0310475016603a807b010e025402c414d8f9a11b204ac5db134214e41c08561059e21340a585570b52193431285ad0421021e04a807480f701c403ac07b150206bc295853309ae02dc2af8bcf091601d416e84230856053203acbeb0b262f3c295853309ae0a04043827300ea2f54104800500ce107c5a74281816e102c13bc423033f115427140bd87020e1400b800b02ca392408e40918ac22a0203dc557012216a403d8009000a153c2a985db004214ac1c0837b0a66135c0a7840b071e083c1dd80bd05560a34167829d00590246295854f00f614e41c085530c9a15142ed802106f60e141b98091004a299434f86228123021c001877717aa2fac5ef80910b22132c1ff407b8a9e14e41c085530c9a15142ed852b06e6067c03b807b05021a7c312408797aa01a45b7407b80f6005420f8087057501ee2a783810aae0e142ed855306f60aac14682cf03fe0ab40c1818100f61dfc13b83d31796155c1428bc687a7153c5ed42858aae0e042a9837b055602dc0c08a1303a208641e98b9d189204c414b88f284ef153c1c08557070a07fc2a9837b055602dc0c0827680f7155c1bd83850a9e0e042ed855305560a3416781ff055a259c142807a84ef2d1c5ad8b5716a62d8458d829703a204c4479407b80f609dc0a7407b8a66154c29c84810a9e0e042ab838503fe259c1bd82310a7a0344210807b041e01d422682330476115a1e9cb1b04322cea139c52b030605f429e82728777060c0c08061122a016a1d8c55b004214e42958381070a1924250858707c6235c0fe41d9801e07621cac69112390dde2c682e086cb253408188fe86bb163c17042bb830605fc04642a9891a114a14ec38506e624f412441af80ee067e295853309ad066e2cb8486829f14ac2998a8e822f1b0417340d380ca000a060c3cd023902de0108ba680fb241c0828a4c80e700c41c283731d3a045c74e8031070a0dcc1248e6d062e17741bd8533005601cc0a5807d059e113a03ec02105220a2c473819b147501ce74e8073062e052c2ee85390a560e041bd85330c9a270c470868d0ce101ce74e83170bba01cc018837b0a66156c0a789450d1a01f40158937039101f61c28373049101ce018852b06f614f41c2805911ae158c29880730f8a11144c18557046101ce01085390a560f4a02cc0b700630e040c1817d070a060429f80310032251c02c807300fa0ec44b7407d830605f4018801901820e1402c8233128e108c29f8021070206044b381cd03fe003c02d83cd00fa305c6148bbb09c639ec0d8407d80fa06c4392871d1d1a1b7c1d48923184901f66068c130b1a1c6a039c059006200640c1817d0a7e0e041c2896703fe155c7364059806200641bd838500e617640ef8059001a08c43e2407380fa00841c083730062060c0be853f05ae177448981830302152c1ae855100e501f60188019030605f429f802107020dcc2a4855900b20b5c00381ae80e70e041bd80d280b3060c0c0805b029e0162018c031127a01c618b837c80670a6452b403180e6060c0be853f00420e041bd853d070a0dcc03e80710bb20a140188bad006608144ea83d103aa3b5427f89a6806701c42ec89a0806301c42ec89a100e601f4018818302fa14fc01085390a560e041c28205033e127c2458183030222fc01988f8833f008429c852b006a00dc24f81830302122c45a403180e21764142807d00e6060c0be853f07020dec2998385053a08141548403062e1f1401882bb057228044cd868d0ce2187c54080d7033e131a15dc17d030223da018c18303022334486803113490a7603885d9050a0a7420182a9804214ac530429d80e21764142818302fa14fc1c0837b0a7a14cc1c2831703be11240fe868d0b9e19c430b8588850b14e429e89a107dd01c603e819d030605f429f838106e6008416b85dd062e01dc14880710012030c21182dc842f17740d7c31705210676010898c80fb01cc0108bb1030605f429f8c0d062e3a7403b823300e20a6439281b10fca07540e78c2f184a077c5fb40758a56060c0be853d050901ce04a852b0a66135418b8021164a24f4598848b030605f429f8b2d00e21314109823305ba108c0618009144a) (ReplayFast.packedGroup 6 0x243c6ce406b8f06382c00481cf0362273c1198235019201ac66f836719b501ae3c086f30f061b6409880fb007201bc06d806b0dd1030606b87831c3229e41e6848b0fda1e2c00187cb0df203040a381490262043408582b103a7059c035870e829300bc06b8007074200246698d310192030c57a841713c1051e06b80070f06386453c83cd074611d41d083cf0f16000c245802f001201b40a38cd3018634c420b8398828f1e0c70c87cb0f021bcc37c86d9026203ec07e8aef021a0da4037814702920a4c16d82b1007207340e981650d7230141b38bfc8183001c1d184750f021bcc3c186d90182335c2618d03026203ec07e806f137a00e2060c00707421e0437987830db200bc00480c901860994232807301de2bd46a180c11ba1130e004800709862bd464f8ca104763272261cd071a1e08ec68544b584321fca0c1c2650e5503a602d804b096e03ac074826f030512c623283a0895f11d418244a78cea1434338426984d23b2a234c4330b2611541d642a592820b820a7c3eb023a12f402d41358206105c20d814f026a102a150c2a1054a012217cc009000e0f8c1e4426d88c609b20f9c15f0fde0fb40ec825f03f60214030c06105f226fa0d7c049035e07cc0d043e18baa07041d2439789760e5a16bc2ad05ad076e03981db08d20e820e3c02b0ac6071a1d8c55b07b6153c2c083e10c7a12ec1d842bb87b60aea0c5c3cd03150b6626582d88603130c180864a8477005c11d44a58a4e14d424f44a3887200941eb83c489430744507449d84720c2224cc4331365025621a80948927095c4fc822086b318a4312835914610d5610d81cb11860d52089c41b082e10ec089855f0896012a046c08d1422023a209c0170825121e2a285490bfd11c622d84690185115e2a385450c5217cc14642bb8a9e0f241e382bb0a9e0f8a120c3c904820f1a229c0d7001511462468ad1118d0b5e14988d883c70b5c0f18048840b0dc41638204807f0a7c01f416d80d20a6205fc50f08a2135c26d80bf02d9114628789ea889f177420042678abe126c168862906ea099a068c4c1097a14d429680d0889b12fc324444384c60dfc1b8817c87c7144414043538a9e00441f187ef02c2230425884f10a220aec025415586a606a40d382f102a910b62ab8a02883f0fb402f4411882211ba201c49908760f1203ec3ed00221fbc03e8a7088030c5c177c28f05de0a42060c0170aae1e440d28293039a03f4356847501810d763188a0505bd0bbe177821306ba08421ffc0f105920c4414440a3814606c21fbc5630e81065e1e881970f4505fe29888d708b205fa1fac6dd00790fce2158a3506590fa62f583e58ea60b8a051c0a300750f4e144804f04210f0e16686ae8783099440b43bb85e201220fec01d03f90ee629a84b511ae111a1dac02907b61fd43ec896b0a2210d40e0804b08360e721d8c54f0826396404d800505fe1f443ec40218042095a1cbc3e91d5d0e56287817080e711940394355865e0d5402442838aba25120abc0170056158c0e3874102ca055c1ad8282870b047c11388fd017207940244381800a0df6203837b816a10221b9c45513690da615a849102190d9633582e484bb1aac12e86b4869b0b7c70c834d07ea0ea209dc2f902750d761ad803e8683035c2a543198b2629ea057c593085e02bc20042dd8b8216ec16f41ed9cca29bc23a86fe83d707ac0f68048858b13ec1a08ed8857711641f283a0857314441d0845905010a76258849c850b132c18c419b80d210b40cd40ab85220a3451c832f0091008601080aa8507008455c428180421c02128c02104a109f60108afa84f7008457e427380422aca11dc021101908b60108a9a83fb008416241f78042133a0f0c0210ed9070601089f2837b008450f41af804208b20cec0210381060e01084a6830300844904119804204620bfc021111505f6010863682ab008430e414f80421fa209fc0210edd04d601087e6823f00843a841138042197a084c0210fbd04160108656820700843f5403f804200fa06cc02101b102f601081e0816b008405a404f8042013a025c021009501260108048816f01a400140b18ac61f6c3d78631016216bc2b98571039a0f343a088d7055a120c1da40b18c6200ac2b187db0f5e183c3088483055a0f243a083cd0161025620b8406810f008401283c515fa102a03ec1f1138e044c09f407785a207da039c08513f501c60758451072d01662a981548063155c310402180e62f3c05b852b0a6600c401084d900b201dc181848b17d62f9c5ea84cb0379008602c8be702fe060c09a852b06e60164018869d0a72008403984a5016e0e040be8beb179e0674038823b0a7e0b5c1ca407180622fac14c835d17bd00c6038805900e62f3c0ce817f030604d4018800312b901ee1098a15042101ce081855700e6152c08180170a7214cc2eb85dd090206bc209827d050e002c01580bc80e701cc0c081830efe016401085390a560e0429e838506e6158c2ad82d7040a3b5403e837d127a1284124807a80fb040c2ab8017070206040c1877f0ac60e142ad8205034e05fc29e853304f601f4393842100160ee445e407d8206155c00b83810302060c3bf8563070a156c10281a704f614f476a837300b2008416b8073127a092400583c100f701f4043407380b2008429c852b0942)) (q (ReplayFast.packedGroup 6 0x1ac71a449586761a2a1cbc7d9086200141cb4471803e39e2231ce0b0fc9017e00d805e877b001414040d9837a005400583bd14dd01b6533841d002a29bc20480d900da0e7a22cc1bd1c9911364a98957080d0f5e297853507ad112e049800a87af12041eb83a3073a001422c87f68863156c1ed854f04d10f9e20f854a80970f9c025442d800e024c1d1441f8126113a20bca150425100e23a829301f203dc2ff860106ea1ea446f43f5860a1f341b9438b959e39bc48f432f85220cbc14642f587160bd422683c887c70d7452e838683ff0e8c12983a0833b0bc431a826306b606740ff43d58d7601dc14f831100910f2e3b28785078329e43e688188773024c22784d6876b258425c804a875f01a464d40e38092060400c80e301890eae11f830b00910466348811883bb077431243998b2e0b9a11bc1d7046d0e4e2c98ccc871f024c0078a70830f0a840c34369891211e42084355891225721a4c09314790cf61568a43031d0cce01382cd04cb024c2a3854504ca0a32042c08513110c9619f8a14861f29bc21b812e85ef12cc24f40ff86e203fa086c10d051902ae2a282cf0056086c04985470156230c1464187830e0f5415e8048837b024c0de41fd81760dda097c0931cca0374537810192c212e421f804a81af035c00480071b1236342ac855d1b26361c244895d0dfa3a146958aad056a0da44e78acf025e073420f8c7681af02646c6409381ae024c2ab8aac81af155c049830f1a56024c2a985571b2211e42a78d8d01ae04040fe854500120bdc2e08347060a364c24181990792273409e83930c8231da06bc0930aae035c6c4430f8b1a07f2089c1c903960734119811283fb2a1c049c09301ae07f469742dd8432045c39941fd8126153c06b8da701ae024c5578da90aa615140048dab08f207f40e681d11b2e0724167858d068e36b20feca51028b391418d40b1939a120c05840ff84de0312058c479052e247c07e8781039a1bcc485815a812702c404980ff1496063457382e681ff024c05881d10aa6292c52b818d0f120b9c56d8acd052e121448f8107094103f652887a1123d02c605885450aa62bc46968d9f1b3a11e414b890f0b1a0c1437a848301fa273463c40938a9e36ec07f86c70a9e34cc54a855319f236f44fe82e10176024a07fc5530a9e36f42a78db10a9e16440fe833d152a019c049c29708f2153c2a28009000e243c17183050dea391424180ff01fa1ccc1e489cd028a08541c7809318b507f62a78d3283330f64225419585fa232208cc58d05b902de05b834482270c243ce8306816307f408282330cba02c46698d350612108c21781191a6102c60fe865d0aae154c51d810504660c9400485450a9e0bdc0cc89ed0162166c64040b188f2151400483dd139a0f1c0ca8483061e044c48f83051b8a1e240584199852e0c6c1bb87530f1206620fec10504660c942a78d33052e153c6998a95020a155c2a98a3b0cba00242a282f7000e33e44fe8dbb066611e40348065068e36c465b8dbf0232044c5358195081207f41e0808c86670a6400187d30f160662192c54f0aa636f455185530a8a00241848423078e0f341ee830703ae320a187c3af032a14442d2422f80d2139a0cac5450012001c1cf83c7113a06544b0822e85ef14a443a83c6833311e448f85ed0906235c1c7839303310b6e2dc8a728577063417342b1800e0cca08cc54500120f1c2a280090796102c08c840684f7102c3a184ad02c509a6575858084cf17ec30084bb13f109961aa8290825b00a424a812c84c3098413284f884bb084c187818084a30a3c0aa825a847700ac2b18011040b27341ee81e707c60f1a0f3c7b30fed078e0eb818e83a713b43464175897e0ee20b3c2f103c505660788266815f01a40574087887a021a0a7c55704a10526008814e828f176c0f3412b86de0812087c54f0769043617b82688217004421640fb8052100a04fc00f013d037600a8af481b7003c09540cb8a9a2b0203bc0f100ed030631485130c49029e1e881d507ea1f2a04cc009000e01be2ad82ba80d7002400380c9018601ac25889e080db129413d40399c3203041d540358f06386424587cb0df2035c01a8159021e042c09880391a5a0ad469983671a7100e63c186f9091600d40ac810b0262043c1568e190f9600e4382855d1a6500e63c18e1909161f2c01a86f902b2042c0988a79079a397401c403589161e0c70c87a7006901ae004847113c500d606b8007074611d403580db006a1e0c70c848b0f9639740368af500de12644bd406f80d6036c3a1406d800e035c1d0802f001200e406480c308ca278201cc0d7000e0e8c23a84990012336c11d8cd5121e337201ac78b00061e0c24581010f021bcc37c86d901ae00240038131021a042c15683490f1e0f341d183a100da11d407d80fd05b60c9401a81c9039a00e4065809900de030c64d403582ea38643e586d90012157406e83ad014e14140b389db006a00e4065806f0186328201ac02f039a00d412e81c3028e278429d88d4828f118c23288d480db01b409887830df2122c086878b0006042c1a48e190fda0eb4053843103a5036e3c18e19136101ae3c18e1900d6138a060ce0b0df2043401b81b280d7108c3c580030f06386424587cb1cba035c00387ed086610c42138a79079a0e8c23a80c100d6) (ReplayFast.packedGroup 6 0x4a201ac03701fa00d42b0810b18fa04ac6d280591b6a022c15682d51ac6122c1c58d30811704ac6d2803701fa00d42b0810b18fa022c0e681e91b620f4416b408b806e03f401a8561021631f40958da5002e155c018808b039208546b18023091633dc3e1840d056e08a465a4059806e016401a412b806e00d4167812a806b36dc01a8da501fa005c244855707e900d66db80fd006e055c0e681e91b6200d46da835d079a027e0bf88bc806b00dc07e8557013e31f40ab81e9006a36da095c03701fa055c0f48db10056158c0898db281fb00dc07e80ab1b4a04ac6da82e51cba077c0e38d6283bf176c2b087b8838f2a2c698412b806e016407e40c18ac2189431480c1142e1b3c0e584a505ee0ef207ecd8b006e36dc0958db501fa36c431881c71b4a0fac11b82ad18fa007413280111b4a062c6db41c79b6636dc6c5812b1b6a03f46d880370ac6071c15683e3070e075c24189cd18f9071e01b802b0ac6044a0c3c011031503f66c5812b1b6a36dc07e8da505c21e2450e8d3081fb153c01b855d1b6a00ac46783db090634c407e81cd07ee0bd42c3412b9b6e154c0c38da5091204ac6d882e11d1a1f2c63e801107e9062e24483f4825736dc0c38da50912154c6c580370aba36cc173832107ea1b0400a8cb5135601940e6812a830f00dc2b1868282730c4c0c340ab8156024208aca9706ed02a62eb8079051a099c18186790ccd00e60e383f704660ab4179834f0846297a01bc14f1a6200e42ab803703be04546d281391b7202a46da847905c60c143a9848b1ac636cc33d85ed05261aea054cd990072077c05481e7031636c20f3c03903f6079a09cc1f3027236c20f9c039015236640c5cdb312ea062a054c0390aae005c0e6816500620a4c10a81f31b7208d46da82e50eb202a46d941f3807207340b28293006200dc2ab81df022a3694698864f03e636c411a8db508f20ca417282e1060a0fa427e87591d1a12a42b785ed0752137c21384cc846b00e40e68017133507ce0af83ed0ab209b42c241df83e636c463e81df1b6608d401c8c7d03be36cc0f98db1031608543d58443132d08d601c84cf006107ce63e81df027236e42b38db31b3234c45e981f31b6a11e433d830d011213941828759046a17b42f482951dc107ce01b8039002e155c2e982a71575077e6cc81cd03aa36c40ef8db91b6600e4018821502ca0a4c00b855703ce36d41f280a883cf00dc2ac80390062160c31d8467049d077e01b8d9903aa36c40ef8038827300e40ef803681530c9c33d840d0fae17b201cc0391b6a36646c580a91b62074409c8d631a6203f42428297020e283a01cc553007200dc09c8d63022a36940a781e7079a115453c41e7829e04e46b180370072154c08a8da50916004425783a2822b00442af83dd003e045209cc77b0071017e008805f014f04e40ff40399b1631f401c8d63015236c40538db50b3634c20d8c1cf05ce022436082ad03c60a4c12d40a798fa366469881b11b4a122c05341b19a62154c6cc81cf006e053c171846b0dae2afc0acc55f000e002408ac3c903ce125c14040a9917600da051c3db125900e66c58c7d1b32073c01b85db0d760a4c0ac8da5134236c40f183d10e2a386436c8e0b0a02389c1d480a319ed00de01c80371b6e36640548d63091a0ad469881151b6206c41258db48363155c00882a713361c2c0e6823d139e088439284750f25045612f815f0fde07cc15384f104a614d421040399b1636dc6cc80391b6207440548d63056a0cd2054c77b006d00e601b8db71b321fbc1a984751b4a122457487b70f061f543bd8d63056a274c49740379b6e130c25a8db518fa366401b8db103aa00e44af8d62807331f425a8db5006e36c46cc81d5014a369407880290071029624483d10d461f2a01cc017001500de6cc80a51b4a122401b80a91ac60ad401c81150f060f3413a846e815300dc0528da5002e34c42448d9908f228741b487b70f06382c71380a9036100de0528da5091207340b28d31052611e450e87c10f0200dc51f40a5802e3664209806f099211d40128d63125e114467b848d014a1042267c21503151326014806e896b005c63e8d990042266c6988a9f039a12d2261cd9918fa36dc6c581cf1a6212d425c8db51b32073c54f814f08d512e623c829714a203f450787170c16281a25ac48d056a2b3c4ce89ce88d7022417382ad0d82259446c4117822e12d211bc489046d0cd60a7808885af0c1c6d94167839e0b7c1718e0b1c8a06cc16b846a814f04c405340a9815233da0a7c58d1b6504ae4768cf6806b18140f2802f0bae1554153812b153e123411e82210bf611d40a7846f058e00d42558a391b4904ae15385550bae095c133812b059a059c19a828e88b7153402840438b2a0b9472e8043123e34aa021c2e10bbe122c6ae804307e50fae244838680870f341e88c77053205b4008801b00ce33c42298caf008607fa090c59105c9012e1f5804a80b712f425c805a8187030c44981210015017602e805a876b116c1da418b85d6062c18344bf8c462a8431644b38012113a046c015011912c619a84f2866f0cdc155837f046104be0978e4c8903148c2928480895b001c04983a0893f0df41d043d987b2058400f89d10a8a227224ac1610a8a2732243c549090e12542fc43c5804a0f1224cc1110a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b94023805501c203941d089a30745046e6ca8ae11b11011607b802f027600ac022820507ba27341998531048214442d283d8808b00bc11a813b006a053408d8035156a0114090411b9b9a046c67f41219a020484671414d80560f0c16680f1047e00dc1fb813d832a081a09dc02b11da197412282050dca0f0c07f40f7805e03dc09d802f046a00d409e814d02d904a667f8dcd025235aa0b6c0fd19fe37346b5848b08d103f655a80fc829b009c43f82cd01e2072c0e48243028f0eac1e9413d9b5a36bc0bd8cf500d20aa46b08027059a072c11980ae827700bc476870503de0914163817c81ef00ac3fa88cf0a2215f422280f7127104c60bd83428253122c0cd40f781e203da092c21d05c60c0c72289188243132c1a1411b89960c7a07bc02b10fe25ac16683c303e2050c01b404580d20c82017c035008a00bc3418da31b3e132c2cb80f6805f05340174107806a36246ca808108560d2c13883f3013711d4206894280b3369c6e084cb08560c741388475046d01160ef802f006a01140088059029a2ad4540809305be0b8c7058e451c46041c04d81d1036a06ca083cda71b8236ec16c8cf8808736240218d90813736240218a9880b307cc022c02f03be00d410080450136046c1268121156a0b8c722824f05ca39741718e4503a206c402c80f1042e092c511832b020e34bc2428daa824308f4094411b8bb600d46d38c7f049a36f46dd8591024207a472e8d3315162a5204dcd8d1b12010c54c8a80808b00d404d8125029a136c55a811b05be0b8c7058e45049e011449d87a282372ad40e88553028e071c004815903320f3409e811b190e31ac26582e3069623ec72288d28237177c0e88605007b0b7c17083210db21d540b68067007a00ec2ba857705da1bac08d4125806a31fc0e7812509b6370455a84cb026236f41948d32826331fc2ed8553028e35940988d32824b31fc0e78dbb0b22052c6de82e3024a34ca04dc0351b1a31dc0ea827509b6020455a809b18ee176c2a981471aba34ac098c13111f60dd409d82550bfd09d66c7859101120ab40454253855a0222126c5531501016e02d805c847b024c7564237881a0e741e6834c842f36bc69d8d6d1516372a0efc8bb005d063e680818f190d07762ed83590521051e0788146830f176c0c341b5855a259412d418f935a32f20c3c07705a20d620bfc1d10aed053675680930bb210020a3c49b05a2115c14d41298252085a07cc6bb05a207740a3402f806a00bc11a8da302e6165c3418d9f01ef0ca469640a588ea0c72017c035046a00bc6e685971b2602946e480f71b7e074411b40f7806a053426581cf05b634e2052c0351b9a165c2a985d709b6132c0528dbf1a7207441a582e708ea1b040c7829301f203dc339860106020b1447240a5814a053664287ef08ea249a052c5d70b2e02946d681e902570cac56340a58bae165c04c81e881070f340a7402f846a136c11e803502fe020c0a6802f014a165c1cc84cb05be0b943608e850faa39740958011030e07444e780410495061e6998da7143a36f2095c20118f6320c0958c7f091207440da860e814b37040e88274805f00bc0e78201014a165c1cc84cb00b21b0415682b5031e0a4c0da836506060a240c68a94814b372c6d780a51b81053611e817f006a08d4041814d03be165c1cc82e50d8239740c3824e83bf321c6e580b11a75061e1ee801f029d053611e817f006a08d426d8083005e073c10082750b2e0e6426582e500b21b0472e82ad056a063c125829301e200a4144814f060619141b286091389020e2a985d7156a0b9472e808304da061c26581df00220b9472e8553049a12240a682a4849b0b7c7058da703a2273c557846a83bf077c63d41878aa6061a041c5d7156a0b9c36082df1c16154c1028201010631fc6438c6b03a2273c0c7834b18e60a4c23a840301e2236433989e913f1020e17386c105be382c2eb8553039e07a402c87f3139e063c0038a93055a0854561829306960a2c23a840301f203dc33983a50562020c1ba88de82ff08f411a803504a605fc12682950b2e132c0f382b91905079e0f387ee852b153c01a8c871b9636bc3f7848908ea34ec0c3836907f21eda126c17f039e0a542cb839905ca016427286c11cba0abc15987f3031e0c8c12682d5052e288c2448daa85ab132c2cb8d3717222e34697836b0b1612241b98425085211b41e784770f3105fe1a9817f1906321c2cb84cb05730ca4635417f82fe0a560e782759b9612e469d42538a9e08f411a80350bae2ad412982e51cba09b40c3834b144611d424487ef18f5061e64381871b5d09b616f8e0b039e07a44e7800703162aba129c5d7156a0d4c1ed809905ca0b840f48e5d190e053c012816d18c1093e63f8c830bca31aa125cd651ad2179468f423d846a00d46ca84cb0b2e1a0c04dcd91065234aa029c09b00a60ec44bc423785ce1b045288d38846b17741f342058022007c10241f38022007c4e683dd078e112c15c41e985ce1b040e7833d00b1079e23a834a83bf1224511414f829e0f220e3c1d108d506d6304860d138a20bc4dc417f87323a142cb82e31c8a24fa0a7c483144504ae2fb8c7e82530ab42ee8317051e0a4c25040fd891203f2085c48906bd03f60da82de8117085c0498e6c80b3073c0444035829e00d201bc1230f92) (ReplayFast.packedGroup 6 0x16346e34175856a0c620adc0eb06fe09bc4df815a82e7069c12c81a882db2b2c19041138056044a034c23f00d10566049815881f3176c07c414d8a8a121a09dc535072d04e61bc826080d7024c03541318bb60942097c09305f1014e2ad8052825706dc0ce41298a4a05d2002c00515fd04561c7857e80ab005402a410180ce0eba076c09314a502d60c480b481b315141f040d58ab6014c218895306fe1922047c48b022a0c141e6808e818311843f240b58036010a047c475085902360e9867080eb074452d406d8182023a00dc075011a006a025cd8f03aa0c1a00dc01b00ea33c40258d89015e0362025c0d500e9006e03a808d00ea03b40d5801b074e0054537841d081201b4229802d098a108c73a804a80db005405a80dc80970e9c03680af002a01540a5841d081213442628a6f084625c402580dd0a8e04041df8d6a803701d40768a6f083a10242688971003602bc00a8055029606ac09483a70846111c22f808f042a065c4fe89768253108c20484c51cea0e9c64285d913260402076c08d083a102400a80550296131405780d51b4e36ac0e882db1a5d03666c680f71b1d02062c68dc480371074040801a81ab107400a80d9012a035424a837901da289a06ac1f7037a11c406a412185c2046e3c48e8d0912253a085c55b154d041e06b83408203102426884470a6a117c25f808f108619b41128e5a811b005420e8a6f0f661024046812e81ff04cc58280ec807b177401e40758bba08d403a803c81ef10cc24e40e183a226aa06ac5350a5a005420e8ed9026503060c1820e814b0e7c26280a48167005420e837d01b90236059808c815f005420e8a6f0812153c05a83a081370f344e04081809612b203ac549062e1f1420b86e1067e234402cc61f0515015602a85450b92005420e837b14dd01562a285c91cca29bc2ea8100808b16344bb403d862e1f1474e8325116d006e00d848e805f010c0178545006a165401e842b008a0154265832d1d1a1dd43c483a907f6026c3b940559b4615840858dcc808b00f401a859500860114017854500aa0aec1d3859500b10156017803d074e010c2a28106807b00d40218045005e00f4023860500ea36bc0bd8565043a0c7c181816300a901d601a8595005e00f402380570086158c6d1817306860874578830305c639142a48a850421015e6c485631b0d00f601a8043008a00bc02b803d0c0a157c02f8daf02f6074403a834b08ea10b41e683071b5101d62ca82e31c8a0b7c705831f19ea24fc3408c7a807b06ac2ca85450aca01d46e6805f0996074416f82e30eaa3914040834b08ea10b43fc83cd190a172c01e4081863e33fc012859505c6391416f8e0b127e002c0088c8480eb06ac2b285950a92151403a81d105be0b8c7058e45139e020449f80f1158631cc3fe834a810307442ca82df1c1628ac1718e450a9207a40408303015e132c10e40af831e26ac6e3408183a21524129829080eb16546e084cb1552359403a8cf901e2389c0f4801118fd01d611c80ae80af010c022802f0102015c6ca821d06060e246ca8d8d0232363a034c549037e090c150828a808f011c6d685631b41017e6d3855f1b7d015e6c4855f1b25010e0178035008601a402f80570a92165418b87c51d3a085403a81bf05160a4c06a40758b2a365c1958af080bf01a401a8d890b2a017c1958aac80bf00d401780431b0e01a46c485611b2601146c685490a8a017c09c823f1d39017e18985951b220fcc1f583cd07a20cac1568c771aba0cbc0f5805e80d3010c022802f0a8a00d42af85631b3636846c38595068a1b0402b8af10f8a0d1c10a84750f461fe463c404381fe292c02b8035005e011407080ff1d3a08cc18b80070a8a3624556848b0796054c07b8d93008601d43a7806900ce030412e8cae81ef0ad43f280f70e4503fe0708057008a00d46d38a9501fb165419540e1806a165407080fd12520b7a07ec02f0abe011401a8dbf0b2a015c54a848d056a0c5c17280f78a9239743f140e1805e157c01a8d930b2a015c5568e9d0466118c16f405781c200ba023c5610abe365a022c02f006a15742ac855b008a36840858d96808b00bc2ac80350a9215742ad804700ae2ad402280f71b9a29fc56381e703d2321207bc5490aba15642ad80470216011655a855b0ab215242a28dad008a36ba02bc55b0ab200d402b80f70b2a04ac07040f78ab2156c02b810b006903862a4840080af152401a8dad0b2a0b7c705840114ee2aba023cd871b26362402b84890fda1d9c72e8191062e100455682b50ec501160f3826d18f500be017804501c2011c11a80a6818333e45148aab19f5029e16780a7003a099404840a7859e176c04180090126087c0e480c105fe081a041c2cf0bb6096c14881dd05f60c441d5817d0389011e11a802f01c204ec01a804701060044102809314e1020e01580a7045e2ad46808c6119f60cb417181d70f121b7c0418922808f08d401780e10276011a070c02f008a153c048405580aa33d2053cab51b8233e4034842f0509015e08d8d9280ab2b846804047806a020418f8cf0808b011407b8235005e00d4023805500ae04a46d6405780aa2ad407e81311ac101560138333059a03c40e581c90436090c01b81950756081c02481ad0022015c0534047804623b432e8705048a0b3416380ff018a)) (q (ReplayFast.packedGroup 6 0x2f6457829d074500b62b2854b04fe002c01681bb017a049c26083a281df022c0b640eb844603a6079804881cb0a8c00b80b90aae088c396804906220b2414885ef12ae119c1d040df894a0bdc14040d390562922061c52d09761a2c10140a1803e003c2ab809507ba021c3fc81ff029212f405080ea817f0a7c38540b98aa20a7c0fc81a6816712040a083a4815719ec2c783fd05c5029e11181f50345026e14f8048807732cc01a803b1b51021607d81c080c307ec0ec825f07da057c3f7808500c102462c685931b09000615a8000811f088c0d28263041502360cd822914d6151c2a881a1026e083c14682f1035e18d2045c1010069020e2ec83150d3201f6046867680f70b8474680f71ad6056c671407199ea35840ba8dac80cf019c6d740698b1a37fa033cd6d0166371a02bce35135a0fba027c28d02ee0a3a025cce9056a344a021c2df05ca397470c83c08077019c1614037810e030a015c30f00e10076027801c804f154c102401d800a00bc015802700fa0e9c01b801d002201a4069804108a6127c206803b12e603dc6758ce9032a326201dc03b0642062c07f403b80ae2b72013c02b074e009c2ed89a1006d009e015803b005e157402583a7004e023c021807b19da25cc07b407b95ba03dc19080651959010e03d83a7011e015a01dc02f00560e9c034808f008600ec6328d13015a345a01dc3a70106022c2c9832100ca00ec06f408b98ba07f464a4083992e03bc7008d1d0136380a03dc9730241015e1aa811b0006019408682e080870d540908003007325cc032810c806f0b3c2b0808b014d00ae0218cf50056020c03d402b8086015c0558037012225cc055802b0ac602e46778ce919da317c67580390306075c08981b719ce132c09240b9815600ac2b189730172347468b8d1318ca0b8c2e0837703ae391436f85750f1226ac1e68ca3029e116468840b992e612341728e5d08e600bc262802b08b2102420681068123158c07480e48097052c0874027817215740788027059a012c43f81470391010e01780910086023c03682bf15c60c8203dc28300f50246048802e806f00ac2b183c301e20b34199823f006e0fdc11d813c81230244041c18f0056158c2a787f507b602ac0418241025209a2048c043015602542b1802b021202fc2118105046611640cc818319760244642404380d2010a087c5dd062e39b4045898701260b1c401833b098d01a603485dd046a0c5c02a8e9d0f8a0cdc0df828a80d308d418b80691d3904362c68392820f33e464d819519f503fe0328cba80770b8474686db007503be0478cd081bf023c66340d78b1a380a04ec593192d00ee0eb83d1007602741d440d581fe0edc09940d380e23932066c4491b8902ce2c680f6815b0f440eb8306811f107453784090a16023a048c5630056024204dc065043206b2048c1050122042203fc1cd013501ee01585630a9e233c3fa83d715ed01c604980b280db0194659406b828a078a02dc2930dcd013e03d802e80470914011804f01be15242ae8163041e0cc418880c504d6012415e86b1021a070a002c005005d015e2ee841f0f750016002803d046a006c02b4005805e034c0668095000a007c1ee801108b2002c020807100b610b2002c0cd01a600140de806a800b02b40d580d3000a01ae035807e800b1074002801500d902b601780cd01a602546c380ad017e08b2056cd8719e202b463b40d3819a00bc067c0870149033601e8d8880f701ec18780f10199021e04380930d0102fe2b183dd025e1052056c02b020a08b422c8233084602b465740a5887a2a9c088888f149e151407a83c5071a39941c884988147116400a841d14de10241d980a4812308cc21180ac811f00542ce8a6e810f0f743fc8095010d020e04a87f5021e028c4b580d480ff186c190407b8172013c0118a63048a09ec1078331018a10dc135807f01de033c024406b953a32ba025c87f0aba0b4c0be8a7c807b020c01783f1155a024c00383a700d6127c20e803d0362012c2b38107050e01ea01ec093000e127c20e8091007a024c048861b036a023c069406b87e203c400483a7061e033408e804b0ace035c11a89450c3609dc187840b02ba02fc3f7806a809f02e406f8245059a15241078169009e0a32041c44f01050716248819c8107020c01740cd848a008c08e408387e20e9c06680831176012a041c083019b03346c941b58126001c0c58d08800b001472641b186da0de41248330815b019405640cd8236186c1704005883a29bc1158004815b033405682e8833f122433741878ab2061c35d80770c7e18ec3da40838ac2020a0adc43313b9012e0ad88dd0095056e025815b0b1a37520adc01b0c35034e6f5848903da25740698cbe81ef0b843c4848b0ed2067a025c04b1b19001620484ef0009012e6c48d87009603dc3408d8f011e2ab208ec21307060c4406240f78022010407b843319e103de6c780f7033e3392025cc7707a2012a02ec01107ba007c23e805d08ca056a072c01107ba007c4e680e5078d03a61a4823a81cb14441208535096e14b407440c38aae0f7408e88bd09e2004400f8a370842050421c84a301ca030a0d6c2990e321e8a0cec2b5069d066e0098abc833337041848dc6832f0194190419584320baa0c7c43507be14c20c1c105021208cc21182f282f7) (ReplayFast.packedGroup 6 0x122c047402d805a0aea051c02d0145029601680a8814300b40b3409f805a07a204ec02d0315026e0168386812b00b41944091805a0c72047c02d060902360168954811300b41724087805a16fa006c00d041e084409b8139061629541244085805a03da041c02d0241010e0168042810300b4173404b8096247a032c065006d01fe016834680fb12cc726407b807a373a03ac02d122d01a604f807f02ad018601682de808311e4020405d80ba00da02ac02d05c5014e01682e0809700b422e4039805a25da01bc321005b00cc016806080670e1400e402d805a000c00d859302f500b62ca80348053000c00d4025800600ba000c001004a00a40168053007e033c0198cc900ea3292019c1971a360b7468c402d800200fc2a98029005a25dc6434029804a00fc0008053037a393400a8e35147a00a401b807b14b6345468d8c670b3633ba012c053007e00046aa81d11aae17040198d5905be0b8c1838e0b0eaa39141e68a2b0ae626ac6708d5b195200940ac8e4c8067154c019801f08b200b2019c053007e35546ab800118e200cc670802508b2045c6544033847216f45238423043229bc65440018002014c01f81d100d100060298001009600fc5658aa700d2295c01987890072005420e840913160e7a025c053079a00fc034818d0f6215d42e08dc6800300fc2af854900fa2b2c02a810d01ae012c05280f112e60004048404b814a00e4025407d83e600fc0298acb00aa021c01c80331b8101ee0e881cf1925014e342854f0ab62a042a7855b07ae014c21885cf06fe19243e8813a80f311e414b840f143901de2048813080d01ce520840880e3101c204850b01b101b62af824c80c316346ce405d99e601946584059996602ec67a40378aa600da025c419148a1662020c297015500fe0018004806f1074732809508fe0352016c09502c21fe41ee8087010a0172001c003062e05ac0168555054e01e42558e9d000e0d6c04783bb133500b600185dd02d60c5c03e8037005a1a8440184a6805b000c016823480770c5c2ee816b00fa00dc4028557002e02cc736802d0d4100de1b18e9c805b0c5c2ee816b0f8a3a7403e8083007e016200cc2a71266032c2ac847a800706ac00185d70aaa152c0b5800f854e15542eb800f006e001c4cd81a90af61ef2007c2a70bae003c00c800704ae01e40168619044212c44d74019854e15542eb8018806f029c15385550bae095c03c83110616012457c864309620882016c2a700f2095c2aa85d704ce12c4345852d0925003e15385d70aaa003c06d80bf0352089c3de804901860c44165864a80331eac0b2817305fe1ef2001c5570006006406d80bf02d601241888a37005a210c2f88181001e010409a80a100c200dc01d859300cd00ee033807b00e100de2ed8036803328dc001801901dd00de31380d30515006605f816b0302003c01b80b30032388c07480c902f20d5c10940038aae005c001402d82d603ac1074003800605ac01881ab0206047c2068215044600b41b380b900920c44109823303021134029803b01e203941ff403b807604344b9803901220adc039403b8642026c044402d823e06ac01d8209009603c4712807705de002c014802d01ce05ca016c11f026a09e401f83610059012e01d82330096047c10a8103081a04d401881ab00da0dbc2f88843048e05cc048810d12e600e406982b70c4e01ce060809c80db012c08f803b0412088c0b581ab007e01240d381cd05e20a2c2ed8249014a01ca025c03b0466047c10a8103081a04d401881ab00da0dbc2f8884306c2091c0b980d30c4e00b402580f10259012e16f8e0b1c121394173808d03aa0c840258adf06a20202046cc7f190e320408c8c8480db08cc08f803f12fe069a01dc11f04460854081841b081a04d40b5803104260c44024829f034e05540e682fd05fe023401d806d00e602940868973056e2b22040ccbb056e33fa039cae50122122c4ad8725139e0202036c135023e088c0b582130622012414f81a705fe055416f8e0b05fa00ec081841b011a07340d9806d014a28ac67e804b19fe257c671403b823e04d40788e250076049c1ca8a6c80db04d4081841b0426047c111816b0622012414f8155034e0bfc046803100e60c8404d806d19e9026e07b818b15be33b2046c62710ce16b4292827c80e7047c111816b04260c44024829f042a040c039840d018a002409880fb0113019c6d583271b5100c6009822902d628dc04980ed041e023409c809a8007155c51b80170aae000c01887ab0e1a0734151808903ea012405e8311041902262ab80170166000c3d580310356265c1318acb04de0dc40e6870d018e022415680d101e2389c0b8812c81a3037c19040c78aae005c05980030f5606ac018899706e2098c565826f0e1a03440e68089055a03a406380f11c4e05c409f8122818f05bc19080c7011503a63d984408007088c1138017000602e402480ff002e000c05c80e88007155c00b80b3035603cc0b28173039a076c1b782fd05fe0bc401d8003017b08cc56584e48077088c11380170aae03c41ea800b1c4e00a40b880bd024d000e56582e701661a7c01d800301bf022c01280c480772b2c06f862701f6061401d40f3844e088c14f804901e603fe12380ee81f7010c0c58d6a81e70a7c074c223044e03a2068c0d10285))) (q (q (ReplayFast.packedGroup 5 0x28dc00b801900b9003e6798021003500260048553001d0006000804e80a7000472640238002008a028c00114c5013600081dc8097000405040478002027a021c00104b500ee00088d880670004340402b800222aa005c0010015009e000828c804300cc0158d2d0002009c2278da3004200140008d9d1b420c6c348808901460104722804d1962367c10c85530bae018c02882930149009e0108005117601b42af8d9f004e0a5c6cd8c7900d63672015cd97000200840028015007615142a385530a9e367c1778081010a0174340802b1c4e0e6c20480430b5a03e2021cda11b3601e4696402b805635ea01dc01500ba00043408021000a02040418da106ce3674015c6c10056366c10c87a318f100ae66080ad18b10086000844f1b4600846cf811f042a040c20683271b390086000801700410056537841d0812142c00a8961076a0ee406e4015800201f4537841d0812142c00a8e65073e153c1dc84050a5a015c03b40278162009c6cf401b816e00d200cc0011c69003e732841d12c201ca004c001089d001e177800180360004049800906ce001c5578083158d002600080f11aca0064016800e800f0064007800101e20024003801b005601bc02a8e451aca32ac0708d66803700640c4802e80330014001800f8002010c5784001801e00bc021803b0bae00040078005010a024c2a58007005601c42068d971b3a32c404c821905d6366a007c03b0bae010c049816b0032003c2a54019800e266c11a8e9d062e12ac095801903c10006001802f000603c400d80470002019a023c03b0bae024c2a5800700e2106c2ea802b0006006c002804700aa014c04286df009611d40e08091098a102c21d843f00b1012e216814d079a18bc2bc817f00bd011e246819c807f00b401f40438012007447e81e504e605ac0248311058e090c301828b0326082a01dc093000e00ec023809d008636aa023c04b007634dc04980071b921234021808900a6023c6d586fb0db611d421687f9079a320c3568acf039a075415683f71b3d00ee0258093000e010c01d80471b5a01fc6974047808e11e4040808f0d8212340198da1000617946c940479a72026c03082b50eaa34b4034801c8077024c01d829b1a5d00ee04a80810d82027404985db0c0a00ec2a5802b008e32cc01f8a911b5100ee017803b03090276049829a8097024c025809d015236fc2ed80a700be152a053c0a71a6502a604e804b0012001c03788bb1a7236b4053c479014d027602580931b920d9c6de404b81260024003804b1b7a01bc04e8daa8097123402580930012001c699806f013a34ba04dc48d013501fe23c807e814f) (ReplayFast.packedGroup 4 0x345a004c0650026003c001803d0002006400480551c8a2a446414009801e000c01e802900661dec67e8085008235b2003c0dd083a29bc7328053070210fc1da40018002003c001803d0012021401c8cab0ef6315a000c5d7000e0c2c2a9854b0012003c001803d005206ac016808300720154722801b0432018c1498027055a01d4119820f04621ef41bf861900021dec642401b819a36ea009c00f0026009200bc025001d004e0098d33001e000c00280b5002e023402a808900c2054c72281911c32382c49f801b003a008c69c8c6b19a61a4401088c10472108c0434023801e02d40308e0b00aa391449f801b003a38640448191021631ac010cd391a5e12240cf83ad055a108c2058a4f01ea143c015401d803a042c69c8d1f038a34ba00ecd3919a605d468f401b801e02d469d4017802634cc00785db000e0c2c1888003000a02d4224818700c2011c705801b0556010c1568e5519a6042c071801718d9006e2ac82c10c7e013200cc039001d005e0428c68802700fc007c037001e0074007802100261974018808a8027003c47e8017022a00640098a690336014400583390372012418881508033003c01080230115005e0f2800f80320e9c00d807b001e00640108035002e03f47138d5e80370624010802e803300840178d970aae)) (q (ReplayFast.packedGroup 3 0x3c00180050002003c022803318f500260078001005236bc0078003000a000402a80611c8a382c49f8cf506320ab46d4800d0076016c004400d801e000c0028001002636a40068a911b5500360008015196500260078003000a00040d5803b196631ec14988db0019001e6418a911901000600080090032004c0078003007a020c1d38007003600540168cc48037003c0148041005a3702003c00f0052153c45d8007199e010466840198012003c001803d005a020c00c80971b7622ec0578cca8033003c001803d001e00b40418039003500260078003007a002401680650106006400dc01b117636ea00dcc950066) (ReplayFast.packedGroup 1 0xb800f000600140098001001e028c00480070bae116c025802d18fd001e00780810d823a1449f800718ad002600f8011001500060008da90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29795 : (runProg 6 (evenMask 217) (s29795,get4 s29795 0) p29795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h41 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29795 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3977,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1038,Z5573,Z1038,Z1038⟩,⟨(R Z1897 u33 33),(R Z6384 u118 118),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2997,Z7842,Z2997,Z2997⟩⟩,⟨⟨Z287,Z4613,Z287,Z287⟩,⟨(R u89 Z1292 89),Z5752,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R (R Z6788 u13 13) u77 77) u118 118),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3177⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨(R u96 Z1458 96),Z5864,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2407 48),(R (R Z7081 u13 13) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5334,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z6148,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2675,Z7385,Z2675,Z2675⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1121,Z5634,Z1121,Z1121⟩,⟨(R Z1974 u118 118),Z6448,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3045⟩,⟨⟨Z309,Z4689,Z309,Z309⟩,⟨(R u89 Z1337 89),Z5787,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2238 u105 105),Z6895,(R Z2238 u105 105),(R Z2238 u105 105)⟩,(R Z3262 u119 119)⟩,⟨⟨Z551,Z5055,Z551,Z551⟩,⟨(R u32 Z1523 32),Z5960,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2471 48),(R Z7174 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3501⟩,⟨⟨(R Z930 u81 81),Z5372,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6224 u74 74),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2749,(R (R Z7421 u13 13) u77 77),Z2749,Z2749⟩,Z3767⟩⟩,⟨⟨⟨Z174,Z4309,Z174,Z174⟩,⟨(R u85 Z1177 85),Z5684,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2024 u119 119),Z6664,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3092⟩,⟨⟨(R Z347 u69 69),Z4803,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u89 Z1390 89),Z5816,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2286 112),Z6965,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3324⟩,⟨⟨Z616,Z5189,Z616,Z616⟩,⟨(R u96 Z1561 96),Z6022,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2501 49),(R Z7213 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3564⟩,⟨⟨Z982,Z5407,Z982,Z982⟩,⟨Z1811,Z6286,Z1811,Z1811⟩,⟨(R u55 Z2841 55),(R (R Z7478 u13 13) u77 77),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3821⟩⟩,⟨⟨⟨Z192,Z4465,Z192,Z192⟩,⟨(R u96 Z1229 96),Z5720,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R Z6733 u13 13) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3121⟩,⟨⟨Z380,Z4912,Z380,Z380⟩,⟨(R u32 Z1420 32),Z5842,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2360 48),(R Z7052 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3373⟩,⟨⟨(R Z745 u13 13),Z5267,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1606 96),Z6090,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2616 113),(R (R Z7298 u13 13) u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨Z1015,Z5505,Z1015,Z1015⟩,⟨Z1852,(R (R (R Z6332 u13 13) u77 77) u118 118),Z1852,Z1852⟩,⟨Z2958,Z7536,Z2958,Z2958⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),Z5580,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6398,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3006⟩,⟨⟨Z293,Z4629,Z293,Z293⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5765,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u41 Z2203 41),Z6793,(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3207⟩,⟨⟨Z531,Z5001,Z531,Z531⟩,⟨(R (R Z1490 u13 13) u21 21),Z5868,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2428 112),Z7093,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3454⟩,⟨⟨Z883,Z5338,Z883,Z883⟩,⟨(R u96 Z1657 96),Z6168,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2679,(R (R Z7402 u13 13) u77 77),Z2679,Z2679⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4181,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1127 85),Z5648,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1988,(R Z6582 u118 118),Z1988,Z1988⟩,Z3049⟩,⟨⟨Z316,Z4705,Z316,Z316⟩,⟨Z1348,Z5798,Z1348,Z1348⟩,⟨(R u48 Z2248 48),(R Z6916 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z562,Z5068,Z562,Z562⟩,⟨(R u32 Z1533 32),(R (R Z5970 u13 13) u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2475 112),(R (R Z7183 u74 74) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3508⟩,⟨⟨(R Z934 u81 81),Z5381,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6236 u13 13) u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2756 u50 50),(R (R (R Z7456 u13 13) u77 77) u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3774⟩⟩,⟨⟨⟨Z180,Z4353,Z180,Z180⟩,⟨(R Z1199 u119 119),Z5693,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),(R Z6678 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3101⟩,⟨⟨(R Z352 u69 69),Z4848,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1398 89),Z5826,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u41 Z2306 41),Z7026,(R u41 Z2306 41),(R u41 Z2306 41)⟩,Z3328⟩,⟨⟨Z689,Z5202,Z689,Z689⟩,⟨(R u32 Z1578 32),(R Z6036 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2512 113),(R Z7226 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨(R Z986 u81 81),Z5411,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z6295 u13 13) u77 77),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2866,(R (R Z7486 u13 13) u77 77),Z2866,Z2866⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4501,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1238 96),Z5730,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R Z6748 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z401,Z4923,Z401,Z401⟩,⟨(R u32 Z1430 32),Z5852,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2375 112),Z7062,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3393⟩,⟨⟨Z749,Z5284,Z749,Z749⟩,⟨(R u32 Z1633 32),Z6100,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2645,(R (R Z7304 u13 13) u77 77),Z2645,Z2645⟩,Z3649⟩,⟨⟨Z1019,Z5529,Z1019,Z1019⟩,⟨(R u98 Z1858 98),(R (R Z6344 u13 13) u77 77),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7558 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4021,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5584,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,Z6420,Z1934,Z1934⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z297 u69 69),Z4653,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5775,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2209,Z6860,Z2209,Z2209⟩,(R u55 Z3222 55)⟩,⟨⟨Z539,Z5027,Z539,Z539⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5872,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2432 112),Z7150,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3465⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5355,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1751 98),(R (R (R Z6175 u13 13) u74 74) u77 77),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2687 49),(R (R Z7408 u13 13) u77 77),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4225,Z158,Z158⟩,⟨(R Z1147 u118 118),Z5661,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u55 Z1994 55),Z6596,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3054⟩,⟨⟨Z332,Z4725,Z332,Z332⟩,⟨Z1377,Z5807,Z1377,Z1377⟩,⟨(R u112 Z2269 112),(R (R Z6933 u13 13) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z567,Z5132,Z567,Z567⟩,⟨(R u96 Z1547 96),Z5994,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7194 u13 13) u74 74) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3527⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5391,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1797,Z6258,Z1797,Z1797⟩,⟨(R u55 Z2795 55),(R (R Z7462 u13 13) u77 77),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3800⟩⟩,⟨⟨⟨Z184,Z4401,Z184,Z184⟩,⟨(R u32 Z1209 32),Z5698,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3107⟩,⟨⟨Z357,Z4875,Z357,Z357⟩,⟨(R u89 Z1402 89),Z5830,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2335,Z7036,Z2335,Z2335⟩,Z3337⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5248,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1582 32),(R (R Z6044 u13 13) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2552 113),(R Z7266 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨Z993,Z5415,Z993,Z993⟩,⟨Z1828,(R (R Z6316 u13 13) u77 77),Z1828,Z1828⟩,⟨(R Z2892 u118 118),Z7493,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3847⟩⟩,⟨⟨⟨Z251,Z4529,Z251,Z251⟩,⟨(R u96 Z1245 96),Z5741,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z6763 u74 74),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4936,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1444 96),Z5856,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2385 112),(R (R Z7068 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3399⟩,⟨⟨(R Z774 u77 77),Z5303,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1645 96),(R (R Z6112 u13 13) u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7311,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3663⟩,⟨⟨Z1025,Z5557,Z1025,Z1025⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨Z2978,Z7622,Z2978,Z2978⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5597,Z1114,Z1114⟩,⟨Z1954,(R Z6432 u118 118),Z1954,Z1954⟩,Z3034⟩,⟨⟨Z302,Z4673,Z302,Z302⟩,⟨(R Z1328 u25 25),Z5779,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2233,Z6885,Z2233,Z2233⟩,Z3250⟩,⟨⟨Z545,Z5038,Z545,Z545⟩,⟨Z1519,Z5942,Z1519,Z1519⟩,⟨(R u112 Z2436 112),(R Z7166 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3495⟩,⟨⟨Z923,Z5362,Z923,Z923⟩,⟨(R u98 Z1756 98),(R Z6204 u74 74),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2736,(R (R Z7415 u13 13) u77 77),Z2736,Z2736⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4249,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u55 Z1167 55),Z5671,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2010,Z6620,Z2010,Z2010⟩,Z3078⟩,⟨⟨Z343,Z4776,Z343,Z343⟩,⟨(R Z1382 u25 25),Z5812,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2279 112),(R (R (R Z6941 u13 13) u77 77) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨Z600,Z5164,Z600,Z600⟩,⟨(R u96 Z1557 96),Z6008,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7200 u13 13) u74 74) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3538⟩,⟨⟨Z968,Z5403,Z968,Z968⟩,⟨Z1801,Z6272,Z1801,Z1801⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7467 u13 13) u77 77),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3816⟩⟩,⟨⟨⟨Z188,Z4445,Z188,Z188⟩,⟨(R u32 Z1216 32),Z5706,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z6718,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3114⟩,⟨⟨Z375,Z4900,Z375,Z375⟩,⟨Z1413,Z5834,Z1413,Z1413⟩,⟨(R Z2345 u77 77),(R Z7045 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3352⟩,⟨⟨Z724,Z5257,Z724,Z724⟩,⟨(R u96 Z1602 96),Z6066,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2603 113),(R Z7291 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3617⟩,⟨⟨Z1010,Z5464,Z1010,Z1010⟩,⟨(R u98 Z1846 98),(R (R Z6320 u13 13) u77 77),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2930 113),Z7499,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3855⟩⟩,⟨⟨⟨Z263,Z4549,Z263,Z263⟩,⟨(R u89 Z1284 89),Z5746,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u41 Z2146 41),(R (R Z6780 u13 13) u77 77),(R u41 Z2146 41),(R u41 Z2146 41)⟩,Z3158⟩,⟨⟨Z478,Z4946,Z478,Z478⟩,⟨(R u96 Z1451 96),Z5860,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2389 112),(R (R Z7076 u13 13) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5309,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z6120,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2662,Z7319,Z2662,Z2662⟩,Z3672⟩,⟨⟨Z1030,Z5562,Z1030,Z1030⟩,⟨Z1887,Z6372,Z1887,Z1887⟩,⟨Z2993,(R Z7788 u118 118),Z2993,Z2993⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3981,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1039,Z5574,Z1039,Z1039⟩,⟨Z1899,Z6392,Z1899,Z1899⟩,⟨Z2998,(R Z7848 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z288,Z4617,Z288,Z288⟩,⟨(R u89 Z1293 89),Z5759,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2189,(R (R Z6790 u13 13) u77 77),Z2189,Z2189⟩,Z3181⟩,⟨⟨Z518,Z4996,Z518,Z518⟩,⟨Z1466,Z5865,Z1466,Z1466⟩,⟨(R u48 Z2408 48),Z7082,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5335,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6152 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2676,(R Z7389 u118 118),Z2676,Z2676⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4113,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1122 85),Z5642,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,Z3046⟩,⟨⟨Z310,Z4693,Z310,Z310⟩,⟨(R u89 Z1338 89),Z5788,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2239 u105 105),Z6899,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3264⟩,⟨⟨Z559,Z5056,Z559,Z559⟩,⟨(R u32 Z1530 32),(R Z5964 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2472 112),(R Z7175 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3503⟩,⟨⟨(R Z931 u81 81),Z5374,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6228 u74 74),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2750,(R (R Z7422 u13 13) u77 77),Z2750,Z2750⟩,Z3769⟩⟩,⟨⟨⟨Z175,Z4333,Z175,Z175⟩,⟨(R u85 Z1185 85),Z5686,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2025,Z6666,Z2025,Z2025⟩,Z3093⟩,⟨⟨(R Z348 u69 69),Z4820,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1394,Z5823,Z1394,Z1394⟩,⟨(R u112 Z2287 112),Z6969,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3325⟩,⟨⟨(R Z617 u74 74),Z5192,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1573 32),Z6024,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7219 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3566⟩,⟨⟨(R Z983 u81 81),Z5408,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1812 u97 97),Z6288,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u55 Z2843 55),(R (R (R Z7480 u13 13) u77 77) u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3823⟩⟩,⟨⟨⟨Z193,Z4489,Z193,Z193⟩,⟨(R u96 Z1232 96),Z5724,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6734,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3125⟩,⟨⟨Z385,Z4915,Z385,Z385⟩,⟨(R u32 Z1424 32),Z5843,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2362 48),(R (R Z7053 u13 13) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨(R Z746 u13 13),Z5271,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1607 96),Z6092,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2617 113),(R (R Z7299 u13 13) u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨Z1016,Z5508,Z1016,Z1016⟩,⟨Z1854,(R (R Z6338 u13 13) u77 77),Z1854,Z1854⟩,⟨Z2959,Z7537,Z2959,Z2959⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4005,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5581,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6400,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3009⟩,⟨⟨(R Z294 u69 69),Z4633,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5767,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u41 Z2204 41),Z6804,(R u41 Z2204 41),(R u41 Z2204 41)⟩,(R Z3208 u118 118)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5003,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5869,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2429 112),Z7099,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩,⟨⟨(R Z905 u50 50),Z5339,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1658 96),(R Z6172 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2680,(R (R Z7403 u13 13) u77 77),Z2680,Z2680⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4197,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1129 85),Z5649,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 Z1989 55),(R Z6584 u118 118),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3050⟩,⟨⟨Z320,Z4709,Z320,Z320⟩,⟨(R Z1359 u74 74),Z5801,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2254 48),(R (R Z6917 u13 13) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z563,Z5069,Z563,Z563⟩,⟨(R u32 Z1534 32),Z5974,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7188 u13 13) u74 74) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3509⟩,⟨⟨Z936,Z5386,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6240,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2757 u50 50),(R (R Z7458 u13 13) u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3793⟩⟩,⟨⟨⟨Z181,Z4361,Z181,Z181⟩,⟨Z1201,Z5694,Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R Z6680 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3103⟩,⟨⟨Z353,Z4859,Z353,Z353⟩,⟨(R u89 Z1399 89),Z5827,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u41 Z2312 41),(R Z7029 u118 118),(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3331⟩,⟨⟨(R Z694 u13 13),Z5223,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1579 32),Z6038,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7259 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3577⟩,⟨⟨(R Z988 u81 81),Z5412,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1817 u97 97),(R (R Z6298 u13 13) u77 77),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7487 u13 13) u77 77),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z218 u13 13) u21 21),Z4509,(R (R Z218 u13 13) u21 21),(R (R Z218 u13 13) u21 21)⟩,⟨(R u96 Z1241 96),Z5731,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z6749 u13 13) u74 74) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3131 u57 57)⟩,⟨⟨Z403,Z4927,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5853,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2376 112),(R Z7063 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394⟩,⟨⟨(R Z771 u77 77),Z5292,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6104 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R (R Z7305 u13 13) u77 77),Z2646,Z2646⟩,Z3651⟩,⟨⟨Z1021,Z5543,Z1021,Z1021⟩,⟨(R u98 Z1859 98),(R (R Z6346 u13 13) u77 77),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7559 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5585,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1946 u34 34),Z6426,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z298 u69 69),Z4657,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1307,Z5776,Z1307,Z1307⟩,⟨Z2223,Z6873,Z2223,Z2223⟩,(R u55 Z3225 55)⟩,⟨⟨Z541,Z5028,Z541,Z541⟩,⟨(R u89 Z1505 89),Z5874,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2433 112),Z7161,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3488⟩,⟨⟨Z920,Z5357,Z920,Z920⟩,⟨(R u98 Z1752 98),(R Z6184 u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7409 u13 13) u77 77),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3759⟩⟩,⟨⟨⟨Z159,Z4229,Z159,Z159⟩,⟨Z1148,Z5666,Z1148,Z1148⟩,⟨(R u55 Z1996 55),Z6600,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3074⟩,⟨⟨Z333,Z4729,Z333,Z333⟩,⟨Z1378,Z5808,Z1378,Z1378⟩,⟨(R u112 Z2273 112),(R (R Z6937 u13 13) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z588,Z5137,Z588,Z588⟩,⟨(R u96 Z1548 96),Z5996,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7196 u13 13) u74 74) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3528⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5393,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1798,Z6260,Z1798,Z1798⟩,⟨(R u55 Z2796 55),(R (R (R Z7463 u13 13) u77 77) u118 118),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3810⟩⟩,⟨⟨⟨Z185,Z4405,Z185,Z185⟩,⟨(R u32 Z1210 32),Z5700,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3108⟩,⟨⟨Z359,Z4877,Z359,Z359⟩,⟨Z1403,Z5831,Z1403,Z1403⟩,⟨(R Z2342 u105 105),(R (R (R Z7038 u13 13) u74 74) u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3339⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5252,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1599 96),Z6046,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7267 u74 74) u118 118),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3614⟩,⟨⟨Z995,Z5416,Z995,Z995⟩,⟨(R Z1839 u34 34),(R (R Z6317 u13 13) u77 77),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2921 113),Z7495,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3848⟩⟩,⟨⟨⟨Z256,Z4533,Z256,Z256⟩,⟨(R u96 Z1247 96),Z5742,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R Z6764 u13 13) u77 77),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,(R Z3155 u117 117)⟩,⟨⟨Z471,Z4939,Z471,Z471⟩,⟨(R u96 Z1445 96),Z5857,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2386 112),(R (R Z7069 u13 13) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3412⟩,⟨⟨Z775,Z5305,Z775,Z775⟩,⟨(R u96 Z1646 96),Z6116,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7315 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3665⟩,⟨⟨Z1027,Z5558,Z1027,Z1027⟩,⟨Z1873,Z6351,Z1873,Z1873⟩,⟨Z2987,Z7630,Z2987,Z2987⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u21 21),Z5615,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1955 98),Z6440,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3035⟩,⟨⟨Z303,Z4677,Z303,Z303⟩,⟨(R Z1329 u25 25),Z5784,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2235,(R (R Z6886 u13 13) u77 77),Z2235,Z2235⟩,(R Z3259 u119 119)⟩,⟨⟨Z546,Z5043,Z546,Z546⟩,⟨(R u32 Z1520 32),Z5954,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2437 112),Z7171,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3496⟩,⟨⟨Z924,Z5363,Z924,Z924⟩,⟨(R u98 Z1757 98),(R Z6212 u74 74),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2738,(R (R Z7417 u13 13) u77 77),Z2738,Z2738⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4289,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u55 Z1168 55),Z5679,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2014,Z6624,Z2014,Z2014⟩,Z3080⟩,⟨⟨Z344,Z4778,Z344,Z344⟩,⟨(R Z1386 u25 25),Z5813,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u112 Z2280 112),(R (R Z6944 u13 13) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨(R Z612 u74 74),Z5171,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1558 96),(R Z6010 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7201 u13 13) u74 74) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3539⟩,⟨⟨Z971,Z5404,Z971,Z971⟩,⟨Z1808,(R Z6274 u118 118),Z1808,Z1808⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R (R Z7474 u13 13) u77 77) u118 118),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3817⟩⟩,⟨⟨⟨Z189,Z4449,Z189,Z189⟩,⟨(R u32 Z1218 32),Z5707,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z6725,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3115⟩,⟨⟨Z377,Z4901,Z377,Z377⟩,⟨(R u32 Z1414 32),Z5835,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7047 u74 74),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3357⟩,⟨⟨Z741,Z5263,Z741,Z741⟩,⟨(R u96 Z1603 96),Z6078,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2604 113),(R Z7292 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3618⟩,⟨⟨Z1011,Z5480,Z1011,Z1011⟩,⟨(R u98 Z1847 98),(R (R Z6326 u13 13) u77 77),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7500,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3856⟩⟩,⟨⟨⟨Z267,Z4569,Z267,Z267⟩,⟨(R u89 Z1286 89),Z5747,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2162 u34 34),(R (R Z6784 u13 13) u77 77),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3163⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4947,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5861,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5312,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z6134,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2663,(R Z7327 u118 118),Z2663,Z2663⟩,Z3675⟩,⟨⟨Z1031,Z5563,Z1031,Z1031⟩,⟨(R Z1892 u33 33),Z6378,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2994,(R Z7790 u118 118),Z2994,Z2994⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1040,Z5576,Z1040,Z1040⟩,⟨(R (R Z1919 u69 69) u97 97),Z6395,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2999⟩,⟨⟨Z289,Z4621,Z289,Z289⟩,⟨(R u89 Z1296 89),Z5760,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u41 Z2193 41),(R (R Z6791 u13 13) u77 77),(R u41 Z2193 41),(R u41 Z2193 41)⟩,Z3184⟩,⟨⟨Z519,Z4998,Z519,Z519⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z5866,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨(R u48 Z2410 48),Z7086,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5336,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1655 96),Z6160,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2677,(R Z7391 u118 118),Z2677,Z2677⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1124 85),Z5643,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1978,Z6578,Z1978,Z1978⟩,Z3047⟩,⟨⟨Z314,Z4697,Z314,Z314⟩,⟨(R u89 Z1340 89),Z5794,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2240,Z6900,Z2240,Z2240⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z560,Z5062,Z560,Z560⟩,⟨(R u32 Z1531 32),Z5966,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2473 112),(R Z7179 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3505⟩,⟨⟨(R Z932 u81 81),Z5376,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6232 u74 74),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2754,(R (R Z7453 u13 13) u77 77),Z2754,Z2754⟩,Z3771⟩⟩,⟨⟨⟨Z177,Z4345,Z177,Z177⟩,⟨(R u85 Z1186 85),Z5687,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2027 u119 119),Z6668,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3099⟩,⟨⟨(R Z349 u69 69),Z4843,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1395,Z5824,Z1395,Z1395⟩,⟨Z2295,Z7024,Z2295,Z2295⟩,Z3326⟩,⟨⟨Z671,Z5196,Z671,Z671⟩,⟨(R u32 Z1575 32),Z6030,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2506 113),(R Z7221 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩,⟨⟨(R Z984 u81 81),Z5409,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1813 u97 97),Z6292,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u55 Z2844 55),(R (R (R Z7481 u13 13) u77 77) u118 118),(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4493,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z5726,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6746,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3126 u57 57)⟩,⟨⟨Z386,Z4916,Z386,Z386⟩,⟨(R u32 Z1425 32),Z5848,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2363 48),Z7054,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3378⟩,⟨⟨(R Z747 u13 13),Z5274,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1608 96),Z6094,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2626 u119 119),(R (R Z7301 u13 13) u77 77),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3645⟩,⟨⟨Z1017,Z5513,Z1017,Z1017⟩,⟨(R u98 Z1856 98),(R (R Z6340 u13 13) u77 77),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2962,(R Z7541 u118 118),Z2962,Z2962⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4009,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5582,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1924,Z6414,Z1924,Z1924⟩,Z3018⟩,⟨⟨(R Z295 u69 69),Z4641,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5772,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u41 Z2205 41),Z6815,(R u41 Z2205 41),(R u41 Z2205 41)⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5015,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1499 89),Z5870,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2430 112),Z7106,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3460⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5351,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u98 Z1749 98),(R (R (R Z6173 u13 13) u74 74) u77 77),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z7405 u13 13) u77 77),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3708⟩⟩,⟨⟨⟨Z139,Z4209,Z139,Z139⟩,⟨Z1133,Z5652,Z1133,Z1133⟩,⟨Z1990,Z6592,Z1990,Z1990⟩,Z3051⟩,⟨⟨(R Z323 u3 3),Z4713,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1360,Z5805,Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z6930,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z564,Z5071,Z564,Z564⟩,⟨(R u32 Z1535 32),Z5978,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7189 u13 13) u74 74) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3510⟩,⟨⟨Z941,Z5388,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6242,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2759 u50 50),(R (R Z7459 u13 13) u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3794⟩⟩,⟨⟨⟨Z182,Z4389,Z182,Z182⟩,⟨(R u32 Z1203 32),Z5695,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),(R Z6684 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3104⟩,⟨⟨Z354,Z4862,Z354,Z354⟩,⟨(R u89 Z1400 89),Z5828,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2319 u13 13),(R Z7030 u118 118),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3333⟩,⟨⟨(R Z695 u13 13),Z5229,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1580 32),Z6040,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2550 113),(R (R Z7260 u74 74) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3591⟩,⟨⟨Z989,Z5413,Z989,Z989⟩,⟨Z1818,(R (R Z6300 u13 13) u77 77),Z1818,Z1818⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z7488 u13 13) u77 77),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3830⟩⟩,⟨⟨⟨Z247,Z4521,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5738,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z6755 u74 74),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3147⟩,⟨⟨Z404,Z4931,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5854,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2377 112),Z7066,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395⟩,⟨⟨(R Z772 u77 77),Z5299,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1643 96),Z6108,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R (R Z7306 u13 13) u77 77),Z2647,Z2647⟩,Z3656⟩,⟨⟨Z1023,Z5547,Z1023,Z1023⟩,⟨(R u98 Z1860 98),(R (R Z6348 u13 13) u77 77),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7560 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4029,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1095,Z5586,Z1095,Z1095⟩,⟨(R Z1950 u34 34),Z6428,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z299,Z4665,Z299,Z299⟩,⟨Z1326,Z5777,Z1326,Z1326⟩,⟨Z2224,(R Z6876 u118 118),Z2224,Z2224⟩,(R u55 Z3226 55)⟩,⟨⟨Z542,Z5030,Z542,Z542⟩,⟨(R u85 Z1507 85),Z5930,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2434 112),Z7162,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3489⟩,⟨⟨Z921,Z5359,Z921,Z921⟩,⟨(R u98 Z1753 98),(R Z6198 u74 74),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7410 u13 13) u77 77),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3760⟩⟩,⟨⟨⟨Z160,Z4233,Z160,Z160⟩,⟨(R u55 Z1155 55),Z5668,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2004,Z6608,Z2004,Z2004⟩,Z3075⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨Z1380,Z5810,Z1380,Z1380⟩,⟨(R u112 Z2274 112),(R (R Z6938 u13 13) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318⟩,⟨⟨Z590,Z5148,Z590,Z590⟩,⟨(R u96 Z1549 96),Z6000,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2481 112),(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3533⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5394,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1799,Z6264,Z1799,Z1799⟩,⟨(R u55 Z2797 55),(R (R Z7465 u13 13) u77 77),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3811⟩⟩,⟨⟨⟨Z186,Z4409,Z186,Z186⟩,⟨(R u32 Z1212 32),Z5702,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z6712,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3109⟩,⟨⟨Z366,Z4890,Z366,Z366⟩,⟨Z1406,Z5832,Z1406,Z1406⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7039 u74 74),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3341⟩,⟨⟨(R Z721 u77 77),Z5254,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1600 96),Z6048,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2557 113),(R Z7282 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩,⟨⟨Z999,Z5417,Z999,Z999⟩,⟨(R Z1844 u34 34),(R (R Z6318 u13 13) u77 77),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2924 113),(R Z7496 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3852⟩⟩,⟨⟨⟨Z261,Z4537,Z261,Z261⟩,⟨(R u89 Z1281 89),Z5743,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,Z6776,Z2136,Z2136⟩,(R Z3156 u117 117)⟩,⟨⟨Z472,Z4940,Z472,Z472⟩,⟨(R u96 Z1446 96),Z5858,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2387 112),(R (R Z7073 u13 13) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3417⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5306,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z6118,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7317,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3668⟩,⟨⟨Z1028,Z5560,Z1028,Z1028⟩,⟨Z1875,Z6352,Z1875,Z1875⟩,⟨Z2988,Z7631,Z2988,Z2988⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u21 21),Z5618,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1957 98),Z6442,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3041⟩,⟨⟨Z304,Z4681,Z304,Z304⟩,⟨Z1333,Z5785,Z1333,Z1333⟩,⟨(R Z2236 u105 105),Z6887,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3260⟩,⟨⟨Z547,Z5046,Z547,Z547⟩,⟨(R u32 Z1521 32),Z5956,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2457 48),Z7172,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3498⟩,⟨⟨Z926,Z5369,Z926,Z926⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6214 u74 74) u118 118),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2743,(R (R (R Z7418 u13 13) u77 77) u118 118),Z2743,Z2743⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4293,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1169 u21 21),Z5681,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2016,Z6628,Z2016,Z2016⟩,Z3086⟩,⟨⟨Z345,Z4780,Z345,Z345⟩,⟨(R u89 Z1388 89),Z5814,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2281 112),(R (R Z6945 u13 13) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨(R Z613 u74 74),Z5183,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1559 96),(R Z6012 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2485 112),(R Z7202 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3540⟩,⟨⟨Z979,Z5405,Z979,Z979⟩,⟨Z1809,(R Z6276 u118 118),Z1809,Z1809⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7476 u13 13) u77 77),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3818⟩⟩,⟨⟨⟨Z190,Z4457,Z190,Z190⟩,⟨(R u32 Z1219 32),Z5713,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6729,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3119⟩,⟨⟨Z378,Z4903,Z378,Z378⟩,⟨(R u32 Z1418 32),Z5836,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R Z7048 u74 74) u118 118),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3359⟩,⟨⟨Z742,Z5264,Z742,Z742⟩,⟨(R u96 Z1604 96),Z6080,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2605 113),(R (R Z7293 u13 13) u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩,⟨⟨Z1012,Z5482,Z1012,Z1012⟩,⟨(R u98 Z1848 98),(R (R Z6328 u13 13) u77 77),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7533,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3857⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4601,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 Z1287 89),Z5749,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u98 Z2176 98),(R (R Z6785 u13 13) u77 77),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3166⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4970,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5862,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2402 48),(R (R Z7079 u13 13) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3430⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5330,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z6136,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2664,Z7371,Z2664,Z2664⟩,Z3677⟩,⟨⟨Z1036,Z5564,Z1036,Z1036⟩,⟨(R Z1894 u33 33),Z6379,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2995,Z7805,Z2995,Z2995⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z5577,Z1041,Z1041⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6396,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3005⟩,⟨⟨Z292,Z4625,Z292,Z292⟩,⟨(R u89 Z1299 89),Z5764,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u41 Z2202 41),(R (R Z6792 u13 13) u77 77),(R u41 Z2202 41),(R u41 Z2202 41)⟩,(R Z3206 u118 118)⟩,⟨⟨Z522,Z4999,Z522,Z522⟩,⟨(R (R Z1488 u21 21) u25 25),Z5867,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2411 48),Z7087,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5337,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1656 96),Z6164,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2678,(R (R Z7398 u13 13) u77 77),Z2678,Z2678⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4169,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1126 85),Z5646,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1983 55),Z6580,(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z3048⟩,⟨⟨Z315,Z4701,Z315,Z315⟩,⟨(R u89 Z1342 89),Z5795,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2241 u105 105),(R Z6904 u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z561,Z5067,Z561,Z561⟩,⟨(R u32 Z1532 32),Z5968,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2474 112),(R Z7182 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3506⟩,⟨⟨(R Z933 u81 81),Z5378,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1765,(R (R Z6234 u13 13) u77 77),Z1765,Z1765⟩,⟨(R Z2755 u50 50),(R (R Z7455 u13 13) u77 77),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3773⟩⟩,⟨⟨⟨Z179,Z4349,Z179,Z179⟩,⟨(R u85 Z1188 85),Z5692,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2028 u119 119),Z6672,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3100⟩,⟨⟨(R Z350 u69 69),Z4846,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1397 89),Z5825,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2303,Z7025,Z2303,Z2303⟩,Z3327⟩,⟨⟨Z688,Z5198,Z688,Z688⟩,⟨(R u32 Z1577 32),(R Z6034 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2508 113),(R Z7225 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩,⟨⟨(R Z985 u81 81),Z5410,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1814 u97 97),(R (R Z6294 u13 13) u77 77),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u55 Z2847 55),(R (R (R Z7482 u13 13) u77 77) u118 118),(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4497,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1236 96),Z5727,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z6747,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3127 u57 57)⟩,⟨⟨Z400,Z4921,Z400,Z400⟩,⟨(R u32 Z1426 32),Z5849,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2364 48),Z7060,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3384⟩,⟨⟨(R Z748 u13 13),Z5283,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1629 32),Z6096,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2628,(R (R (R Z7302 u13 13) u77 77) u118 118),Z2628,Z2628⟩,Z3647⟩,⟨⟨Z1018,Z5526,Z1018,Z1018⟩,⟨(R u98 Z1857 98),(R (R Z6342 u13 13) u77 77),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2965,Z7554,Z2965,Z2965⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5583,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1927,Z6416,Z1927,Z1927⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z296 u69 69),Z4645,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5774,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2208,Z6816,Z2208,Z2208⟩,Z3211⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5024,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5871,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2431 112),Z7146,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3462⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5353,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u98 Z1750 98),(R (R (R Z6174 u13 13) u74 74) u77 77),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2686 49),(R (R (R Z7406 u13 13) u77 77) u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4221,Z141,Z141⟩,⟨Z1138,Z5658,Z1138,Z1138⟩,⟨(R u55 Z1993 55),Z6594,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3052⟩,⟨⟨Z331,Z4717,Z331,Z331⟩,⟨Z1369,Z5806,Z1369,Z1369⟩,⟨(R u48 Z2261 48),(R (R Z6932 u13 13) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z565,Z5092,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5980,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7193 u13 13) u74 74) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3512⟩,⟨⟨(R Z958 u51 51),Z5389,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1796,Z6244,Z1796,Z1796⟩,⟨(R u55 Z2789 55),(R (R Z7460 u13 13) u77 77),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3799⟩⟩,⟨⟨⟨Z183,Z4397,Z183,Z183⟩,⟨(R u32 Z1206 32),Z5697,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),(R Z6688 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3105⟩,⟨⟨Z356,Z4865,Z356,Z356⟩,⟨(R u89 Z1401 89),Z5829,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2329,Z7034,Z2329,Z2329⟩,Z3335⟩,⟨⟨Z697,Z5231,Z697,Z697⟩,⟨(R u32 Z1581 32),(R (R Z6042 u13 13) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7263 u74 74),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3595⟩,⟨⟨Z992,Z5414,Z992,Z992⟩,⟨Z1827,(R (R Z6314 u13 13) u77 77),Z1827,Z1827⟩,⟨(R (R Z2890 u118 118) u119 119),Z7492,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3842⟩⟩,⟨⟨⟨Z249,Z4525,Z249,Z249⟩,⟨(R u96 Z1244 96),Z5739,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R Z6756 u74 74),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,(R Z3152 u117 117)⟩,⟨⟨Z405,Z4933,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5855,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2378 112),Z7067,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397⟩,⟨⟨(R Z773 u77 77),Z5302,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1644 96),(R (R Z6110 u13 13) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,Z7307,Z2648,Z2648⟩,Z3660⟩,⟨⟨Z1024,Z5548,Z1024,Z1024⟩,⟨Z1869,Z6349,Z1869,Z1869⟩,⟨Z2976,Z7620,Z2976,Z2976⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4033,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1113,Z5593,Z1113,Z1113⟩,⟨(R u98 Z1951 98),(R Z6430 u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3032⟩,⟨⟨Z300,Z4669,Z300,Z300⟩,⟨Z1327,Z5778,Z1327,Z1327⟩,⟨Z2232,Z6883,Z2232,Z2232⟩,Z3234⟩,⟨⟨Z544,Z5036,Z544,Z544⟩,⟨(R u89 (R u85 Z1510 85) 89),(R Z5934 u118 118),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2435 112),(R Z7165 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3493⟩,⟨⟨Z922,Z5360,Z922,Z922⟩,⟨(R u98 Z1755 98),(R Z6200 u74 74),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2698 49),(R (R Z7414 u13 13) u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3761⟩⟩,⟨⟨⟨Z161,Z4245,Z161,Z161⟩,⟨(R u55 Z1166 55),Z5669,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2007,(R Z6612 u118 118),Z2007,Z2007⟩,Z3077⟩,⟨⟨Z336,Z4758,Z336,Z336⟩,⟨(R Z1381 u25 25),Z5811,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2275 112),(R (R Z6940 u13 13) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨Z591,Z5151,Z591,Z591⟩,⟨(R u96 Z1556 96),Z6006,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7199 u13 13) u74 74) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3536⟩,⟨⟨Z967,Z5399,Z967,Z967⟩,⟨Z1800,Z6270,Z1800,Z1800⟩,⟨(R u55 Z2807 55),(R (R Z7466 u13 13) u77 77),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3813⟩⟩,⟨⟨⟨Z187,Z4417,Z187,Z187⟩,⟨(R u32 Z1215 32),Z5704,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2053,(R (R Z6716 u13 13) u77 77),Z2053,Z2053⟩,Z3113⟩,⟨⟨Z374,Z4897,Z374,Z374⟩,⟨Z1411,Z5833,Z1411,Z1411⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7040 u74 74),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3351⟩,⟨⟨(R Z723 u74 74),Z5255,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1601 96),Z6050,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7286 u74 74) u118 118),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3616⟩,⟨⟨Z1005,Z5453,Z1005,Z1005⟩,⟨(R u98 Z1845 98),(R (R Z6319 u13 13) u77 77),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7498,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3854⟩⟩,⟨⟨⟨Z262,Z4545,Z262,Z262⟩,⟨(R u89 Z1283 89),Z5745,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u41 Z2142 41),(R (R Z6779 u13 13) u77 77),(R u41 Z2142 41),(R u41 Z2142 41)⟩,(R Z3157 u117 117)⟩,⟨⟨Z475,Z4942,Z475,Z475⟩,⟨(R u96 Z1450 96),Z5859,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2388 112),(R (R Z7074 u13 13) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3420⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5308,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z6119,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7318,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3670⟩,⟨⟨Z1029,Z5561,Z1029,Z1029⟩,⟨Z1886,Z6366,Z1886,Z1886⟩,⟨Z2989,Z7784,Z2989,Z2989⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4097,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1120 u21 21),Z5624,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1959,Z6444,Z1959,Z1959⟩,Z3043⟩,⟨⟨Z308,Z4685,Z308,Z308⟩,⟨(R u89 Z1335 89),Z5786,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2237 u105 105),Z6888,(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R Z3261 u119 119)⟩,⟨⟨Z548,Z5053,Z548,Z548⟩,⟨(R u32 Z1522 32),Z5958,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z7173 u13 13) u74 74) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3500⟩,⟨⟨Z927,Z5370,Z927,Z927⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z6216 u74 74) u118 118),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2748,(R (R Z7420 u13 13) u77 77),Z2748,Z2748⟩,Z3765⟩⟩,⟨⟨⟨Z173,Z4301,Z173,Z173⟩,⟨(R u85 Z1175 85),Z5683,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2018,(R Z6656 u118 118),Z2018,Z2018⟩,Z3087⟩,⟨⟨Z346,Z4793,Z346,Z346⟩,⟨(R u89 Z1389 89),Z5815,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2285 112),(R Z6954 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3323⟩,⟨⟨(R Z614 u74 74),Z5186,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1560 96),Z6020,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2487 112),(R Z7206 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3542⟩,⟨⟨Z980,Z5406,Z980,Z980⟩,⟨Z1810,Z6284,Z1810,Z1810⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z7477 u13 13) u77 77),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3820⟩⟩,⟨⟨⟨Z191,Z4461,Z191,Z191⟩,⟨(R u32 Z1221 32),Z5714,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6732,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3120⟩,⟨⟨Z379,Z4905,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5837,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2351 48),(R Z7051 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3363⟩,⟨⟨Z743,Z5266,Z743,Z743⟩,⟨(R u96 Z1605 96),(R Z6084 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2615 113),(R (R Z7294 u13 13) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3620⟩,⟨⟨Z1014,Z5487,Z1014,Z1014⟩,⟨Z1850,(R (R (R Z6330 u13 13) u77 77) u118 118),Z1850,Z1850⟩,⟨Z2946,(R Z7534 u118 118),Z2946,Z2946⟩,Z3858⟩⟩,⟨⟨⟨Z285,Z4605,Z285,Z285⟩,⟨(R u89 Z1290 89),Z5751,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u98 Z2179 98),(R (R Z6787 u13 13) u77 77),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3167⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4973,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5863,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2405 48),(R (R Z7080 u13 13) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5332,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z6140,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2670,Z7374,Z2670,Z2670⟩,Z3694⟩,⟨⟨Z1037,Z5565,Z1037,Z1037⟩,⟨(R Z1896 u33 33),Z6380,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2996,(R Z7836 u118 118),Z2996,Z2996⟩,Z3973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29795 ok29795)
