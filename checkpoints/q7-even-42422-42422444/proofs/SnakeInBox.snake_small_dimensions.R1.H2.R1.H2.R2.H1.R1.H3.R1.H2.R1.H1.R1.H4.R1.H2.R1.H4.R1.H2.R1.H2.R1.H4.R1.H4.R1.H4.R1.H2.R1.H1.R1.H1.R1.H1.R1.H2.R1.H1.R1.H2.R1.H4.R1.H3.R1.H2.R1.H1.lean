import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s37029 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506487) (lf 9224480004834669281302) (lf 286731)) (node (lf 8560118009301034123428) (lf 1135026961187029027) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99739700883462732043010058) (lf 9150666020136072118318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621449384) (lf 1157560358258262098) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 25840603766799) (lf 3211625) (lf 9224416983027188301898) (lf 25840603766799)) (node (lf 16308936851) (lf 7822230218754297856024) (lf 16308936851) (lf 16308936851)) (node (lf 1728595) (lf 9150666037728258162766) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 5534662810227242549260) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963857191877664914) (lf 1116971880478695440) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1414197357364871227) (lf 8855274910680699322396) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901657) (lf 909815644810723340) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 9224479999337111142412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 1144001175226966046) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 8043555127638289121320) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157552657650221078) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 882795691481792532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 9002920925262728740900) (lf 40134926082057)) (node (lf 11879686285) (lf 6641530507245635469328) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 9298239976024551850036) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554573095116) (lf 7748263089678137262088) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 927837191354318991) (lf 3539313) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443187381) (lf 9150566928849641881624) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158341) (lf 9372026973210245202010) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672243) (lf 1044912086343385100) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119309428007049) (lf 981868287690563608) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 8855419025868775440412) (lf 4094009373) (lf 4094009373)) (node (lf 6376087627) (lf 738678859104550926) (lf 6376087627) (lf 6376087627)) (node (lf 9445872513900345000124) (lf 9002686725987477143566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 981880382318559267) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459208065542299714) (lf 7896026211044618059816) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1056849) (lf 1157552658589745188) (lf 1056849) (lf 1056849)) (node (lf 3326231) (lf 1126007667169984532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900812294652502148) (lf 3408207) (lf 8560199068592405823526) (lf 900812294652502148)) (node (lf 11879702695) (lf 7379481334988652527632) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 9371846811632964010042) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7453160220494521352200) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292327) (lf 9150296715071022415900) (lf 12819292327) (lf 12819292327)) (node (lf 134705007206597) (lf 88519813005320) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 7748371178268217606156) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1270064574955225098) (lf 963856087935901724) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 8523341883) (lf 6862972508620426952734) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051466) (lf 1107974028549603342) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105597) (lf 9224119712466432475150) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348203042) (lf 1144014369366392867) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14362984648) (lf 9371927866530652176424) (lf 14362984648) (lf 14362984648)) (node (lf 9445732885817342951584) (lf 1107976778603741222) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 7231862349700968775702) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797121271134789642) (lf 3539291) (lf 9224281871739832057924) (lf 9887797121271134789642)) (node (lf 7583703057) (lf 8043483061248158040088) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 8855392028460266979400) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 9224254817156718952456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650343447) (lf 3506559) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 16577650899) (lf 1107974028146950152) (lf 16577650899) (lf 16577650899)) (node (lf 69827377979451) (lf 9076680866765797359628) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 2080563215) (lf 819741998096760862) (lf 2080563215) (lf 2080563215)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 127554154201108) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 9003056021156922195982) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678565896) (lf 1144027563506122819) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638077641) (lf 7822230230848925761582) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1126007669787672644) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 9076680872263355498518) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1196164) (lf 3408193) (lf 8560036937906308562980) (lf 1196164)) (node (lf 8560118009301034107016) (lf 1144046255204073539) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 7822257255745224917044) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007723) (lf 1157560359734657128) (lf 1007723) (lf 1007723))) (node (node (lf 43433863667727) (lf 3162479) (lf 9003056058540317540434) (lf 43433863667727)) (node (lf 16308986003) (lf 9371765728147973521432) (lf 16308986003) (lf 16308986003)) (node (lf 1522266157846519874) (lf 8855419056655101018196) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9150688575524852891828) (lf 7453124193896525578252) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1253401) (lf 702645107102547992) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 7527172387765978988572) (lf 1564859) (lf 1564859)) (node (lf 16711885015) (lf 1157552656979132428) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 882783596853755918) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 981877083783626787) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 7822203205952626606120) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157562553255018518) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 1125990074983677972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454789) (lf 3162443) (lf 9224317882944665042980) (lf 92918464454789)) (node (lf 1417381) (lf 7822122127965194256400) (lf 1417381) (lf 1417381)) (node (lf 121509793849541) (lf 8855337975369133785142) (lf 121509793849541) (lf 121509793849541)) (node (lf 138553767592108) (lf 6051171642093026263048) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 26939175854093) (lf 3342709) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 6198817663272125448220) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 9298276037806919712880) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672183) (lf 6051207673089068548108) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 1134990677302861848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 9298239962830412316700) (lf 12685107373) (lf 12685107373)) (node (lf 8255135827) (lf 747675612126429198) (lf 8255135827) (lf 8255135827)) (node (lf 115457138711704186634616894) (lf 7453223274187839537166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413499013) (lf 1135002771931029550) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 7379535391378320605224) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 1157560355171254308) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 1107996566926999572) (lf 3473689) (lf 3473689)))) (node (node (node (lf 5033271307) (lf 3195219) (lf 8560235097389424853030) (lf 5033271307)) (node (lf 12819226767) (lf 7379535378184181071888) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 9150539925943575281722) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011328954544) (lf 7453223270889304653832) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1237139) (lf 3244411) (lf 1237139) (lf 1237139)) (node (lf 16577388711) (lf 6862945485923151052828) (lf 16577388711) (lf 16577388711)) (node (lf 1098997070630109380) (lf 738678858701897736) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445145505848) (lf 9224110704167666089996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946329101) (lf 1080949679992365084) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 7822230222052832739358) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 88520752545812) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 9002893891570336563214) (lf 3187075) (lf 3187075))) (node (node (lf 11678318759) (lf 981886979388497978) (lf 11678318759) (lf 11678318759)) (node (lf 1753294) (lf 9298275998224501112872) (lf 1753294) (lf 1753294)) (node (lf 1990885) (lf 909834881834975265) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 9076536757075279380502) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95118293049477) (lf 3440993) (lf 9224317900536851087428) (lf 95118293049477)) (node (lf 16174686383) (lf 7822131139562495524888) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 9298140907827865796680) (lf 5436416017) (lf 5436416017)) (node (lf 1675407239156768852) (lf 9076707886164538376200) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252047977422454807) (lf 702640711203520528) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639145) (lf 8043591149838238384156) (lf 12416639145) (lf 12416639145)) (node (lf 14967038103) (lf 88520081440780) (lf 14967038103) (lf 14967038103)) (node (lf 69827243630683) (lf 9002920912068589207564) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 6375596047) (lf 918821190502998046) (lf 6375596047) (lf 6375596047)) (node (lf 499769) (lf 8043708244528061857822) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 141303753916436) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 9224470993237368012814) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 1135023662652096547) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 8855337970971087274030) (lf 15638012041) (lf 15638012041)) (node (lf 66527500509225) (lf 945866981079924810) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391789) (lf 9002920917566147346454) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074117765) (lf 3522881) (lf 7453367401470543560740) (lf 11074117765)) (node (lf 1425580) (lf 5756068777307456864272) (lf 1425580) (lf 1425580)) (node (lf 14631420107) (lf 9371864822732938641460) (lf 14631420107) (lf 14631420107)) (node (lf 16175112365) (lf 1157562559563251828) (lf 16175112365) (lf 16175112365))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 133053390684306) (lf 7896107267041817853976) (lf 133053390684306) (lf 133053390684306)) (node (lf 133605361377491) (lf 9372026969911710318676) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511255) (lf 9076437672385918910476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31337759285257) (lf 756688304778575896) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 9150485866255372320796) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 1157560353560641548) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619420) (lf 1098956382188765198) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 319523) (lf 1144006672785104936) (lf 319523) (lf 319523)) (node (lf 2105505) (lf 9297942731852075089960) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1157516374705487908) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 1044926379994693652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111941) (lf 3293515) (lf 9224480012531250675748) (lf 110512261111941)) (node (lf 11879686309) (lf 6862900443329807499280) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 9150666024534118629430) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751471) (lf 8559928836122088685576) (lf 8523751471) (lf 8523751471))) (node (node (lf 44533509398537) (lf 3277175) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 6862900449926877265948) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 88519813898248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822294) (lf 7748308127873434304524) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 6107160605) (lf 711654505380560924) (lf 6107160605) (lf 6107160605)) (node (lf 12685058205) (lf 6715371534432717832222) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 909815644944941070) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 9076536752677232869390) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1026915284316102788) (lf 954862082686738484) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840311429) (lf 9297996775047603634216) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810641) (lf 1157532867514368038) (lf 1810641) (lf 1810641)) (node (lf 3195163) (lf 1108000964973576212) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155085) (lf 3342675) (lf 9003056034351061729318) (lf 1155085)) (node (lf 3288719401) (lf 7896107262643771342864) (lf 3288719401) (lf 3288719401)) (node (lf 14027448463) (lf 9298140900131284402234) (lf 14027448463) (lf 14027448463)) (node (lf 2007283) (lf 7453232278088559411208) (lf 2007283) (lf 2007283))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 882794046778015752) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360920) (lf 8560036924712169029644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6241361933) (lf 1144000075715076124) (lf 6241361933) (lf 6241361933)) (node (lf 12819325103) (lf 7379535385880762466334) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 91270269943828) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 8560199055398266290190) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 981896874993221667) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098593321028) (lf 8043618180232095678508) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638241477) (lf 945863679390810145) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7748380190965030502422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 918820095555379332) (lf 3539297) (lf 9224471022924181962820) (lf 918820095555379332)) (node (lf 11879653521) (lf 6862945483724127797272) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9298276015816687157320) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 9224317867551502254088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615582834835) (lf 783705504496336912) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 7379517370382741323804) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 738678858970333196) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445885018) (lf 9002956940865608237068) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 86441664369572614550765582) (lf 981871586225446942) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 9150566932148176764958) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 738672810918182934) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 882787994900283412) (lf 3326217) (lf 3326217))) (node (node (lf 128104447402121) (lf 981902372551442499) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 9150512897748741242926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 1098989370558283850) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440943) (lf 9002956946363166375958) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1122313) (lf 3227973) (lf 9076680879959936892964) (lf 1122313)) (node (lf 11068316686594672459788) (lf 7822104113566684741648) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 42336231399437) (lf 9298113875234985246772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980418765) (lf 5534653800828964536328) (lf 16980418765) (lf 16980418765))) (node (node (lf 113811198828687) (lf 3441009) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 8043735262827291246616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 9371927891819419615318) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684415537923154006) (lf 747674506507747340) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107210760) (lf 918817891968114712) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 8043735265026314502172) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 141296773791758) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 6124994650483552600078) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1315075283132653602) (lf 900815587818102830) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 680003) (lf 8043591156435308150824) (lf 680003) (lf 680003)) (node (lf 778329) (lf 1157536165915082788) (lf 778329) (lf 778329)) (node (lf 3211543) (lf 909834881834975252) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261243017) (lf 3440973) (lf 9002893904764476096550) (lf 110512261243017)) (node (lf 3288719399) (lf 8043537100045640073232) (lf 3288719399) (lf 3288719399)) (node (lf 14832738501) (lf 8043681238323460374586) (lf 14832738501) (lf 14832738501)) (node (lf 8523472943) (lf 909801896485748744) (lf 8523472943) (lf 8523472943))) (node (node (lf 82209907429036952849055752) (lf 3408249) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 7822131141761518780444) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 137449759055994) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050111280234678) (lf 9224047653772882788364) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 6107160587) (lf 810733699330375708) (lf 6107160587) (lf 6107160587)) (node (lf 16980091037) (lf 7895963155152276619294) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 1044923633766301710) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 7748380186566983991310) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 1144013269854748707) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649892996) (lf 8855392010868080934952) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2105561) (lf 1157540564095877158) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 1126027458379579412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3424599) (lf 7748542345840383574084) (lf 42334217707533)) (node (lf 3288702993) (lf 5829873772398985314328) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728590) (lf 9372026955618059157562) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315731) (lf 9224119709167897591816) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521868309) (lf 3506557) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 1044923633363648520) (lf 16577667287) (lf 16577667287)) (node (lf 9445854496202495295672) (lf 7453367388276404027404) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120958896832669) (lf 783713199668355102) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819292319) (lf 7896044219945569435678) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 111061479538708) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 8560235084195285319694) (lf 3326211) (lf 3326211))) (node (node (lf 57727112224777) (lf 963883575726948419) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399365) (lf 9298239971626505338924) (lf 14027399365) (lf 14027399365)) (node (lf 1876133) (lf 1157552660737228868) (lf 1876133) (lf 1876133)) (node (lf 3260711) (lf 7453367393773962166294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7527046286980976582788) (lf 3260771) (lf 9076743951245441122378) (lf 7527046286980976582788)) (node (lf 12282405011) (lf 8043537104443686584344) (lf 12282405011) (lf 12282405011)) (node (lf 14027432081) (lf 9371900864724097204300) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 9076897037348888281096) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118208171532435) (lf 918813493921603600) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622809) (lf 7527109337371195686940) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 747674512614801420) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140467) (lf 9076842996352382992396) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 999903581619609742) (lf 1116979577060089886) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 9372026940224896368670) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 882794047717539862) (lf 6376087583) (lf 6376087583)) (node (lf 3162383) (lf 1098960780235292692) (lf 3162383) (lf 3162383))) (node (node (lf 128105521160357) (lf 1144031961552699459) (lf 128105521160357) (lf 128105521160357)) (node (lf 50032947060747) (lf 9298113871936450363438) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803241) (lf 1157562556744679498) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 9076843001849941131286) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548875) (lf 3391803) (lf 7231871364596804927524) (lf 548875)) (node (lf 8560081976655523119240) (lf 1144034160575987747) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291179273090748661770) (lf 9372026949020989390894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992018976014504) (lf 1126015366369067090) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43432789811215) (lf 3260777) (lf 9076897073632771997770) (lf 43432789811215)) (node (lf 12550856851) (lf 9150395792063801491480) (lf 12550856851) (lf 12550856851)) (node (lf 12470404365078758056002) (lf 9298239990318203011150) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298276040563618513108) (lf 6051171644292049518604) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 963870386017198226) (lf 1134986279256612880) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548475) (lf 9150422815860589019164) (lf 1548475) (lf 1548475)) (node (lf 103972048106303450790821912) (lf 945844441829752844) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204578660539) (lf 675618010907705358) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270361) (lf 783718698635870248) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 9297933724652820332584) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 1098966829831716886) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 909817289648668692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188972293469110281) (lf 3424585) (lf 9076707901557701165092) (lf 1188972293469110281)) (node (lf 1450157) (lf 6862891436130552741904) (lf 1450157) (lf 1450157)) (node (lf 114912724082885) (lf 9372026952319524274228) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554573095084) (lf 9002641686692668473352) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 113261375897743) (lf 3178869) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685058213) (lf 9298239960631389061144) (lf 12685058213) (lf 12685058213)) (node (lf 46734814781461) (lf 9298276025712291807322) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538391) (lf 1098955282677137420) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 828750302635278472) (lf 981868287690825752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107757) (lf 9150566931048665137180) (lf 8389107757) (lf 8389107757)) (node (lf 8255168603) (lf 738668412871671822) (lf 8255168603) (lf 8255168603)) (node (lf 2089087) (lf 9224047654872394416142) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 981880382318731310) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463588810818) (lf 8855256902879259574312) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 106390194915959185433296928) (lf 1098968479837356068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375385) (lf 945866977925742612) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652559497) (lf 3457359) (lf 9002920926362240368678) (lf 900812294652559497)) (node (lf 11879702671) (lf 7379508356586416799760) (lf 11879702671) (lf 11879702671)) (node (lf 5436465227) (lf 8043699252721969889338) (lf 5436465227) (lf 5436465227)) (node (lf 7584161841) (lf 9224047651573859532808) (lf 7584161841) (lf 7584161841))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292311) (lf 9297870667660967264284) (lf 12819292311) (lf 12819292311)) (node (lf 9003002018649834406084) (lf 141296371138568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440295513) (lf 8560027917512914272268) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1270064576834273290) (lf 963856087936163868) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 4228309039) (lf 8043564129339985739806) (lf 4228309039) (lf 4228309039)) (node (lf 1126020867820241098) (lf 1157560353694859278) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105593) (lf 7453367389375915655182) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 1144014369366499382) (lf 100617059377319) (lf 100617059377319)) (node (lf 14362984648) (lf 9150666016837537234984) (lf 14362984648) (lf 14362984648)) (node (lf 876611) (lf 1157560355305472038) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 7453223278585886048278) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95117487743109) (lf 3318163) (lf 8560235113882099269700) (lf 95117487743109)) (node (lf 11879702701) (lf 6198817661073102192664) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9150539933640156676168) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 7748542312855034740744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 6862999529118679597084) (lf 8120639529) (lf 8120639529)) (node (lf 14430134423) (lf 1125988426656464904) (lf 14430134423) (lf 14430134423)) (node (lf 68727732002907) (lf 9224254819355742208012) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 4228112407) (lf 837756396002107422) (lf 4228112407) (lf 4228112407)) (node (lf 516157) (lf 9371783745845017919518) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 141302814277652) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 9076842997451894620174) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 981901273039798307) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 9371756733043346669614) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642313) (lf 1157562556342026308) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 9224254824853300346902) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9463472261) (lf 3440961) (lf 9002758795676143108132) (lf 9463472261)) (node (lf 12550791341) (lf 1144050653250650147) (lf 12550791341) (lf 12550791341)) (node (lf 119860593524939) (lf 8043618184630142189620) (lf 119860593524939) (lf 119860593524939)) (node (lf 876619) (lf 1157562558757945448) (lf 876619) (lf 876619))) (node (node (lf 9961448981879765196810) (lf 3211631) (lf 9076843034835289964626) (lf 9961448981879765196810)) (node (lf 102266796671122) (lf 7379535382582227583000) (lf 102266796671122) (lf 102266796671122)) (node (lf 120410953392339) (lf 9150566961834990714964) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298262528114529304756) (lf 7748272099076415275020) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13745439023113) (lf 702645109250031640) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 7822320292945868685340) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1098966829160628236) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048782010) (lf 909805195020632078) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319065) (lf 1080956277062393896) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 8043564134837543878696) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 747687700647411745) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 882796790993436692) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499205) (lf 3195211) (lf 9003056033251550101540) (lf 110510650499205)) (node (lf 12684992653) (lf 8043483056850111528976) (lf 12684992653) (lf 12684992653)) (node (lf 13758980293) (lf 9150485880549023481910) (lf 13758980293) (lf 13758980293)) (node (lf 8523751531) (lf 6124958618387998687240) (lf 8523751531) (lf 8523751531))) (node (node (lf 26939175854089) (lf 3162487) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 6346391615862070296604) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 9372063014101892137072) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 6124994649384040972300) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454280) (lf 1134990677303123992) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 9372026939125384740892) (lf 12685107357) (lf 12685107357)) (node (lf 8255135819) (lf 1157516373229092878) (lf 8255135819) (lf 8255135819)) (node (lf 1153061709118619870) (lf 7748371179367729233934) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 125906229502117) (lf 1144009971319816227) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 8043618178033072422952) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 1125990077601628196) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 1126010965704917012) (lf 3490073) (lf 3490073)))) (node (node (node (lf 122891) (lf 3227987) (lf 9002956955159259398182) (lf 122891)) (node (lf 855780697969049742) (lf 8043618164838932889616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720623630) (lf 9298113878533520130106) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16577896691) (lf 7748371176069194350600) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3277179) (lf 14161207443) (lf 14161207443)) (node (lf 16577388695) (lf 7379454319987958022172) (lf 16577388695) (lf 16577388695)) (node (lf 1098999269653364932) (lf 1157515273314795528) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955257345633878072) (lf 7231871351402665394188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 4093878293) (lf 1116978477548199964) (lf 4093878293) (lf 4093878293)) (node (lf 8523341871) (lf 8043591150937750011934) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 141297310679060) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 9076680867865308987406) (lf 3195139) (lf 3195139))) (node (node (lf 12215189671) (lf 981894675969933347) (lf 12215189671) (lf 12215189671)) (node (lf 1646665) (lf 9372062974519473537064) (lf 1646665) (lf 1646665)) (node (lf 1982692) (lf 909834887673495620) (lf 1982692) (lf 1982692)) (node (lf 3195173) (lf 9224110709665224228886) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112711552835717) (lf 3473761) (lf 9003056050843736145988) (lf 112711552835717)) (node (lf 11879686313) (lf 8043492068447412797464) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9371927884122838220872) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 9224281838754483224584) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033067543) (lf 711647908310794256) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639129) (lf 9150395794262824747036) (lf 12416639129) (lf 12416639129)) (node (lf 16577650839) (lf 141296639574028) (lf 16577650839) (lf 16577650839)) (node (lf 69827243630651) (lf 9076707888363561631756) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 6375858207) (lf 927828389891694622) (lf 6375858207) (lf 6375858207)) (node (lf 499761) (lf 8043735266125826129950) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 137449758998548) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 9224480000436622770190) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824393) (lf 1144030862041055267) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 9150485876150976970798) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 1157540566511796298) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457325) (lf 9076707893861119770646) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221601413) (lf 3547567) (lf 7748515306650433257508) (lf 13221601413)) (node (lf 1523884) (lf 5829855753602429288464) (lf 1523884) (lf 1523884)) (node (lf 1679437) (lf 7822347327737772490804) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 1126035157578367094) (lf 16980517069) (lf 16980517069))) (node (node (lf 96217938927759) (lf 3309935) (lf 96217938927759) (lf 96217938927759)) (node (lf 133053390700690) (lf 8043681219631762702360) (lf 133053390700690) (lf 133053390700690)) (node (lf 120410953375891) (lf 9298276022413756923988) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511223) (lf 9224011624975863758860) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 48929945329673) (lf 783709902542848024) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124085) (lf 7822338307344378200092) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1125988426924900364) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619388) (lf 1107963581577723918) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1351717) (lf 963864884029186092) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9371729708147047514152) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 882795697723179044) (lf 14966972575) (lf 14966972575)) (node (lf 3293461) (lf 1098969576328445972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001391241) (lf 3342667) (lf 7453367402570055188518) (lf 92919001391241)) (node (lf 12684992677) (lf 7379409277394614468624) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 9372026953419035902006) (lf 13758980237) (lf 13758980237)) (node (lf 7583948847) (lf 9002650693891923230728) (lf 7583948847) (lf 7583948847))) (node (node (lf 82208726765350394861289480) (lf 3309943) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11437260579666835849238) (lf 7379409283991684235292) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 102762974726248130400518164) (lf 88520082333708) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371822262) (lf 8559964867118130970636) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6107144203) (lf 711654507528044572) (lf 6107144203) (lf 6107144203)) (node (lf 16980091061) (lf 6862945487022662680606) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 1157536164438687758) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061708849987774) (lf 9224110705267177717774) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1026919682362613892) (lf 981883680853491747) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377182341) (lf 9371783751342576058408) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105565) (lf 909818394999078950) (lf 2105565) (lf 2105565)) (node (lf 3244315) (lf 1126015363751493652) (lf 3244315) (lf 3244315)))) (node (node (node (lf 24740152582155) (lf 3391829) (lf 9076843010646034153510) (lf 24740152582155)) (node (lf 3288719377) (lf 8043681215233716191248) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 9371927876426256826426) (lf 14966972619) (lf 14966972619)) (node (lf 16846348531) (lf 7748380183268449107976) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 6862963500321660567580) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1157532865501102088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 9002758782482003574796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 1144000075715338268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 7527109338470707314718) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 141298384551956) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 9002920913168100835342) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241189) (lf 1117004865827602499) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101460473106039078920) (lf 7527172396562072010796) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638241445) (lf 945863684692525124) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 9002758787979561713686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 918828891648401540) (lf 3162467) (lf 9224480030123436720196) (lf 918828891648401540)) (node (lf 16174686377) (lf 7379454317788934766616) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9372062992111659581512) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 9003056017858387312648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879251) (lf 819734301515366416) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 8043600157037493141532) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1157515273583230988) (lf 8120901719) (lf 8120901719)) (node (lf 13946306041455445884986) (lf 9076743917160580661260) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 855771900802154638) (lf 981871586225709086) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1157515274254319638) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 909809593067159572) (lf 3178765) (lf 3178765))) (node (node (lf 97318121808009) (lf 1117010363385823299) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1157559258209747018) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 9076743922658138800150) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 22541666230281) (lf 3260741) (lf 9224254832549881741348) (lf 22541666230281)) (node (lf 1351112876781576204) (lf 8043465042451602014224) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 12249052440094493458500) (lf 9371900851529957670964) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980418733) (lf 6051162634893771505672) (lf 16980418733) (lf 16980418733))) (node (node (lf 95668115996815) (lf 3457393) (lf 95668115996815) (lf 95668115996815)) (node (lf 11363464596172608667668) (lf 9150539907251877609496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1089990970819895442) (lf 9372026971011221946454) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1684415537923153974) (lf 882782497342128140) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107194376) (lf 927825091357073432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 9150539909450900865052) (lf 4094074925) (lf 4094074925)) (node (lf 6241869907) (lf 725162012908371982) (lf 6241869907) (lf 6241869907)) (node (lf 16980599029) (lf 7453160223793056235534) (lf 16980599029) (lf 16980599029))) (node (node (lf 1315079681179164706) (lf 918829986596020270) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1613893) (lf 9297969753449839362088) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 945846092506480676) (lf 761945) (lf 761945)) (node (lf 3227927) (lf 945863679390810132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 756688309946753156) (lf 3457357) (lf 9076680881059448520742) (lf 756688309946753156)) (node (lf 4228243495) (lf 9371702673355143708688) (lf 4228243495) (lf 4228243495)) (node (lf 13758931085) (lf 8855337977568157040698) (lf 13758931085) (lf 13758931085)) (node (lf 1648386740367212590) (lf 945830694041583624) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639127) (lf 7895918118056491204636) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206611) (lf 725156514947497992) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 6125057699778824273932) (lf 2039929) (lf 2039929))) (node (node (lf 6107389983) (lf 837755297094647836) (lf 6107389983) (lf 6107389983)) (node (lf 4228341815) (lf 8043537107742221467678) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 1157552657113350158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 8560036925811680657422) (lf 1056889) (lf 1056889))) (node (node (lf 10846928735012546469922) (lf 1144013269854871604) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1026937276696404100) (lf 8855419032465845207080) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1777825) (lf 1044926383820439590) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 1108019656671526932) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217805837) (lf 3293529) (lf 8560199085085080240196) (lf 42334217805837)) (node (lf 7583703085) (lf 6198808653873847435288) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 9298276008120105762874) (lf 1712209) (lf 1712209)) (node (lf 2056435) (lf 7453367386077380771848) (lf 2056435) (lf 2056435))) (node (node (lf 1243039680132481045) (lf 3539325) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639465) (lf 9297933718055750565916) (lf 3825639465) (lf 3825639465)) (node (lf 14564384919) (lf 1157552656710696968) (lf 14564384919) (lf 14564384919)) (node (lf 2056315) (lf 7748515293456293724172) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224588) (lf 783713201077731358) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 8043618172535514284062) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 141300800765972) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 9002956941965119864846) (lf 3350935) (lf 3350935))) (node (node (lf 89462576903014139050622984) (lf 981897974504865827) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564270277) (lf 9372026947921477763116) (lf 14564270277) (lf 14564270277)) (node (lf 16443547845) (lf 1157559257807093828) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 7748515298953851863062) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171471) (lf 3309923) (lf 9224317903835385970762) (lf 1171471)) (node (lf 16308953269) (lf 9297915701458217795608) (lf 16308953269) (lf 16308953269)) (node (lf 16174948553) (lf 9372026965513663807564) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 9224470989938833129480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782145171) (lf 981863889644052496) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 7600896313666168111132) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1157516373094875148) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 9224416948942327840780) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8191210140627843072142) (lf 1134993975837745182) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 9298275992726942973982) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 909815645481811990) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1107967979624251412) (lf 3211535) (lf 3211535))) (node (node (lf 128104447385737) (lf 1080983764853276707) (lf 128104447385737) (lf 128104447385737)) (node (lf 58829040082955) (lf 9371900848231422787630) (lf 58829040082955) (lf 58829040082955)) (node (lf 132506789159081) (lf 1157552661676752978) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408183) (lf 9224416954439885979670) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 141841429446666) (lf 3350935) (lf 7453232293481722200100) (lf 141841429446666)) (node (lf 8560118005452542083208) (lf 1144034160575987779) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99740291233316286277107722) (lf 9372062977818008420398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020815994978472) (lf 1157562557281550418) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 43433863553039) (lf 3309929) (lf 9224471026222716846154) (lf 43433863553039)) (node (lf 16308986039) (lf 9297969744653746339864) (lf 16308986039) (lf 16308986039)) (node (lf 1522263958689046594) (lf 9372062995410194464846) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298276040563618513076) (lf 6124958620587021942796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 963870386419859607) (lf 1143993478645309456) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16845873339) (lf 9297996768450533867548) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 1157540562351046668) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 738668406630416398) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 270353) (lf 900812289283219496) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 7379481348182792060968) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1157560354231730198) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 945846087204503572) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989886728896521) (lf 3490121) (lf 9224281854147646013476) (lf 1188989886728896521)) (node (lf 12684992677) (lf 7379400270195359711248) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 9372080995515052818484) (lf 14027432139) (lf 14027432139)) (node (lf 131956697825452) (lf 9076428662987640897544) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 16443220149) (lf 9372026936926361485336) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158293) (lf 9372063002007264231514) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538359) (lf 1107962482066096140) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 972865490711134344) (lf 1080947480969371672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107741) (lf 9298140883638609985564) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 1157515273717448718) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523833463) (lf 6125057700878335901710) (lf 8523833463) (lf 8523833463))) (node (node (lf 99517145063557) (lf 1080959575597105187) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857246274) (lf 9150404808059149271080) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827037) (lf 1157559255659610148) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 1044946171204288532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 9076707902657212792870) (lf 1006739467)) (node (lf 12819226791) (lf 7822230214356251344912) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8043708259921224646714) (lf 6375989323) (lf 6375989323)) (node (lf 13577380161131920359472) (lf 6125057697579801018376) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252850312) (lf 3195259) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577454263) (lf 9371657643955939688476) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573217476) (lf 725162012505718792) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528306077785) (lf 9002749775282748817420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1270064576834289674) (lf 981870486713819164) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 4228309023) (lf 6862999530218191224862) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 1125988427059118094) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105585) (lf 7748515294555805351950) (lf 2105585) (lf 2105585))) (node (node (lf 100067236446375) (lf 954865381221548067) (lf 100067236446375) (lf 100067236446375)) (node (lf 1687752) (lf 9298239969427482083368) (lf 1687752) (lf 1687752)) (node (lf 876579) (lf 1125991177113255974) (lf 876579) (lf 876579)) (node (lf 3440927) (lf 7748371183765775745046) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 9002956971651933814852) (lf 95118293082253)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 8855419050058031251528) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 8560199052099731406856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447000599) (lf 684626312694005776) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 7379508363183486566428) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 725157614727577612) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732002875) (lf 7748542315054057996300) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 6375596055) (lf 837756396606275614) (lf 6375596055) (lf 6375596055)) (node (lf 516153) (lf 8043681222930297585694) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 134151224066068) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 9224416950041839468558) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 1117009263874179107) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143177) (lf 8043618181331607306286) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 945866977925742625) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 7748542320551616135190) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074084997) (lf 3473729) (lf 9076545771971115532324) (lf 11074084997)) (node (lf 12483674284) (lf 1144050653250650179) (lf 12483674284) (lf 12483674284)) (node (lf 13826097355) (lf 7822320306140008218676) (lf 13826097355) (lf 13826097355)) (node (lf 8255266891) (lf 1157560360539963508) (lf 8255266891) (lf 8255266891))) (node (node (lf 9961593097067841052682) (lf 3244399) (lf 9224416987425234813010) (lf 9961593097067841052682)) (node (lf 133053390700724) (lf 8043618169236979400728) (lf 133053390700724) (lf 133053390700724)) (node (lf 133605092925651) (lf 9150666041026793046100) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040562678857908) (lf 8559928838321111941132) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 48929945346069) (lf 711652306357305368) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845889723) (lf 7896107269240841109532) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 1157559254048997388) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303523002) (lf 945833992576466958) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1319057) (lf 1116985074618007587) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 8855220874082240544808) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 747687708901818404) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 909818389160312852) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 9224416962136467374116) (lf 92919001325701)) (node (lf 1548461) (lf 9371648630159615164432) (lf 1548461) (lf 1548461)) (node (lf 112713566560397) (lf 9371846809433940754486) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584178223) (lf 7231763262812585050120) (lf 7584178223) (lf 7584178223))) (node (node (lf 26939175837705) (lf 3211639) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9372081028500401651824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310421719) (lf 7231799293808627335180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080612363) (lf 1143997876691820568) (lf 2080612363) (lf 2080612363)) (node (lf 16980091067) (lf 9298275991627431346204) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 882794047180668942) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118619838) (lf 8560027918612425900046) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 810742502202318980) (lf 1144009971319988270) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111478853765) (lf 8855274917277769089064) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 1157562554194542628) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 1044950569250865172) (lf 3522841) (lf 3522841)))) (node (node (node (lf 5033287691) (lf 3277139) (lf 9076743931454231822374) (lf 5033287691)) (node (lf 1450033) (lf 7527172381168909221904) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8855419042361449857082) (lf 14027448523) (lf 14027448523)) (node (lf 16846332147) (lf 9224110701968642834440) (lf 16846332147) (lf 16846332147))) (node (node (lf 1728659) (lf 3309947) (lf 1728659) (lf 1728659)) (node (lf 105015642742935) (lf 7600815248872875294748) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716100) (lf 747686057956655112) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554793) (lf 7453232280287582666764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6241361941) (lf 1116978477548462108) (lf 6241361941) (lf 6241361941)) (node (lf 8523341855) (lf 6863008537417445982238) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 90170758299668) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 9224254820455253835790) (lf 3219847) (lf 3219847))) (node (node (lf 12215238823) (lf 1117002666804314147) (lf 12215238823) (lf 12215238823)) (node (lf 57730333745221) (lf 9372080988917983051816) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908965) (lf 909834885526011972) (lf 1908965) (lf 1908965)) (node (lf 3260709) (lf 7231871356900223533078) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112711552966797) (lf 3490145) (lf 9076843027138708570180) (lf 112711552966797)) (node (lf 11879686289) (lf 6641584554839210524696) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 9298239987019668127816) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 8560235080896750436360) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047979033116695) (lf 711647910458277904) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622839) (lf 9297969746852769595420) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 725162012774154252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243499579) (lf 9224281840953506480140) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696838159) (lf 954849988058570782) (lf 34636696838159) (lf 34636696838159)) (node (lf 466993) (lf 8043744273325080887326) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 141304022384660) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 738672804676943892) (lf 3227913) (lf 3227913))) (node (node (lf 101716168335497) (lf 1144030862041055299) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 9371846805035894243374) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 1044946175029739594) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506477) (lf 9224281846451064619030) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221798021) (lf 3178821) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 1523886) (lf 6862873421732043227152) (lf 1523886) (lf 1523886)) (node (lf 44535388921925) (lf 8855392017465150701620) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517037) (lf 1157562559697469558) (lf 16980517037) (lf 16980517037))) (node (node (lf 113810124972175) (lf 3375473) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 7822338305145354944536) (lf 1482805) (lf 1482805)) (node (lf 1089990970954121427) (lf 9372062998708729348180) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440148023) (lf 675616911396077580) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84626873552489231146975240) (lf 810731500307120152) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124077) (lf 8043699236229295472668) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1157562552583929868) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 1125977980355641358) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29140078370853) (lf 981879282806915107) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7379508369780556333096) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1157532867380150308) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 1107976775717404692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187435657) (lf 3375437) (lf 7748515307749944885286) (lf 110511187435657)) (node (lf 11611185293) (lf 8043492064049366286352) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 9372062982216054931510) (lf 14027432133) (lf 14027432133)) (node (lf 8523702351) (lf 9224011622776840503304) (lf 8523702351) (lf 8523702351))) (node (node (lf 82209907429036952849072140) (lf 3342711) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437512784544570728486) (lf 7526983236581629083676) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311307530437) (lf 10805583892) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028513516011702) (lf 9002686724887965515788) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 6107389981) (lf 783712100156727324) (lf 6107389981) (lf 6107389981)) (node (lf 12684992669) (lf 7379454321087469649950) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 945844441963970574) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 7231871352502177021966) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631049348) (lf 1116991671687872547) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276964864197) (lf 7822320299542938452008) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 1157536166049300518) (lf 1810593) (lf 1810593)) (node (lf 3277083) (lf 1099005860212703252) (lf 3277083) (lf 3277083)))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 9076897053841562697766) (lf 24740957921293)) (node (lf 7583703087) (lf 9372026932528314974224) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 9150666026733141884986) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 9002758780282980319240) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 7379472334386467536924) (lf 3825655849) (lf 3825655849)) (node (lf 14564384979) (lf 909815644542287880) (lf 14564384979) (lf 14564384979)) (node (lf 9445854497302812229816) (lf 9076545758776975998988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103364831715468) (lf 756691601501478942) (lf 103364831715468) (lf 103364831715468)) (node (lf 17114325179) (lf 7600896314765679738910) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 107762944606228) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 9076707889463073259534) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 1144026463994478627) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 8855419034664868462636) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2007269) (lf 945863682545041476) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 9076545764274534137878) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828892453732493) (lf 3195235) (lf 8560235117180634153034) (lf 918828892453732493)) (node (lf 16174686353) (lf 7822176175558769311768) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 9372081006510169096264) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 9076842994153359736840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 837748700024881168) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 747674506507853836) (lf 5973401625) (lf 5973401625)) (node (lf 13946297033705294348346) (lf 9224317869750525509644) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 999887088878010510) (lf 1080950779503992862) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 747686058896179222) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 945838390622994452) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289445) (lf 1135024762163740739) (lf 128104984289445) (lf 128104984289445)) (node (lf 50033081294923) (lf 9371873826633658515502) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108474212521) (lf 1157560357721391178) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506479) (lf 9224317875248083648534) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 40133852274697) (lf 3293509) (lf 7748542328248197529636) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 5829873768000938803216) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100344237589254090412032012) (lf 8855419039062914973748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369609389) (lf 6124949611188743929864) (lf 15369609389) (lf 15369609389))) (node (node (lf 113260302041231) (lf 3482023) (lf 113260302041231) (lf 113260302041231)) (node (lf 11363716799950966136868) (lf 9298113859841822457880) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954113170) (lf 9150666044325327929434) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1684412239320891446) (lf 909804095509004300) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 101715094462601) (lf 954846689523687448) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 8255152219) (lf 1157507577135939598) (lf 8255152219) (lf 8255152219)) (node (lf 16980599005) (lf 7748308128972945932302) (lf 16980599005) (lf 16980599005))) (node (node (lf 1315079681447600162) (lf 927837185984978990) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 46734412161093) (lf 7379517376979811090472) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 1157540563961659428) (lf 761937) (lf 761937)) (node (lf 3277079) (lf 1044942872669356052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 900803498022609028) (lf 3490125) (lf 9224254833649393369126) (lf 900803498022609028)) (node (lf 3154436111) (lf 7379472327789397770256) (lf 3154436111) (lf 3154436111)) (node (lf 14832738445) (lf 9150485882748046737466) (lf 14832738445) (lf 14832738445)) (node (lf 1648379043382935598) (lf 1044909887320129544) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577405111) (lf 8043492070646436053020) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319301) (lf 1157502079175065608) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 7231862344203410636812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389963) (lf 900805692213190684) (lf 6107389963) (lf 6107389963)) (node (lf 4228341807) (lf 6862963501421172195358) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867210) (lf 1098966829294845966) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056881) (lf 9002758783581515202574) (lf 1056881) (lf 1056881))) (node (node (lf 1324083581899038754) (lf 981884780365135907) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1026937276964839556) (lf 9150566937645734903848) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2105553) (lf 1157552658723962918) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 1126034055449444372) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9887652997286160605194) (lf 3473755) (lf 9002920942854914785348) (lf 9887652997286160605194)) (node (lf 3288670225) (lf 6862891440528599253016) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 9372062984415078187066) (lf 5436465229) (lf 5436465229)) (node (lf 1990867) (lf 7748515291257270468616) (lf 1990867) (lf 1990867))) (node (node (lf 1243039680132513813) (lf 3359103) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825639449) (lf 6862972507520915324956) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 1098966828892192776) (lf 14967038163) (lf 14967038163)) (node (lf 69827377979499) (lf 8560172032700990390284) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 990895282853224588) (lf 810734798842003486) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 8855274911780210950174) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 115459526115348) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 9076743918260092289038) (lf 3416479) (lf 3416479))) (node (node (lf 89464347826477860678582308) (lf 1117005965339246659) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012101) (lf 9372080991117006307372) (lf 15638012101) (lf 15638012101)) (node (lf 16443547813) (lf 1107993271278157892) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 8560172038198548529174) (lf 3326247) (lf 3326247)))) (node (node (node (lf 17043571204107) (lf 3342691) (lf 9003056054142271029322) (lf 17043571204107)) (node (lf 12550840467) (lf 7379481339386699038744) (lf 12550840467) (lf 12550840467)) (node (lf 14027399313) (lf 9372062994310682837068) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 9224479997138087886856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782210711) (lf 981863889644314640) (lf 118209782210711) (lf 118209782210711)) (node (lf 8254890043) (lf 7822257242551085383708) (lf 8254890043) (lf 8254890043)) (node (lf 8120901705) (lf 882794047046451212) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229403) (lf 9076897039547911536652) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1318945) (lf 1134993975838007326) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 9372062969021915398174) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 945844442500841494) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 1125982378402168852) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160329) (lf 1117012562409111587) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829979639883) (lf 8855419035764380090414) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835670185) (lf 1098993768604794962) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424567) (lf 9076897045045469675542) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1204357) (lf 3375425) (lf 7748380198661611896868) (lf 1204357)) (node (lf 8560118009301034123400) (lf 1117024657037197379) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99740291233317385788735498) (lf 9371765743541136310324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621220008) (lf 1157559260223012968) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 25840603750411) (lf 3342697) (lf 9224480033421971603530) (lf 25840603750411)) (node (lf 16308953235) (lf 7379517368183718068248) (lf 16308953235) (lf 16308953235)) (node (lf 1522266157712302146) (lf 9372081009808703979598) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9298276040563618382004) (lf 7231763265011608305676) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 963870386419851410) (lf 1143993478645571600) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16845873339) (lf 9371783744745506291740) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1044923633632083980) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 747675606019375118) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1319071) (lf 927833887450095656) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 7600842277067709333544) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 1125988427595989014) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 1098968476816801812) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728962057) (lf 3539273) (lf 9002956954059747770404) (lf 1188989886728962057)) (node (lf 11611185293) (lf 7600761199080276983824) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 8043618185729653817398) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554572898476) (lf 639585915219591176) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154597) (lf 9372080980121890029592) (lf 16443154597) (lf 16443154597)) (node (lf 48933972254741) (lf 9372081016405773746266) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672215) (lf 1125976880844013580) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454294) (lf 1116976278525206552) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 9371927859933582409756) (lf 12685107381) (lf 12685107381)) (node (lf 6107586635) (lf 747686058359308302) (lf 6107586635) (lf 6107586635)) (node (lf 8523800671) (lf 7231862345302922264590) (lf 8523800671) (lf 8523800671))) (node (node (lf 125906229469349) (lf 1116988373153112110) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 9371765736944066543656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1107975679092113444) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 1098989367538040852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 106507) (lf 3162451) (lf 9224281855247157641254) (lf 106507)) (node (lf 11745419407) (lf 7379517363785671557136) (lf 11745419407) (lf 11745419407)) (node (lf 5302214671) (lf 8043735281518988918842) (lf 5302214671) (lf 5302214671)) (node (lf 16175145169) (lf 7231862342004387381256) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282290327) (lf 6641584557038233780252) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269854716114) (lf 1157507576733286408) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950812216) (lf 9076536751577721241612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 981870486714081308) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 7379508364282998194206) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1157562552718147598) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 8560172033800502018062) (lf 3162371) (lf 3162371))) (node (node (lf 100067236446375) (lf 981886979388424227) (lf 100067236446375) (lf 100067236446375)) (node (lf 1753288) (lf 9372026945722454507560) (lf 1753288) (lf 1753288)) (node (lf 194620672196642) (lf 1157562554328760358) (lf 194620672196642) (lf 194620672196642)) (node (lf 3490079) (lf 9002749780780306956310) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3408225) (lf 9076743947946906239044) (lf 112711552868493)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 9150566955237920948296) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 9002920909869565952008) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 702640709056036880) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 7822230220953321111580) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 1157503178955145228) (lf 16577716439) (lf 16577716439)) (node (lf 68727731871803) (lf 8560199054298754662412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 4228112399) (lf 900806791724818462) (lf 4228112399) (lf 4228112399)) (node (lf 516145) (lf 8043699237328807100446) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 141303619682324) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 9076897040647423164430) (lf 3383707) (lf 3383707))) (node (node (lf 92919941079177) (lf 1117009263874179139) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 9371783754641110941742) (lf 14564270217) (lf 14564270217)) (node (lf 62129453998121) (lf 945866983227408458) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 8560199059796312801302) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221568645) (lf 3506497) (lf 9224119724561060380708) (lf 13221568645)) (node (lf 12483674284) (lf 1144052852273938467) (lf 12483674284) (lf 12483674284)) (node (lf 14631403723) (lf 7822338320538517733428) (lf 14631403723) (lf 14631403723)) (node (lf 16980517093) (lf 1126034058066739316) (lf 16980517093) (lf 16980517093))) (node (node (lf 9961593105863934074890) (lf 3260783) (lf 9224471030620763357266) (lf 9961593105863934074890)) (node (lf 133053122248850) (lf 7822320290746845429784) (lf 133053122248850) (lf 133053122248850)) (node (lf 133605361361107) (lf 9298239993616737894484) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 9002650696090946486284) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 711652308504789016) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056379) (lf 8043681221830785957916) (lf 2056379) (lf 2056379)) (node (lf 16711885013) (lf 1107974028415385612) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 1044913185855012878) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1116985074618228776) (lf 303139) (lf 303139)) (node (lf 2105521) (lf 9150368779262130241576) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 747687706754334756) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 945847186716147732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 9224471005331995918372) (lf 110511187370117)) (node (lf 1417357) (lf 6198817656675055681552) (lf 1417357) (lf 1417357)) (node (lf 14832738507) (lf 9371900852629469298742) (lf 14832738507) (lf 14832738507)) (node (lf 8523751503) (lf 7453124191697502322696) (lf 8523751503) (lf 8523751503))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307581975) (lf 6641539521041959993372) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762089264516544363790356) (lf 9372081032898448162936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310192311) (lf 7453160222693544607756) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3959676957) (lf 1143997876692082712) (lf 3959676957) (lf 3959676957)) (node (lf 12685058221) (lf 9372080982320913285148) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 1157532865903755278) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 9002749776382260445198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682631073957) (lf 954862082686615587) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907571875973) (lf 9150422822457658785832) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810649) (lf 882796797234806822) (lf 1810649) (lf 1810649)) (node (lf 3162395) (lf 1098993765584617492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 614411) (lf 3293523) (lf 9224317884044176670758) (lf 614411)) (node (lf 3288719405) (lf 7822320286348798918672) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 9150566947541339553850) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 8043537106642709839900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1157516372826439688) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 7748380185467472363532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093878285) (lf 1134992876326117404) (lf 4093878285) (lf 4093878285)) (node (lf 12819325111) (lf 8043600158137004769310) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 141298250317844) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 7748542316153569624078) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 1144024264971190339) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 7822230229749414133804) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1157536168062566468) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 7453232285785140805654) (lf 3309861) (lf 3309861)))) (node (node (node (lf 774704907479523460) (lf 3514795) (lf 9224416979728653418564) (lf 774704907479523460)) (node (lf 16174686381) (lf 6715371531134182948888) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9372026963314640552008) (lf 14027448521) (lf 14027448521)) (node (lf 1675407238955171892) (lf 9002956938666584981512) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 87421443301523) (lf 756683906732064784) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 6863008536317934354460) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 1157507577001721868) (lf 1777753) (lf 1777753)) (node (lf 67627146502203) (lf 8560235083095773691916) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 52228882882575) (lf 954849988058832926) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 738678859641421846) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 747680004065902612) (lf 3293449) (lf 3293449))) (node (node (lf 128105521160359) (lf 981902372551442467) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 8855364992568851546158) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 1157552661139882058) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359023) (lf 8560235088593331830806) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 882795696314450053) (lf 3195205) (lf 9002893903664964468772) (lf 882795696314450053)) (node (lf 1417261) (lf 7379382255796850196496) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 9150539922645040398388) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174915757) (lf 630578715964833800) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198713999) (lf 3408241) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 8043699234030272217112) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380739747986) (lf 9372081013107238862932) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69826975031351) (lf 738667307118788620) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 900803493190197272) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 8043708243428550230044) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 88520215658510) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 6051207674188580175886) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10773132750418941878306) (lf 1144008871808172067) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 614467) (lf 7822230227550390878248) (lf 614467) (lf 614467)) (node (lf 778333) (lf 909817295487451172) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 1125991174495322132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110512261177481) (lf 3391821) (lf 8560172046994641551398) (lf 110512261177481)) (node (lf 1433647) (lf 7379454313390888255504) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 9372080996614564446262) (lf 14027432077) (lf 14027432077)) (node (lf 8523702319) (lf 675614712372822024) (lf 8523702319) (lf 8523702319))) (node (node (lf 82209907429036952849072136) (lf 3375481) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437512784544503480342) (lf 7600770212876601507868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704738771155) (lf 134151224172660) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 9076473701182937939980) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 3959676939) (lf 783712101566103580) (lf 3959676939) (lf 3959676939)) (node (lf 16980091053) (lf 7822176178857304195102) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 1157540562485264398) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 7453232281387094294542) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 1135006070465789987) (lf 1368103) (lf 1368103)) (node (lf 954875284611965060) (lf 9371846801737359360040) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1777873) (lf 945847192018108454) (lf 1777873) (lf 1777873)) (node (lf 3293467) (lf 1108013059601661972) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42333143965709) (lf 3539285) (lf 9224471006431507546150) (lf 42333143965709)) (node (lf 3288703017) (lf 9372080975723843518480) (lf 3288703017) (lf 3288703017)) (node (lf 14966972559) (lf 9298239979323086733370) (lf 14966972559) (lf 14966972559)) (node (lf 2023667) (lf 9076545756577952743432) (lf 2023667) (lf 2023667))) (node (node (lf 1243022086335823893) (lf 3473789) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 7822194192156302082076) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 945844441561317384) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 9224119711366920847372) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120957017759884) (lf 774706000279396382) (lf 120957017759884) (lf 120957017759884)) (node (lf 12819292335) (lf 7822257243650597011486) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 141300398063636) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9224281842053018107918) (lf 3318163) (lf 3318163))) (node (node (lf 26940786647049) (lf 1144026463994478659) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 9150566939844758159404) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876165) (lf 1157540566109143108) (lf 1876165) (lf 1876165)) (node (lf 3227943) (lf 9224119716864478986262) (lf 3227943) (lf 3227943)))) (node (node (node (lf 918828892453707908) (lf 3228003) (lf 9002956974950468698186) (lf 918828892453707908)) (node (lf 12550856885) (lf 7895963151853741735960) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 8043708269816829296716) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 9224416946743304585224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 900799095143686160) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 747686058225090572) (lf 5973385289) (lf 5973385289)) (node (lf 13946306040904549089338) (lf 9003056020057410568204) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 999903581619609750) (lf 1116979577059827742) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564857) (lf 9298239963929923944478) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 1157516373765963798) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 1044917583901540372) (lf 3293453) (lf 3293453))) (node (node (lf 101716168319113) (lf 1144031961552699427) (lf 101716168319113) (lf 101716168319113)) (node (lf 58829979623499) (lf 9150539919346505515054) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803273) (lf 1126010968322555978) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 9003056025554968707094) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 40134926016521) (lf 3342661) (lf 8560199067492894195748) (lf 40134926016521)) (node (lf 11879686309) (lf 6198808649475800924176) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 9150566944242804670516) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980222125) (lf 7453115184498247565320) (lf 16980222125) (lf 16980222125))) (node (node (lf 113261375783055) (lf 3506545) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416622757) (lf 8855419023669752184856) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 9298239996915272777818) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 945832893064839180) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119307280507017) (lf 954846689523949592) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 8043744272225569259548) (lf 8389107765) (lf 8389107765)) (node (lf 6376087635) (lf 738668406630522894) (lf 6376087635) (lf 6376087635)) (node (lf 16980549853) (lf 8559964868217642598414) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413531813) (lf 963865983540813870) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868503918762827842) (lf 7822239234749645635624) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1056857) (lf 1044925284308811812) (lf 1056857) (lf 1056857)) (node (lf 3293463) (lf 1107993268392067092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 900812294115631236) (lf 3359055) (lf 7748542329347709157414) (lf 900812294115631236)) (node (lf 11142112670088899641358) (lf 8043555114444149587984) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8117504253868195217548) (lf 9298059835337991585850) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386739964330030) (lf 1107960283042840584) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101717107859607) (lf 8855148809891132719132) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 725157614459142152) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393817) (lf 7453223273088327909388) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1270046982769180682) (lf 954848888546943004) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 4228341791) (lf 8043555122140730982430) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 1157559254183215118) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105599) (lf 9076545759876487626766) (lf 2105599) (lf 2105599))) (node (node (lf 1324087979945549858) (lf 1116992771199623222) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14430101705) (lf 9298140890235679752232) (lf 14430101705) (lf 14430101705)) (node (lf 1712289) (lf 1157559255793827878) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 6125057705276382412822) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9887797112474236461066) (lf 3490139) (lf 9076707919149887209540) (lf 9887797112474236461066)) (node (lf 7583703081) (lf 7379400274593406222360) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 9372080998813587701818) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 7379481341585722294300) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 1157559253780561928) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979483) (lf 9002893890470824935436) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1302559) (lf 819741997224189982) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 9150422816960100646942) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 141301337702420) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 9224317870850037137422) (lf 3449251) (lf 3449251))) (node (node (lf 89464347826477860678582280) (lf 1144027563506122787) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13490495625) (lf 7379508373079091216430) (lf 13490495625) (lf 13490495625)) (node (lf 15369543845) (lf 1157560357318737988) (lf 15369543845) (lf 15369543845)) (node (lf 3375401) (lf 9002893895968383074326) (lf 3375401) (lf 3375401)))) (node (node (node (lf 25839664226315) (lf 3178857) (lf 9076843030437243453514) (lf 25839664226315)) (node (lf 16308986037) (lf 7379508360984463310872) (lf 16308986037) (lf 16308986037)) (node (lf 16174948497) (lf 9372081008709192351820) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 639588114242846732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 819742003801809042) (lf 1080943082922860560) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8254906427) (lf 8043618171436002656284) (lf 8254906427) (lf 8254906427)) (node (lf 5973286937) (lf 1157532865769537548) (lf 5973286937) (lf 5973286937)) (node (lf 139105067229371) (lf 9224470992137856385036) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270367) (lf 1144001175226703902) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 9372080983420424912926) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 1044923634303172630) (lf 6375989279) (lf 6375989279)) (node (lf 3260687) (lf 747687700647411732) (lf 3260687) (lf 3260687))) (node (node (lf 6789194545579406164104) (lf 1117012562409111619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99740291233317385855918146) (lf 9371927869829187059758) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621449416) (lf 1157559258746617938) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473719) (lf 9224470997635414523926) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p37029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c63e8c7b232e06ac3104c118e821d14313873f13aa275c3a18c7d18fe31ec60891950cc608a48cbc7410e8a189c10b8da522b617342eb8e071bb6178c2f283a122fa06628cac7450e82175431047b98f72234c3d251938ec2226a8c8c65f0555463e1c5838505551a363a287431c0e36940fd86068d0f1a342e48686a31b0044004518b801600228c4c00f0411461e1c7838b0402081c8c2c00d001143961eb839b09991f9e3b287e6986f07ec0d84c358b720e441c5909f024d30be2718102985b0e9c266415b8b720e441c5812a80db1cfc3a18c350e8230dc2dc85b302b601b42eb85cd0baa381c33084cd185d01b639f8743186a1d143a085b90b661884603806d09f213f46178c2d18670e9c2624ba78a5637aa57ac26108d61912544c31f0e3101b660387450e821884311873f0b660e441c290e5151201b457a4a8982b61cfc3a18c350e8a30cc3a08c370e6a16e41c8838b0ab60c9438c918311a20db417182e50eba2e9c54488970256191401c84671859439639f8743186a1d0461b85b90b66197c33090e4a3070c942ad86cb0e3222e48c0c8d311a145fe8bf83a4873f0e7c8bfc81f0fa206728bec7cf103b218c40e4c078cba172a0adc15b180e45e62ea916f8c9e172a603c15b0e7e1d146198743186a178c61685e5174e17841c583850cba03341478c070bb20aaa603c7450e820e3c1c58623033e45bc104415b8e7e1d146198743186a178c616874122ea45e43118621180e10ec1d387410e7e30dc3a18c35185e19840ad4c078e7e1d146198743186a17945d3838b070a301c8bdc19f055545e68ba873f0e8630d43a08c370b7216cc2eb84c3185e19846ff91771bb51eb63b287ac980f1cfc3a18c350e8230dc60386631bfe16e42d984c31bb630bc8bbc4a31acd45d62ea91738ca2172a8b8c6510d0545be0188008a2db382c6f785251bf545ae6b486bd1ac545a61d088158b8e20548b3c8c310e545962ec8622a16b16cc1c8838502b9056e686873f0b660e141c8815b15ea05246b3484d8bba194485a4753800a21344488752a2c716f42dc801300160fc28b0c7d30ed3230c3b4515f89c60f228aec2990339456e3a287410c41456639f85910b81455e2fc86d8a2ab09ac0cf81fe95b7455418c831515b5455656983231609454e1be85ab02f121b643685a2a2a30cc48a7c18902b1452e0c48563229544f61ab81c32279453632685caa29716142e051418b0a45148a051498a1a0ef267fccfd19fe0e4a8a3c3a70aca10fa8a2c55d0abe0ef26a7cd4f1a9a0e4a8a1c80906e5450623783db0b8144fe0e681fea27b0b3c32b8290a277194c35851398eca21c289bc75f117544d61b9821910121fa646987e8a26706242b6806d80da056a436c86710a7234c42947638ec621b42d15131864644be2ab821d08421fb441ec86f107944b63f5889d11ad237646f88dca2571ec43ccc8c70f3144a6814852720491fde46987f6a24f144c36b47b3915e1eca892cd951b260e4a891c5d1077544862fe86d8a23f09ac197819f19e733cc67883929b5736ac6d68392a23b194c2e5511b8b9a172a88cc32f04d60e4a091c18b024505ce0c38172a22f0e9c1f84d539aa2354c1c95115830e062c53151138752172a888c18b0a2a04a2887c18b025143a60c3835302e51f5687487d4a21b20b4425510b90c62332884d0951055441e04891058fae440e457877ca20308dc87f4f85819a3e1287fc30f042943f61fa841ca1f71ce42ad837302a6202446987b8a1f30dcc44d889d101943de42590f5915e2322653c22700dd321e32b85ca907f237c41f4c83a19a06f243ac8750b8d317e3ec879d91221e725d7c7450e821cfc643863119051bbe2d985ab019a14fa374c7410e7e1ba437286eb0dde329a5d6c7450e862ebc5d485e317591ba63a0873f0dd2314c3718c5e8dd31ba436e8c50a1e742f43e947dd8e9e1eca3adc75b0fb943c60b0814501221ec43bdc8c70ef543be3a98004a1db003c0044c318e8a1d0c2f385e9186143ae0658008a1d3231c424482d915e20b2873c3a50e9320543a487478e8e0012872c4c7185d438e3a0873f21c2172486547d18eb61f42870c65b0b95437e2eb87450e82312a243c399090d43768538846a1a31d143a090d0a13b001484e819c8f1f230c3c750db808e05240a150d9845206c20e0c1910381213e431884e90f321e42e350d78b8e121c43cc87921ab224442650d38416188a868c2290c45433e1258214a19b171c3ea88c710e9312e215862098931d0c3a08c490cc6312a0e0c23d0381432e1878706a193074c0df50c780260022862c0d31acd430e2dc85b3002a1332860c14901b942fe43c85c6a17b230c3e450bb845e188a3b9c8c30ee542e684b882c8e9f22bc3a750b78176027a85ac7430e820a9c34250a9a152101a859c863106142c66cc81d31bdd42be6ca81d31bb142b66d281d31c0d2f0e3a287430e7e2f2c5e18631171d1d46202882d0ea242ae3a78004a153426c41650a791862052852c7430e7e138435850a3819a0a4a850c3970b8d1d363a687d48eaf171c43d87558eae1d540024bfd872e1d1439f8bfd17fe18bc203509f8192002284ec7c911861d1a3a6c74d0e971d2c002509b8ea2426643b85c6a12f22bc43b5095918e1f52849c1910381120e1cc8482a1230e3c1c581c30401) (ReplayFast.packedGroup 6 0x2a9428082e50232045c00c80d1018e324452a801b003a2f1c63783670326067c5ed805509e60fc407884cc89e709641cd83a71822119489743678e6a0e3c1c5838505560824078c65f0bc21b2a077c5b907220e2c09382390e7e1d0c3a28cab0b7a0e441c780ef14aa031c3638033006a33ba077c73f0e861d1465580f119360d9c17180ef178d0d9e39f87450156308c0788c9b0e7e1d1439a88b90e8632ac27985b907220e2c1c2812b186a003489a82ab0cbe1b2a077c391071616e4095873f0e861d1465584f310ce1d04656855b03021cd401c802d18de11a42d1857d16f203bc00440f18e7e1d144048741195a0c940c0874319561cd407a80f301ee2de403682d9068a0dcc39f874504721d0c65585b907220e2c09580f106ce295401986c719df181c601cd630f87052468443678e8a1cfc12e8bc7005a0022078c7450e7e00d401c8a5504ba2f1a055c8090f861e943a0873f0e8a32b4192818104721d0c65587350b7a0e441c782df18062a94078859909e613f464d8c6f237203d407b8b7900da0d141b9817100f6030c52a80ab0e8a1cfc2dc838b06ce09740548bc702e200e45bc80f5221d02ae39f87450e8632ac07884fd18de13cc64d85990f4a300c55282df10121f0c3a08cad064a060411c873519de03d407b8b7900da0d141b9817104ba02ac5e3803919791b1e0198035234d03c639f87430e8a32ac16f8741195a198c39a88b90d8e1b2c3d28c03154a16e41c8838b0256049c89a800901e603c464d869500d944d6017802d234d300e16f81810a02033c08b42398e821cfc3a28cad0e8632ac02891bb154a060c28082e51806308c11c9135218b16cc1c8838502b130be2ed86848ebf060c2ad80cf236d08e63a2873f23762a946178b7901c6326c06f875f047216e42d59163232e13b2601c73f0e8a1d7c8dd8aa50472458c00480c9019a09e48628c0300d946868cb84c6a2d745ac6b351638e861cfc16486570d651f8e44e87e2a173060c8d74c038e7e1d0c3a28cab0b7216ac6c284ed234122de3a18741097a193c34147f986e604644058767917a1e9a3afc73f0e861d1465591bb154a0044009823b0cbe0b942808735071e002c1c591630412178436588bb0ebe202c45b87670ff2173c85c8c2f16f208e40db8c0300da03841a282b284771d0439f8745195a1d0c65585b90b660e2c1c2823a985f1cfc3a291c30012004c00891bb154a1d046568743195616e42d9838b070a30bc11d51c38b560e441be80c902ed30be8e18651109a197c39f87430e8a32ac8dd8aa505ca14043a087350b7216cc2d58391071e0e2c1be80070016004c8b182090bc2173c3658683117613143af880b180630bc0bb4c0384721cfc3a18745195646ec55282e503061d04656873504ee070c62c8c0306320cf41b98253049e29540318bdaa2c7002c8dd87450e86467c8b185cf0c01470e328884d23761d0c3a085b90b660e3c1c586870d0a173c2ed84c5019a002400591630412467a89acb2b0ab6033c8db87b9022d347640583728473347484f873f0e8a46ec55282391a3a00243a08cad0e8632ac2d98391070a43146118663226a359c0678159165544d68dd82390e7e1d145528d1d001243143a187410b7216cc34391350d0a176c06684c4a26b1d1439f85b90b560e2c1be864b0c9e0b3c27691c2a18b1d1439f85ab07220df413c806d02ee03845bc4d1d8e7e1d148dd8aa50e8232b43a18cab0b7216cc1c7838b070a0044005801303fe467c8b186010b9e08ee26682ab192243146114239871e0df411c823b0495331e2e885fe84771cfc3a18745195646ec55282e50a02060c028838f071601ec11d8019001602ec08c8a55007600f43d383e90ebe08043c38227016609645ed423ba39247346638d770e8a1cfc1c7838b1b02081c8e742399aee1cfc3a18745195646ec55282e5030601443a08cad0e6a300c11e823b047234748e591c90326089c5ed83232269473e0ea8bc6a39b174c86851cb80f61cfc3a18745195646ec55282e50a02060c02880190176046452a87a704a61d7c3c380b2a393331c6bb87450e7e0e3c1c581ff1ae607445e351c78306046c05c91c58f4e22f43c351c39936039403651c18a5632828dfc5d30bfd46ee8dc80c9237600228dec8df0ff146ee2dc83910716002c09551b987220e2c2dc81268f5721bc3d551a58bce46928dbc32502a52a263318a88a3570b7c36551a78e8a1cfc8d385e32355469e3a2873f234e31ba8bfc5e522fd46d63e08864a367168c8d8c7a7117a21a23b0c7610f111f0646f87c0a35f046c3dc8152915b231c45651ad8bba1a128d5c5e9178d46a62ee81b2976f0f3c5db51a78bca2eda8d2c01f19b5468e3a0873f0e8632bc3a28cad0b7a16e41f88c750bc6007466d51a18d2a326a8cfc7450e86181c39f8cab154a2f1c63785e90042336a862c663218946766f985251c21466e1f783b8a3330e948be819aa32f033400447658eca1e328bfc01b19b542e63a187410b7216cc34286870c9e131263ec8730b8d31ee0248c798b8e42e42014c11a32a304414a87410e8a189c10b873f13aa275c3a18c7d18fe31ec2dc85b3232e198463c919922b617242e685d7098645fc35e85e3214a377c1cf8da8a2ff36848bf8dd8a3331d043a282290c4d465e60887410e8a189c39f89d513ae)) (q (ReplayFast.packedGroup 6 0x45d43a2873507160e142ff85d10556314c8d58c24883b1d0439f8c75072216f41c78019018a295c0538b0682df17648684079832645d43a0873f0e8632bc0368745072216f42dc85b3071e01e452b80c5001a05bc63a85e30d1a10748df8ca0883b46841b3416fa2ea1d0439f8743195e01b41ef83e9006e32845e685e51c0d01e68ba87410e7e1d0c657806d072216e42d9838500f200340b7815d165e10741ef83e9099a328464b8e071ace343406a85e500aa30945e6819f17b910763a0873f070a16cc1c88079001a05bc0ae8b2f00da02943a18caf18ea00fc2f181fb180505be00c806d08d609840c287410e7e1d0c657805101721e343c48813113a21c441387a902de31d42f184fd07a905be00c91750e821cfc3a18caf00da1cd41c885b90b6616ac1be83df07d2133464b84f91012328469f8e071bb617942548bcd0b4600e4553841d05ca05bc08c4ca18e821cfc3a18caf22ea16e42d984cd192e20242528c231bae376435e8bb31bbd20266b38d5722d612845d98d5e80f345d43a0873f072216e42d9838b02562a9c404805100222c1c63a80791986359c00d8bcd18fe0f742668d57192e12848cb8d5e98ff45d43a0873f0e8632bc1c7838b22d6458c1034bb38caa429203cc7410e7e01445838c7507220e2c2dc812b154e02948ba8743195e01b42d990c5165e034464b84cd07ba01e45d94b078e7e1d041c8838b0b7204ac55391750e8632bc036801d1942337c6118cc290131cfc3a08391071616e40958aa7032645d403685b3070a05746568b2f01a2033c64b8c25099a177c404805500ae2f7463f819f074e2f344688b0690130e6c3a0873f0e8632bc036838b06fa32f4650801b18ea2f341d3911f101132b66758cc3014e3462655c42d00e13286280846b04c206142f1801d01720f5c3c68813104d01e68ba87410e7e0e2c1c28b2f01a2033c64b8c25074e0aac0cf8078993745d43a0873f0e8632bc8b1916a992345d43a0873f072216cc1c5838502ba0aac59780cf184931be10b862698bb03442aa90b898b3358c15582991849308e8ba87410e7e16e42d9839b0956308a629d1750e821cfc3a18caf0b7216cc1c5838505561334616cc250cca325a611c4cd192d1e2e437878a96ff098423580b482df05ec0b78b7e982330d4553489991322bd25edc4e30989107639f8741154e0e442dc85b3070a056459780d1083a325a5e3c54b21f92ece8bf8bcc96f3085c03b4b2b8c962c9e2e785ca960f469463a4a558ab646dc52a8718958b138c0804aa5801e0f7c1dc48b78bb622da52ac8d90f7f21bc3df48d18e8a1d0c300484d87be0102404c7450e82189a3e1c5db0b9502ae0558b27160e04ec56240ab81562d8c0988c528ebb17542e5439f831e0e7a363c455082113ce3a0873f0e1108ee3a287410baa188a11cd0f90c8903be1ef803e815b01b43a1873f18ba17945d940ab826a04bc5ba406d8e8a1cfc2d98391070a08e4036815d165501b605580df0e8a1cfc2d5839106fa05dc5bc806d02623282036c0ad00da0022056c73f0e8a0df42d580ab01be0e440bb8b79025e03bc62c406d8e7e1d141be85ab0156037c1c8817716f204bc62c81630e821d0c2dc838b09e61b1c6488127015a2a9400780e1047601b413b86868d8f1cfc3a2837d0b56037c1c8817716f216e42d9838b024e2a940718c9b0916181e187853e89e702ac06f87450e7e16e42d983910716003400a8127154a038c64d80ad192203c624584c4815b1cfc3a1874519560e441c580ab01be16e40938aa505ca16f41c78239018e29543a08cad064a060439a84f301e21d746758cc3101202b41b940ef81be1d1439f85b907220e2c141806d024e038455240ab8e821cfc3a28cad064a156c3a18cab0e6a0e2c1c280ab0eba23440778a890e32464461140ef8e821d142ec86210e8a1cfc3a08cad0e8632ac19280ab0eba23442ad87350e321984648865f01de16e42d98c2c883b43ac26240ef81561d7446887410e7e1d1465683250ab61d0c655873501de107464843678bbe0eea077c36701de08e43a2873f0e8632ac8d386070f8503be07780ab0eba23443a0873f0e8a32b4192855b0e6a079c0fd86c70cbe1c62363c5b90b66131c066918686cf03bc39f87450e8632ac426865f06ce07ec3a1873f0b7216cc6a584c722d6139416586b686cf1d143a191a70c0e358a077c0ab0eba1cfc3a2884d0cbe0d9c363873f0e8a02ac3ae84f301de32421b3c7450e7e13cc64885bd071e0e4411c80c714aa20dc3a08cad0ab616e42d98367099a0e6c1d38c1100ae1194210484d8e8a1cfc055875d11a21d0465683250ab61cd438c43678e7e1d141c8838b0b7204ac55280cf184616f41c78239018e2954637919f06ce067c02a8bda8d8f31bc39f87450b7a0e3c1c88239018e29542dc838b0256330c00e8aa489e71cfc3a288d10e8232b4192855b0e8632ac39a841d8cc21c62078c7450e7e16e41c8838b01a203c21b3c73f0e8a16f41c783910472031c52a85b9071632f400e80f182562a92077c73f0e8a16f41c783910472031c52a80ab0eba20dc3a08cad0ab616cc2d580ef07360e9c608805708ca107487183f31a2a15048e040ef8b7216cc42684cc81571d0439f8745195a0c940c082390e8632ac39a85bd0b7216cc1c8838f0f4a22e40558c2301de) (q (ReplayFast.packedGroup 6 0x62c3d350a18ac6454284dc3352265202e1b9880b0fc322f43f04c758e1e1c2a408c3730b4644e440848738b8e31d44394807900e0dca409c3731026204284bc191219122362e39097111935de06685b90b6616ac2668541093530d632c911a91bf182461a47ef91be1fba44dc46b0b4621ac44e889b15e9359e29f84109ab717342ff4831a21620c2677c22f04250e461c885ab071e0e2c1be824719be084400482c7034605dc1048029013533ae035800899bf091c0e648c98c121c944644bad8bce2eb2669c2ad051d331e883909299870aac148478190c61e0264cc18f19311d3e025874e98cf1d0c3a08c710dbe319a65ec6bd0d3932b63308bfa99531d0439f85390e0922c644888b0833b063c0ce48cb9122232a5f8c7450e862e1c5f885e517dd32863a1873f1b7a370c6e3872500da30142f28b92993736f46e18db91b6a371c292872517812e961c89152972300b41044b858e862e125c7c6931c292e165d28b91171e178c5c24c99833a1f262e391670f91325e0c79198974f14a45d34bc18e861cfc0368ca50bca2f02648c5b30b56150263fc5ab0b7213b439f8dc71b8635dc63f8db8990b1d143a0806d193e1b846264bbb802a06c25bbcbcb0c622ddc5dd41b9979606e45d14c8397962e8c31881b9177614a46dc4b778e8a1d0431886df16ee04c45944c81915e223263fc7250a52134464c4c7591861f240cc4c6da12a205a632c7250ded31666b690db1a2931566f7860d009e14ac20348c98dee426c464487d90fa18242e34c3b91162122618c14900b92eee3a2874318ca32742f48bba974b1d143a18ba4985732145f88631190130a61638106984b2f2c3a28743178a1b845d68c550bd230ea5e2c7450e861d0461241b98e8a1d040dc8631178a1b7c5dd4bcb8e861cfc03691a71796179c6394beb8dee43dc2444be98bc62fb25c8c5e50bce2faa5c5c7410e7e2e4c5c886df17152e966008b8d0bd22fa2372c6e50dd601e243cc87909112e8e3a28743174630c461485e518552e8e3a2874317462e942f18b9c98a743340df4bcb8e861cfc8d38bca986b1c9431f488b918e222a616c87d0b8d30966548bc50bd231b2611c6ed0dce01e2608c01307712f9e39f807917fe1b9c5f34c038c7218cc036487790ee42823bec19119051d3e0b08091000a1d3c3be4bdd8b6616e4266838b070a0aac3a18d5b1bde37d46e78d991be60a6425586bd182d2f360c080d105c2046a33ec01d04b201548e346718ce219f42e54b2f866a0572583c26d01852a9e2c387328c7718ec2f2869a94af11fc13a80c4917711d42af85c08cff19fc2b3872091331d0417986770da905760c4815c904f033424e4809864a1c5a3eec00f0ba2466a3d3c0f705d604a23c6c5d707711cd62eb83bc895305fc22e80890b4646d40b8446783020c8402a815282b700143ee813e82b30b9428085a32362045a094c50b024d01e61c2838b0b6616e41c8873f0e8245d40ac807902522a9c266846702b6325c0ae8b2f01aa3094155800d186904a6094815b80f205648ba84a91ace00240068c52825305648ba87410e7e0e442dc85b3070a1334233812880f305648ba87410e7e1d0c65783910b7a16e42d9838f070a119c0638a57030a01e406f815b154e0b94280878d117a1e9c08b84cd0253057440440798e7e1d042de838f0722119c0638a57030a05643a18caf0e6a16e41c58129154e0b9428091a30bc21e3445e88bb0f4e1b2c03c8c75003a334c611811a80f31cfc3a08391071616e40948aa70f1a22f43d385bd071e119c0638a5702b2468c3a18caf0a020b940c2874500f22f34300801b0ba6324408d40798e7e1d042de838f0722119c0638a5702b20e2c2dc8129154e468c03c8743195e1cd428082e50bc21e3445e88bb0d9617d45838899104d2c1e2de838f0722031c2d9838b03fe091c04f8455087e456a44cd1750e821cfc3a18caf034a430c616478d8e7e1d042de838f0722119c0638a5702b2468c2f0806d0e6a2262233c7410e7e119c8628b2f0f1a0022233c159001600442334827801242d4597878d82b245d43a0873f0b7216cc2668c970952034460844a98e821cfc8ba85b902b216cc2668c971ace355c25080cd1abd056627e8158883b175c1dd4159883a002420e806d0e821cfc3a18caf02b231d42f191750b7216cc06684a9098e0d9a20ec00f002a107227cc2470429056639f87410e8632bc03684f90bca2f341ef841d002a45d41c885b90b660e143c680cd186a131c63f8159154e202664b80d1165d1e361ef841d0f13005400444f987be107400a8cdb0e821cfc1c885b90716358c0958aa70216427c6c0441d8e821cfc3a18caf00da0e3c1c58209179a179425440798e821cfc3a18caf00da0e3c1c58079083a13e427e8d3b0bc6179463a8bcd0d1b0f7c10444fd8e8a1d0c1ee8cc689f345d420e8d3f00f2314a20ec079083a13e41f483dd08cf45d43a0873f072216e42d9838b070a0aac0958c53099a309455384671acd13e620e807922ea1d0439f8743195e01b42dc85b3071e0e2c1c282ab095230942f28bcd041208041ef803919361334553846781a6325a20ec0790e821cfc3a18caf00da31d42f1841d08ce12a68ba8e071b421d0439f838b070a3162233c06d0e821cfc63a84670e8632bc27e85e307aa209443788bf00f2) (ReplayFast.packedGroup 6 0x45dc6ff45ff894212ac6af439f8b921d043a28621217610cc3288623042e104c2d983850cae196c32e922f081211541148215050a09fc144815d039a17fc4688b8b073e0df42d5817917f208f46de8b771b8d2fe66a38c831a750e7e1be85ab02f20e541e583bf020e31fc11e8d371a4a34fc68c84a105320e7a2ffc1cd0e8a1d0c1c7838b040244fc1f485fe971716cc1cd85b909861d0c3a088d119422fec5c590ad09422fde5fb8bf90cc62f82856ce010e4a38125c5ce11215a2e2a5fdc73f00f22f8c5c98bfb0cce42b2918ce110e4a3832917d0bb1acf19742d5865b0b66359a85dc39b0b921d043a286210b7a16cc85d843e9ad335b43928d68a45b18ac2e3522b833248a63e59227a12a06fa912c22f087d488e43a886b0be148860b78208a43f1d340df521da17a0662600cc030e8a1d0c39f8c010c5e301290dc4330819336e90d8cdb03a6333a90dc1d103b236f290cc00b007d485e0c981cf215a36fc0e49217048e07240c987450e82104c313873f07160e1490c8df30c4217241058707081e486c0038cc2a4371bbc00452198b7a16ac1f98458a42f1d143a084130c4e10346f99217045e3432468c5cd11a1485e20984191bb6175c8ad521585da1b5a909c55d0a81484600a83b8a41f0d740bc403980720bd4095520d8a1a14141e04d2f9a5a34bc2e045ed8d7a17b2905c0a3013a482613380c69b0303241484d7f9b0235fc1c95207a302450a902c4d10909480e24f85190935480615881bea3ff164c0bc51fd82ee028a8fdc32f04c60e4a335c70f0cd547e674f84ab1de1474e1cb91d29a0b34146818392a3ef1af42f851f5894219ba335c6bd0cd547ce1ef8206a3e312847c951ef8a22049a8f6c8b10fb1466e268919aa3d711c41e251e983d207228f3c2ef040d4796153828ea3c7443c45e51e1855246a28efc519090d477623c8b06a3b7133c24251d9890a475e1e591d5899e0f1a8bfc2991d310fbe1f7917ea3a742ac8d3882d165d474632c849b0932135429b51cf8e161c1c1ad8aa6a39b15241d251cb801601028e4c2ed0da947060668290a37f0e848be8198a37707540df51b98ba20f741dc4b2f87962cba8dbd1af093538ce71990c91c4d14de29885370b8146d685e9182a36312f424c91af800e0ef28d5c6590939469e3a483a0a34b07bc15f81ca90ef100c4168876a347101c8d0d10d090d467e25284848c031b54300519b856203b28ccc00f07be0eea8c8c3d90789461e1ee83c4a30707440cc517f801e448a8b3c46d077145761589092a2af0f741e351558c0617fc17b85090da9454e28c8488a2a317442e5514785f60ab4149513d839e072a89cc6bd0cd944d654485c6a267042c075879d21dd29562ef8a54a25f1be42e551278ade0ce40ae4b2f965e0f12890c4a1094a3e027c3d01709463e1a88fc1d9033144660e78198a21f133c22083c8a217149c1e283c70882133c203910d117943f642787cea1f719343e150f9915a1a72875c4a1090912a61a484a898bb177c1de4bfd855a1a725f5c5df002a0ef25e6c39900092cbe22084029513213c2424a55802a06d2469c48521ba0e92463c3df0079230e32d80c9052522f62938488915f0e645f548a58c162ff233ec4690cf905660c181588303060452a48a38e72460a44ec2e9227922460c090fa910313ec62e487f89f62f32426c00f109903be00780ee90131ce4404487b8e762a22437c74322ad218e177911890bf1d0c89043a5872a0e92365c73b0d951b2639d86c882a706040a947298e6e1ca2059c18501650e8e1ca83a287430e541d047138e721c4a0ccc18f0331066e0c7819a832f063c0cb40b9830a02e205ac1850169191639e86448237060c08d41178306045a08ac183022904660c181188e2b1ce438a47198e721c62388c7390e211c5e39c871688070e5c2014405872e1012200c39708010ffe1cb83fe880f0e5c203484590de217a412c86f1089201643788248f8f21bc3e34005900a00123d0c8050f411e5640287948ee320143b8450390c6140a3dbc8630f6d1e7e431879e8f27218c3c9477790c61dda3b7c8630edd210e44e88429077227441d47f3913a1fca3f5c89d0fd5216645e885890ab22f442a4823917a208a3fec8bd0ff920de46988369007234c4014871912222923dac8910f691e4644887908eeb22bc3ba486b918e22023b5c8c70ed521a646188a290cf230c43f45c790f6171a2d1c8710b45219643585a290b721a42d1480f90ce168a406c8650b45140e42d850286e7203c1b94759901a0dca002c759000912161cc848489130e6424440b7830a02da0dfc191037d06ee0c881ba837b06440de417182fe05c2034c069165d2a9e39f8aa68cff1d0433f50d18e86449a583c18d160d32ae0098caa8253062c0944367802a0d9a5bfc18516fd2bd639e8af4a193063c8ae50c385de4552852c475228d329e0088ca6975f300c5d740c7831a031a060c18d018102fe0c680be818b063406240c3831a030a0abc18902ad05560c4815482f7061c0bd4177830e05da324c7450c9104ae0c5812a824b062c09241278316049a36cc7430db11cce39f87328daf1d0c36b46d58e861b52369c7430da51b463a186d082eb061c0ba4179830e05e2398c73f0e611cbe39f872e8e5b1cfc396472b8e7e1caa390c7410e41295e0c68a568f4f)))) (q (q (ReplayFast.packedGroup 6 0x21f630487568f4f08542d985ab0c0d0e462de80f3073e172c108861d081a115410b85cd02de437c2dc85b30b560e446ec8d2f10fa06643e5909510d622b437787a71b620f1c0e684cf055a32f41648dde90fb073c85781c91b611e9e3a1873f07960efc2f886b10d7a377a377c23d03790e461c780f90b7a03cc1cf85cb0422187420684550186103c28c8217042a0bec2e6875d02de437c1c885390dde2df43d385b9073e03cc2e585cd21be16f41f8838b071e05bc10482110c3a103c0e483c719b6122c46847a7872a063c2dc85b307160e1415584cd051e12643d383bf0086073c0cc87cf0fa21edc43e8c5896fb0df42d5817917661d0c39f849f095612642718d1922d635a46a5816116f90e46079839f0b96084430e840f0b9a1d7486f85b90b66130c1c848d1871e05bc1c581ff01e60e7c2e582110c3a103422a90df11a22e221c8c395031e14641088217072212844ce87cf033a0a545c285c70c6e18b40364b858e861d045fb43919bf60e541088217072206640e781d3039236e24cec84f103a12840dc91d707450e463e8818f21fe21f470241b98942120a079c39f0b9603e42e6816f01e60e2c1c781c9041208540e481cd0b9616f42d581b908b20a0c1c841b9878a00c4141800881f308bc10840f3933a300c0b7839f0b9617342ea85d70e8a1d042de85b90b6616ac21f8627042e03cc22c8be3175e03e411e90e31a8e34cc6978ce70a8214ac20c8c7681f336c46da8d911b7e0e543058663193103ce60180f321c61cfc3a186b10b6616ac5f48541104e16cc2d58541171a063c1c7838b0402326c5ee839718fa171c85980f9217a2fd207ccc551c1503ce601838f071608043a0873f0b7a16cc2d5837d01f203cc063809b02ee13ac07e84e3171a14f466d870517862fa464d8b8503722f2c5c78ba296ef005c00440f381f20f141c7838b040216cc2d5838502ba03cc00382ab21c60a3c5f48d770a822e143d38b77012a010a5c2cdef1a1237ec024910a96ef16e42d984cd17722ddc5c58de281e70e2c004804101e604a207cc5bd0b7216ac1be83f1077e028c07c809e933b0e7c2e585d50bae17340b785bd0b560e3c1be899d0422085c1178b850882028c04f83c50792031c07cc02b001203e40bb4b85871e0e2c1008b851bde37646de8b871a112e163a1873f170a2fc41e583bf0d622e345c98df51b6a37cc35e81d317852e4e0c78bf3217a2e4c6d88bf583a606625f9c60b17df0e5c63e4b93a17a429c0cc83a103a6106467d4b8d871e0e2c1c2837d224a36646c88cf3170f182c0c88049083221da4cec38f071608042de85ab08b20f141e5899d1b3234946d0844717e126765c38be30e8a1d0439f818f171a26745f88bf517e62fbc6ec8e070c56198440a83a2971b2e340e98db5088e34aa5c6cdef088e34ea5c3c7450e7e2e4c5c6862f170d2fee2ec85ca97f346044074beda3ae17c25f1cc010e8a1d0c39f8c2a914b1494244482b916242fa1cfc39f039a0a1410a439f914a0e7c3a287410b92188c31085bd0b7216cc2d5882b1b6208bc11e843f1a5e11546b3482b905617243a087450c421d0c39f85b30b5610ac27e86570cb6197429d8be917c6370c6de8db51b8e36e435e87250a4a32925f4c60b0c1237e25f1c4fd0b921d043a2862108562f8c0c887450e82172431182171bd60e641148c7d216248746cc4be3872e17243a087450c42229460184130322171c859804f080520be1cb8c7a905719444528c03073e17243a087450c42104c6ed842b09fa10ec6f98d0d072e182c0248403105620bc416886b21aa2f8c3188be71b7e2fa40e48bfb078e127c267848d090a37fa5f4c4fd1c0e0f2c0e481cf0bdd2f9e0c8909897c717243a087450c420e7c6ed842b1be6229460184130c1610ec6868049080642cc1cb8be317ce07246df81910b8d2f9e6ed83df09fa0e3c1c5922097c713f470385b90b662f2c5fd8bff078d22963a1873f114a07345f384fd17da01b403c8c0522ea2f8c7038bf917d12fb65f686570cb619449184bff891a131a5fdc38f07160d9c8c4841c97f32f9c27e88a503920e3c1c583df24412fb632b85c90e821d143108be7114a07343a185b90b56196c32e827b058e42b427683c7074e35a42528bf697cf0e7c5f386571bbe1c9432d8de297cf22940e6839f0e861cfc03c8c0517c645d46ed4be38cc609ec5f148a5873e17243a087450c421d0c39f85b90b66229403c8c050cb62f9c5d9864b17f21cfc2d985ab085613f429d8bff22da13f43a1873f180a01b41c7838b17d92f9e3a1873f114a3014036839f071e0e2c5f38ddf09fa2fb47044be78cb622941cf85c90e821d143108bfb085613f45f34bed8bca178c5c991f317d92f9e39f85b30b56194432e853b17fe2f9c8ce8dfe97cf1d0c39f8c0500f2198c35e8be31c1609fc5f34bfb8e861cfc60280790b7216cc328865d17f3376c2618cac914b196c1cf85c90e821d1431084130cae194432e90ad073222946f18dc71c2a384421584fd087606446fc8e0b1a2a182c35e8049180231e2452c6570cba42b41cc839f0b921d043a286210b6616ac30487251bbe370c215843b032237d429d8d110a4a01242e390b3114923462de85b9071e0e2c11481ff11a20fc45dc8dbd047a34ea5dcc7450e862f2c3188c8d177217a46304b8b8bfe) (ReplayFast.packedGroup 6 0x16cc1c5838502de00d416f8cef00121b7421f86210b92465466146dd8bae0eac8ad40ad815a308c5e042df80f203cc3a287410b7a16e42d9820b0c4e188c1d483f1231610fa01ac16f09e61b6c2f0807901e61d143a085bd0b7216cc0038c910dba082c313823b0c460ea48c783f1087e431403780bb006e2e9401a8bc1019a2e9a01ac05100321d0c3a0806f006e00d437486df05be2cb40988b7a85bf1d0444889cd15a229ec5cd854f06420b7a4e6c7450e8217941718c2115462ca418d8501019e153c85c48918e8a1d045c185e517b11ba63a286e9139a22445ea85e5170127363a28741193e17945df4891864627345678b9914f2156c16fc2df112127362f282e316422a7c60e855b1123140406790b88dd31d143a18741193a328c5de8b7116462f5c5508c1f04be0d3419082dd019e224236ec0790db6324467790b523861ba436e47a78e8a1d0c3a087a718461b7c62b8c5b0bca2ec23d3c741190a1e9c2f28bbf0dc22eaa3d3c7430e82328c3708c4e8dd31ba4677816f00f21c945be8df51b5201241cb818f0a56321431790a88dbb1cfc05544f383721e9c03c80f30e8a1d0c3a0873f170a373c6fa83950d7a27346388c730dc21b7461e85c7041620742798626970b06e43d387430e7e2e146ef86bd0e4a31ca5c2c60d0f4e1b6c03c87430e7e16cc2d58b850d7a31cc2a08c66970b05bc1cb87450e8236a40c785c7103a0e8420984190c4e08bc68841b98bae03cc3a28741170a188c10581b8970b175c36d807901e61d143a085b30b56172c311820b170a14ec24883c68f4f178403c8b8f1be60e5c30687a7031e30b484c8c7d0fa220b48538ba31772376c2eb915b082610ec20280491a192ee63a287410742104c90b8baf9712189a5d1c0790a5637ca0dccc230e821cfc0dc4b8f8baa1b6c03c80f30e821cfc2d985ab0476172c105864f0a762e1461181b8970b1d0439f8c3918d61b8463447a782de36920dccc410dbe30fa03cc16f21be01e40dc8dd70732438c6f186090f4e36540c787450e8230b43e88b850b92188c10b90c91aad2e1686f807921c6378c3048d95031e06e46eb83990b8e213c07982370e861cfc1c7837d170a1c946ef86b1099e12248b185190d8e092a5c2c18f073221d444585c7109e18fc22083c9099e454c20846e58d7a1a620dcd0df00f2438c6f186090f4e36540c780f3046e1d0c39f8bb31bbe1c9432e85cb0b9a376435e8a0d10ea222c45688df221e1a6203cc7a7072a2e3c2ec8b8500f20f141e4840d08220f2c26784130a320e8440d881d21aa06e46ce818f0b8e438c5d140798b66437c2dc87a70cbe2e142618b8f0bb217340798237071e0df4220845504962ebc10b861d04160e7c207851922c60e543a1873f0dca2ee44ce8d9d1bf6380485686bd193201e43338c949773224c5f146e5974612844ce87cf11262ee4864819d18921b946b64baf871e0df40798455049611042d990df0b721e9c32f8b8509862e3c2ec85cd072a08dc3a287410c4e104c204839122c62fcc5f88609175d2fce32f8b8b07492fc640b881d11162f8e2e3818f17712ebe1ca87450e861cfc1c7838b070a0df46d58e051c1638540c784a10d7a0e9464a8c8d103a48b25d1c6091c092e165c785d90b9a172407987a721be08dc5d18455088232a41ca8b85112632043c085bd0b7216ac1be8179175e138c0658101078e002401783f0975f2ebc000818f1ae634945e1c16101212ebe84c860917852e1622a844119522ecc1ca8bb9175e063c1e384e3170a237c5e1cd890e9e351a5c2cb851a852ebe32f83bf175e465a5dccda911be36b25d7c5b90b66001c266849897472e3c2e48ca9176617641ca921b078a103420883cb0826187428c83a10426206440e82fb0f6643d462c86090dee171c392818f1b512e4e015809c971f05bc2d990df0b721e9c32f8c0709861d143a08623042e188420985cb171e2e4c1d083a5079612841e28e0508120e425c9cb930f4e1d043a286210826188c10b8c070b66437c2dc865f0986172c5c7881f0fa243248718d6c97271e9c3a087450c42104c3118217180e16cc86f85b90cbe130c1c2838f0b962e3c1c5837d1b3a36ac2508391074a102440d83c921aa476a5c7c3950e7e1b6c3048657171e36746d484a10e4a0e944f58814971f0e543a187410e7e063c2e38c7d103a42f41d2819d0942199433390ad195d2e1e1e484910821282e22a921a8f4f437c50591751bb603cc5c3816f1b4a063c3048441072a08dc85f909921aa320446f8e0d176637fc3d383cb078e133c5c584848f4f437c50591751bb60e540b78da50c12063c63e90bd0b8e20743a287410f4e0e843138621042e173490b8198970f282c8ba860921be376c1ca8b8708192e2610b8198970f104c1e283cb02de36940c79168970b1d3c6c24b7d8e4a3442505d17521c638423d3d0df1bb613ce20983a0873f03cc3a287410e7e189c310820b0b921c1a1c8c0f30e8a1d0439f870509e6172486940f381e6437c1cf85b30b560e3c1c5838506fa05bc2e582110eba173430e840f072244946d28da10f4e36a45d990ff0a7d1e9e1ca8519042a0bec3a1873f0d7a43fc6d68725141623221c8c0f3073e172c108861d081e103422a80f90eba437c0c783911a7e376c6868395008a1e9a468c8cb0ded1e9e3d385391c22)) (q (ReplayFast.packedGroup 6 0x188c23bc4770c912f562c78174979714145e4c58b0b812f1632d829097870d4c2c48176978318342958406977f0e5c8544bbd854e0a325dcc0c71767099c1084bb185da472436c86a522352eb635591c8974f142436b4ba58a0a122c2764ba3865e0ca48e084ec90bf0bdc42f4ba18fd2086a5cdc58d06b61abc3974b998856103256ac51705f204aa51ecad500ae016c51e4ad595aa01645124b9784ea031a279c1d50be213cc0df4b8f8a2e049a2fac5f50b951ee63dc8116958f145c36c4a6d94da2e5c0688ac6971b174c0d74b8b8a72103a5c2c43b18212e0e108835104252e062af856509352df603b807104da03125bdc77b0f32024488780ec806b00d48fd4b63806a474229bc0350a6d22ee01a88ba967f00d48a04b3d806a452a431c03510c5170601a85c0872700d41c94b318c9209a4594c22304211d263a483a2964b0bec10a4aed8a3210423a2c74516e52a1660c8a8501a22bb2582c13116092b4640e88a6955719bc243884f114d2a8e87e848695430e8c8be819a953f0e543ab48d38942234a53dc581069a204240ac815074929be58a8b67025e310a4c6caab167e04d459e48b7817600f2457c1cf0be120560c78814911b0644629487983aa06f2439c39721ad20be5988ba101c629ba415d09503811d16628812f16491d0e0258bc28e83138c24e473f8ef6023a36ec2c701fd1a6685e819a8bff149c24345bd809e101a2dcc88d11bd01b6415806c8b67263491145ab903a0e8a27ec23704210e7e0b0804b028a44ac0764391832243340e0438f8e4a22ba1c5c4d110f10e1602590f086fb2d645a680e514c90b7e36f8b62837310b4206416f893e0e8a079c227002206c2056c68f0e5101e632c85ca80db1c9434c40358e8a1d042de85b301e601e401a83cb072202b46f790e31bf201b43108623045e082c21f85ff179622dc61286e1175901b6056807921c637e41c88def006a1d0c3a0873f0b7216cc2eb85d51b9e37cc0b78deb098612840dc806d0bc6324c36f8c9480db1d143a0806d0dbe323a0dcc0ad00f2175c6e785d51be605bc6f584a10b6616e426190e30b5614ec1c88def006a1d143a18c8b0bc632220b7c079015a0e442eb816f0baa2ecc5ee40ad8c1606e42eb8035079603cc1e384fd00f216ac22083910e8a1d042d9816f0bfe456c2e58623082610ec10586dd05be0df46d080ad092214ea1bec5bd09fa01e42d5845901e606e43a287410bae188c10b8391048e025c2ff80ef0c16336c0c7839710e50b7e1c7838b070a0df46d58d15031e20ba0dcc60b02de16f427e80790b561164079824703720b7c01a838f07160e141be9125079e0e7a16fc5bd09fa01e42d5845901e6091c0dc8397046e063c16f8c2d1b621d6c11d439f87220e3c1c58201006a0f2c07984fd0b7a01e42d58459012e1104665803f00162e3216fc0f30b7a13f403c85ab08b2091c1c881b9006a0f3c0b7838f0716080445b83cb179611041cb87450e82063c84c8c2d105a1d6c16f8403080e104c20c86df0c4e0e7c1178d1485bf03cc2de84fd00f216ac22c8247072206e40b7838f0716080404b8035079608dc024823b19f64864667423b83a606f20dcc23b072e0e446de8dd90372381c0c882df0b8e20741d284ab1ac522de1e587430e822f142f385e3179113f601a83cb07890e4601a83cb0e8a1d0c6ad4035872213f401a47c98532066a01ac03507221f2445b8dfb00f237bc1cb85d702de456c87d8da1082610ec705818f1a12183429280490ea11f2601a8e0700f200d46f783970722175c3a2874102de188c6d08217031e182c3e490c91ac50e4603c87450e8216f42d983910b9a29ec311423b80f21d143a085bd0b66175411d8a7ba44a18821c8c03502de36846ec82df0742429c0dc818f00f22fbc6f742df80f237bc3a2874108261064313822f1a1106e603c860b1bdd00d603c80f30e8a1d0c3a0873f0b7a16cc2f0803502de2ecc54f839105be33bc0dc8a7b087e18842e486b10d66133c84880ad1bf238146f18d15094210641d090dd090929ee01a868d8bae321a2ffc16f00f203cc2de85ab071e0e2c1008209048e0f7c53d41b985be33bc03c8035153e0e440b785e10b7a16cc1c7838b0bfe10fc2eb85cb0c9638440dc868d015917fe2f080f30e8a1d0c3a0873f0c4246542e48e110d66424405642df806a2ecc0b785e101e61d143a187410e7e16e42d9820b0476188c2e485d70d66130c848828305be2a845c58ddb0bfe375c2528d5695431d143a18c63176a17946304a9f976616cc2d5853c806b438c01a4a7b88b20f12374c1d3033243cc0de44f38eb6221a01ac0351c2a13cc70886bd00f22fa453d84810dd20e5c07985bd0b7216ac0b78dad031e21d443585f1039e074c6e382470396116416384ed079113ce03c803517d21ba41cb85bd0b6617540b7823b22b636b410b822f0826063c68a843f009221dc64c8441052a13cc1e24a7b806a438c7028a7b22f2384253dc03521c6197c70280790cba172c2eb8d768f4f0e5c3a846e980f21ba401a8df90bc21e9c6f5865917f6172c2ea8bdc939b0ab4448c295051d1e9e24080790b6616ac29e83908dd300d403c8df90dbb1d0439f86dd0cb61c1a36ec7450e82175c311820b01e513ce3a18741232a0e9c34340ad8f4e02b201ac4f30bc201e43a287410b7a) (q (ReplayFast.packedGroup 6 0x1f4c40e90bd074603540cd4e11804e45840dd4c0d839e261467e80070b760e240c383830b6a0e341bd818b01a2033c5508cf3001a069465d8c0d021613145628cec9c1b00644c28cfd071206340c4838d0316289452f801b1596308c11b8cff055a070c0ff8cf7034a06ec6748ae50fb6034c2d54cff8316062452f81871566001c07f8af101c233b2611c189030e2acc0c68a250136308c56f4985801e004c65d837b071a0e241c1801519e626140e781d11c1a33da4c2c00f002632ec6748e1102162612611c08119c92616003818b030e004c67680ff055a003c00a839b11ce0e241c686dd184633fc0ff8985243d38460078013197600544738389031a061c1c6818b122e285c5398a6703fe009c3b5874b00fa2fcc6724e0d80260dec1c683890706005467981b7000e16ec70681d91a0e174430281cb059245cc8e44e0b800e382a706cce9031629cc705c10b184533fe1c4818703120e0c1c6837b19fe00540098cf303fe32ec7058cf699ff0e240c3818907060e341bd8cff1b5e33440088d9303fe382e0e88acb025a2cd2704c4330c4e1c042074e0785d6072a69bc4731a6d381617782e7039538062558da89bff0e543aa4da9879e1af41d18da90be137ee0088235036937e629484889beb158c0ae4df387d20f126f7c1611e0937ae020803b0a0e11f42e04de385ca140408c91c5016d377e17482650386081a6edc59502f5137e066865d1bbe0a4c874835302f2137c6ed4ddf8cba03341ac8c3302f2376e2c4849c9bb314a42434dd78a1a14141e34dcf8a8615042c28dc789ba0f226e1c6b90d66136436c4dbf8b920a040da4dbd8b4a16c422c4db98ac614fa119c23304620e4a6dac4851b6343741d14dad86b6163435787329b570ccc33f4da9903a22126d2c4550819368623d91eb0c9136761e283c90a0e0fc26ccc26917b211ec1e24d9584c60e4a6c8c5090da10b3616681cc9b131e5440f4d8588fa03126bbc56f229d35ce0e583571adb0b9c01a4d698bbe06ca6b3c2270425358e28384ec9abf0fc41e34d5b86c216540bc4d578bb206ba079c5d901e526964d2808112e93236120820b1919352e1098215044a087c654c245072532360f48211042632345c6824505ce32a269dc2271a75351e11485d90c4907ee2e9800d03f643626a1c65317f534fe68887309a7708441098b83192534de1338097018534ce2508bf49a57280c09889509a4b1b843768a009a3308a41094d158b0e1c0c3974d1186be0d5410a4d0d93be25fc04189049a13144c287836692830d5c4a0459186be164267dc0150bbe328262ec40d002a177c62e840f242214342c2855d08de1702673c40d19b71044667c3c5079231862c18c6099970ba40d74cc3845217643144caf8b1e483a656c2290421327e5c1824a9927004411380f31926327c0da4ca9864e0e4a652c525090d32861098211036206d464a83271941327e1938c9e9947084c1088ca186a2327e1328392993b15b40ae4c9b902e0e8a64ac1b505de06c2649c227002203cc17781b488f711ec3244c918aca1702647c4eb020532360f481ca991708941094c89864e084a642c32b00dd320e3b8881e98ff08bc03945918b221cca63dc2f501fd31e608580268073145401c4c77842a0ca41084c738b221cc2638c335042531ae0c7819100360b84405c80b03b531a63818b9a98cf03e4061479b82c203b404891030f35220e458888298c71c9434f4c618a0e22ea62dc7251405316617692150db21a943ae4c57860e084a62ac97b0dc225fa629c22f19de01d4624c32b229d10a621483db0b813106108834f187f0ba460c4c3d83920ba410a834f183f307c10a4c3386b203f42c7817a9857091410a4c258fee0a7260fc211183309ac1948392982314ac37b4c0589560e8a600c4870f2a21425fbc1c512830d3c10a4909843e0842473c18d030e06240c5818f0322239c00380cd01922fdc6a88d8d1aea329c67b8149121224c408580e302c233344a08d27007a0efc04e4bf78b760e240c6818703120e0c2da838d06f6062c0c78bff1802300c5fb8d4d1a4233240b0803d126224340a480d119e625b46198070980735bc49e8cc498032ffc0c68189031e30046b78d491a36329c6088cec98032ffc0c3818b031e2fdc6a68c051a4124f60c6818b1801239e0c681890322300c6538c1f127a308c4738c19031a062c36e8c011989308e67b86dd19d9239e0c681890322029c4738c1d0dba05246a44c1d8292354249ecc03031206346538c1f030e062c0c88c231aa233dc6ba8d27183a0524080809d1212239c00e83bf1279308e5ff8c218dba346a60fc189031a329c0c5819117ee354467b81491212042c60e4bf783120634653818b17fe2fdc600c00d180130760c88c19a30a3332608c149014e239a5fbc18903162fdc6728cbf1a2e0524085890897ef061c0c4816112622fdc65d8c07829233025fbc187031605844868bf7021633a2602c16102162432601c009031e35340c88d8d0712061c0c48383071a0dec0c58bff1a421b746b78161126224340a4810b19e6002c66446dd830e062c36e4c0183ce00ea5ffc18d030e2fca5fbc18d030e058405388ea97eb2fc41d24bf3848e026a5f8d0dd090d2fbe0e881bd236a1f4a5f4c65d09312f8e311862506662f762b5872097b311c4134864897af) (ReplayFast.packedGroup 6 0xe240d2838306f60e340088d4f0016330403f89851aaa021c0e88d5303ae06340c38a330316285c08780070d9232d447b8189144a05f40788a4f0aaa1d24586831d02a61efc1b9816d14911d260c4818d00fe28940c3812d1465021e0c681871466062c50b80e1148e0e0c1c4838d06f6353c51b891703fe070c04d8a41010e345a364c18d030e28cc0c58a17020229440718d4880ff001c0d28011001601fc3a4893d1982006c1c4818703120e340c58ab3159607fc36481c301fe2bc40708d488d9306240c38ab3031a026c3648ade927b0694005807f19821d2400d8383071200441c6837b1a9e26146aa8187127a2cd40ff8917031a061c0258a4997e6345a49ecd5507060e241c6837b1a9e04b448bc39511ce06340c48747234e42f42098a8f03311d260d2807f130a35540c5818914be061c533812d025e2a2c3a4839511ce063410580750826469a3a4c18b030e299c0c6809b14fa1b260408d16855f06342da843318a501fe0c5818700fe299c0c48a5f130a0694096818b030e299c0c48a5f0d92001c008800b0316061c533818914be2a4c157818b0312297c48b88e7149224f406a8748927b0e241c1838d031629fc155865104ee24f46b78cc514e62c9c1044a73831629cc0e881cb1ae924f60c58a87122e239c3a38769217a24f40e78b0d1992072c6c681d50562367c5728da6961b239c3a390bd031a06248d3819d08262a3e10b8074927b009c0cd8cc8855f062c48b88e719a2364c157893d149235e43a38769004e073c0e88daf03960ab48ea91329493062c0c48a5f030e040407f80f1151e035413b8a7e927b062c0c38a670312297c364c12f15150abe0c5818714ce06245498a5e80ff06940058011130a001c0c3818b00fe3344085801b1af2040436e8cd1021635e42dd8389031216d41c681ff159603445da407f800e0694008800b127a061c0c58a4900361b2406883a3102e42541578cc501fe0ab45ca807f161a424c66642af834a001c008800b127a292400d82af199a2e54586c18d030e012c5ce42af8d92001c0d28011001624f406780d10746207c3e8819d0642205c84a8a4904ba006c1708b9500fe012c658817d01661e2c1b982af212501fe0c68187046e01fc585c09b197d2b961c483830cae0a3c15585cf0d9a1812364c007034a00440058a4904ba006c170893d130a0e240c3818906f62acc5a38ae5198a2ea4071810d199a0b3c5ca8b0d03a61a3c355807d162202cc36491370f0d2b965a385bb030e06242da818b02022f7c13b8ae501a62f6c5854bdf830e06245598af7026e2e525d4c189030e2acc0c68b9500fa2e765f98cbe972b0e54473818d031200143a391a7103e42f420983a300ea034c10b819c968f06240c38ab3031603fc57880e1198929261ca893d11ce0e240c38189071a062c70a8e1115662b2c0ff8a49038603fc57880e10e8e01f466f8d1a952319441474a498312061c559818d01362b7c0408cbf0216308249ec389031a061c0c4838d03163324085801b1ade03fc49e8ab3159607fc0e1809b14922b7a49ec18b030e33240858d6f01fe006c1c4818d071a033c49e8b95168e07fc0e1809b17be29260408d20927b062c0c380ff07120e3436e827703fe2ea40978b34834b26141c4818d030e06241c1838d06f633f464d893d14662acc6858b3519d2033c70a8b47034a33ca49ecc9b130a33f41ca88e7071206340c48383071a0dec674893d025e28947068d0b197604dc0068c230e8d24f66748c9b031a062449e8a2514922a440678a4704ee290a49ecce91936261467e838907060e341bd8c0d1a1624f467b8b9d19fe38341568cbb037600343e98c239c2233ca49ecc9b1a1633a44c28cfd071206341c1838d06f6062c7058cbb127a010c6798e151846070c67f4e0b836e33a47058c9a9c23429c85e83a301a6066a685c18d0316073c00d80431975326e0c5818914be2e74548818b150e42bc00385ad0dba0b241e38ba5031a062c5ce8a91150e285c0c38a67181a29f40e18043130a33f45478ce909560354685801695232e74156913d000e062c0c382ad01fe33b47088b9d130a33f454881e7034a32ec674810b004e29fc3b580d519352a46003818b030e0ab407f8ced173a261467e839511ce0e240c68383071a0dec6798ce91c2a285c53390af01ce2a440788a8f01aa066c3e7875500fa2ffc6724e1581a2033c5504e11830e062c59a80e114e52e765ce8ce8981b06340c38e14973b06340c58c0d008632ec67b898519fa16ec1c485b506f6005c8488b9d215a29cc0ea8d070ba642c416786050d9a3842858d0ad215e30340c6818b0086261400b8cfd000e061c08080f1151e12ac06a8d0b9a160a9c53f40f18b7616d407850af8316061c5338a9382622a4a856cc0d031a062c0218cbb130a005c00385bb030e16d406880cf021633b408090ad00362ed65ed8bb4a15b16ec0c685b5149e290c15384cc973b06340c58b9d150e006c5235091930a33f400385bb030e16d40c582ad01fe33b4158810b1a1e195c14782a71c23133468584ab151d303667b80070712061c1c1838d031633a460682ad01fe33b41588d0f0cae0a3c0d2820116560aaa606c1cf031a061c0c58c0d142e299c7088e15846e020404d8ce49c23261467e838907060e341bd8e111976003467981bb0fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x30e43aa819f0f9e08240cb85f50ce6368a5fcc71908ca2fe211cc26108d608e28a5c189031a28ac57f825904c22b6430a8b20989f184c582485788ca015c4078837083d12c60c38189161a2ae43888131189e02ac2bb8737031a28c42a78a5d0cbe05f433a867716ae2d1427d80d105ba12c2388cab914ba2c3432f818d030e05f40c48a231562313c2bc80ab0e6e1c4433a867715fa2b8c2a484fb05ba034c258cd6b0a5614a46ac84b121be215c4298ce90f5a203c057811a8e23061c0c48ab1069a15e40c68a2314ba16ec1c4818b085a2c142a68711119e235c46e91930e521a3c36b85e115ea2c042fc85f722a62b2255ccb0d0cbe16ec1c4818d030e06240c581350276287452c8c4f01561bb42bb834115722b0c18c8713119e235c46e91930e521a3c36b85e115ea2afc2fc85f722a62aa255cc1870316062452c86750cee2ae45578b6f81a635aa590c18703122c840978b6e94a7061c0c485ad06f61cbc05585bb07121b5c706818d031617e42fb804322d2452c00d802114a545a60c38189159e04bc59d515b8d9a456a8b1c01b05c202e40a78812a2b716ec1c486d7031a292c0c58a8d0bf217dc5d591538086006c8a5cce30e4a3382366c5bf071a1b343244c4f8b5a0dec59a872e96472c8c6274745830e06243a2514186821ca289fc229041d309e8608b4d8f1e1d1a591c18703122c8a577c1870312309c5a6813115dd44be0c3818b000e0402895c619225d28fe0c68189147e015c56c512584520aaa890c441013943ce2208bbea19f0dec1c690cea1e31954270849ca1c70e241c1865705920a3459a8bfb0555437e219840e8cff03348e0867f0935437623580b696eb16b41bd87308dcf1cc416fc2df0dce1b845ba42df85be2d6a86cc6a30b95435e0c481870316296427a850115761a9c56050d38eaa48b2856c7ad0eca42b25b8c4e11bcd05ae0b5846b04c220441b9814d02a21e2c3d58b7f02c2045a0b5c26102d50566130850105ca0c940ac816b82d605a40b283730f161eac5b84159864a156c23582610a020b9440885a302ce058c3b28b7f02920562866c18716b606241a6834501561aa461350af8f561e2c27f90aea18b16ec0c382e105ba2cec5a5867b10bd42c62dd8389030e238c46d87290d1e1b5432f867521611a9e2d6837b0d4e1cca709c18703120cec1a08b4f0e4f1aa40554715830e062409786a90156063451a846b062e16ec0be8899239238545b987090cbe384c38a88d90e4e1d8a354c5ad06f61aa439950bb8b5a0dec85ac73321521cc2858c71516e542be00e8469215b046c0a480b8a153194c38548598cf62c62269c85b10b2134a848c18d030e28c41308b5c9f0f061c0c48b5f02622c0a216c187031210b252ec1870312062c52e813114c92dc65bf8149022d2c8e591812f16e13856097855b16e538360c38189031629ac0978a6096c3061c0c486ed0dc21d12582c18703121b7c216cb0516c106e621680130372103c59f83b89c170b9c1674def8a722e2c24a85651b4f375c2e04d7f81aa0e926afc3c507920f2c2678db49a9f37bc7b64d31a2423e1a697c2ab05191d4e3a9848699ff0e641ca8e5c996b0c0c1094c9b87320e548314c3f968e357a611c7b30281308617885110255303612381c881fb03f42c7817697bf030c8e580c497b70bcc33d86d8979709b40634bb5809600125d4c4bf098217025cec42b081d2e560c88004954f182c0268aa6968f0f1c23783c8966b192c3ae4b258ca61c32588c40f08da1042586c64d0e361c2a578c721065a0a8c8e04ae5801e0eda56fc86b0f952b2e2388648958b0f7c1e34aa7872e111c8544a938b2a1cba547c4a122712a2e124824307252a1e14882e7052529fe1a781b5187e46a253ec46d0cb22e0432c91ab1796126a539c4a3090d299e3c887cc94bf121c87b86f4902b0e5440a4a51973216142074a4f8c9a1c6c385870706be2a9a524c2bd148f0a841464a438732435a520c013087601c251bc3dd0ba2180a519c19d21e6424a1c7c4d1071d285e11b8b24930b00f40068200927b16d42df85ad0b7634bc028800b07e232fc1e7807e922f092c87f48f7809623da1c7c609071d23de0238ce48f73195c88d42af831a061c04e410f855e043c3a4c04b008e1b266728363831a061c22a809c855f0abc08741d799a2364c5f78dae821f043c027804b1a61043e0c6818701362ffc027810f008e3402087c389031a06241c6818b194e043c005803b007a0fa4100410f8b5a16d40878540834b061c0c580cb1589043e0c68189194e365c6d9823719aa07440de87d3217a0c3c0c68189194e084c10b810e82db06240c6822f00dd043e6d98cd52306365a078c18d030e026a043c5bb0b5a16fc2da8d2f094634d203fc5bb031a061c0c485b50316001c4c281a50022002c03f8a25142e28cc04380d1019e293c52184cd0cf61a040b680f1021d05b60c681871466062c50b8189144a0e241c1838d06f6040452880e31ade33146bc8e15039e07643028d7e810f063403f818b142e062451281a5001600444c2800707120e0c1c6837b198232d46aa8d4f0d9205b40788087149e155427d8363031a23dc0c38a330316285c0c48a2502fa04b448b8b0d05c2075c18e81170ece34721b1c36306ca1ee40a9416d831a061c5198189144a043e0988a52810f) (ReplayFast.packedGroup 6 0x52c706812f146a25cc0a9816b016a0d9417f833d1c262c8c280836f0e8a385440488d511ae236c3b38761083e046c8568119029211843a780b2883f052c0978187031a28d4706815302d602d41b282ff06de38543a2880911b242bc5b288d723260cf45a1833b169e006400d8b3b1bbe17842fd8af516410dbe0a58e0d025e054c0b580b5030e06241a080ab067a2d0c19d8b4f031a28d418b841f164211244c6861b0b5a0dec1b7444988d6015410d87ed0fd21e2c44b80b90c8a006400d85e11bbe2cea20fc5ad06f6183c1b7c731032f4474399416b831a061c0a5812f146a062439e873916422dcc309861516ce01d402b8cb282a706340c3814b025e28d42d6818906f60964130898d1642185485a818d030e052c0978a3504c22c840c48259131a185c5b380570c2a1d1438482df19de344a0a8c651055502d60c3814b025e0c5c706817d03120e0c2da80b50b32166c27a84fb0a0213fc5b68b6b16462d9435390c50156204c85886db16c219d439040b5830e052c0978e0d031202d416b82e505ba2d3c5918b4b0d5202ac0a687451c2a1c245b0880911b2233c46e81510af62db43558a530e2a2c820a8c18d030e052c0978a3502fa1d8c235872916421a3c529414d8b760e0c2da88990cee2c9439040b5831a061c0a5812f146a0c5c70685bb02fa06242df875922860dcc41d87ab215e2d940a980b502a2204470a8559029a1554537811b16d6184c00c83a716420fc42f0823882a3052c097818702a22d920acc5fb0c9105462cb807b030e052c097818d146a16b40c485bf06f611245b4845907e60efc5b6857b01561cc439986530e1644ac5b38057083d02d60be814b062e450c0a9881311b61d643b0818d030e04bc51a85ad03120dec0a880b50b2e015402b898d14de187c3a287170db61b9a0a9c18d030e052c0978a35062e0624232846b14de2c8430b898d00aa2e820a5c18d030e05f40c485bf071a062c5ad8a8d1496052c0a9819706de2c8c39d850102b22c345ba80ab069a05ac2338c4c82a31d64408876102a202d20acc18b151a0dbc59185010e76065c0a5818d1496061c5ad817d03120e0c2da875f189a0564130846b02d631441a6816702c60d241a287210156378c5f28aef0df2006400d801d175630e42fa8dde8ebf061c5ad85ad031216fc1c6837b0ebe0d3405586490f7b1cc439987bb8ca6446a3afc18b151a0dbc5918501032e054c0a5818d149605f42df838d08cf119c2cfc5e10c91130e2ad871888cf1cec45186cb18a2230430a881304b22f421b7c19702a6052c0c68a4b03162a342dd838902fa43341b78cb70db2178411c8c4d10de17dc5d58043003633721b7d0cd032e054c0a5818d1496062c546818716b605f40c48b0d16ea02ac39b836f189a09840b588130b3613ec46d8c470e3219d4628436f830e06245868b7522b602aa0cbc15302960634525818b151a061c5ad817d03120dbc16b82e505ba2bbc5918c0b0d5202ac2c081970cee19ec3a28c470ab613ec06887190302236402a80570ec62f44537846b0c2e31320cbc18b151a0b9459182d715de16ec5d8415383162a342dd865f02a60b5c1728aef17622c8a0a9c3830b6a197c0cb8c510e42062c54685bb02a6034462384cd098e08762eb807882a70634525815317a209640a5818b151a05f410e859f0b3614042338b230f7e43341b9421d870616d432f819718a21c840c68a4b02a62f4402a825903162a342dd8187031216fc33e8c39043a16742ac8555238e29bc623801900360e9c5d583f1098619642fa421d831a292c0c58a8d02a62f4433e8c3900aa096432f814b030e2d6c2dd817d08ce42e43dd87bf00361d9c5d5811710be058c591873b06e5065e3af8b230cc2311c3318c0b03162a341728197031a292c0a98bd100aa096432f814b0b760e241c185b5055613340c983a7043a30e485787ec8ebf197c0c68a4b02a62f4412c89c9189a1ce40a5818b151a16ec1c4817d0db2433443785f7175630e417090af06e5065e32f818d1496054c5e882591392313402a818b151a16ec1c48189188601d40cb8b230db221bc2fb8d0b1755065e0c68a4b08ca054c5e8805504b2197c2dd8389070616d433186611816311c15584cd03260e6c89841538cbe063452585bb07120e0c0a98745032e09741308bab189a21bc591866322f6302a0cbc1530e8a156c0c68a4b030e2d6c2d685bf1392313430b8c4308ca015c3af8761107602d420f807b0106065a3afc18d1496054c3a289c9189a185c621805703162a341c483830f7a1d7c8928c0a9393156c39c814b031a292c0c58a8d030e2d6c2dd838902fa06240ac846b16461b6486685e115ea227c45091930f16204c8b182d717562bbc42f86a9187202ac27f858110c9054e0a5818d1496062c54686150c3e313462180570ab227243de815317b6033c6054bdb87120e0c89249c9831a292c23585ad0b7e1d8441d8b7f083e01ec223819787e61164622414b830e2d6c096818d1496062c5468389070616d41c6836906d60c840a7831d02960c945e88c0b18a2185462689c90032006c00e8197175630e432f819f0e42082432d85f493930634525846b03162a342dd80b9238e1e2c27d8501113e311c59186450bc22f6a0cbcbd118160634525818b151a27244738389071a006400d801d1756)) (q (ReplayFast.packedGroup 6 0x1b642f0817d070605840b3815916021cf457a8239113e22843d587e7022a07840c9829705562b8a0acc18d031617dc0218cc502a713ac1e3411b831a06245118ac9003609740c38ab10af20e242dd86d90bc205f42da818b0f0e1e2c3b28823113e191458085f700862bdc65884ff07ae168c1cd8549099a2bf2030c3890b7602b438886d90bc204dc347818d030e06241c1818b0276287452c815315520b8412e801b00c22afc2fb80431566337427f846902b21f940f081df0326059405b87870ece046c14c82ab155d05960db818703120e341bd807b047a092c5564159831206340c38a1d08d2062c52c84ff100a0f52030c18703160624056813b14b2063450e801b04ba0b84499813d11ce05f439e846b15ea225444f88a111ba1e2c3f380b903c243bc85587910eea018486b80ab0dda4502030c7ab05c21d8c08d854b0a9243040ca8060816702b40a583890b761c4436c85e10166217c0ac88e7031a061c0be818914ba288c49d8ab116022bdc09c85790e7a11ac57a84ff003a227c402876307ae152c2a490e682b30e242dd80ad0e221b642f088e7031a061c0be8189031604f409d8a1d1266296455f8ab30e7a11ac57a84ff003a227c8c9880507ae001440f815310ca152c8e64153815a061c0c485770ae602ac3538aba8297061c0c48f8702762b0209bc0ad0b760e2438886d4816702b42dd8389031202cc581871110dd02ce05685bb0712061c0c4813b15822ae443740ad8b760e240c6818901662bfc51580ad04ba09845678b21026e2c8c43785f90d9a1b5a09bc0b3015a062457f818d14560984590813722961d1412c8ad90c2e2c542ab84650c220db41b88187157a062c530817d0a02052c08c80e102ca2bcc3b188d910f60dbc574414b816602b48a5874503120634515825915b22bfc1308b210c2e2c542ab836b0f4a46040a58716829b05840b491b3023104de0c4818d14560974567818b14c216fc1c6801d02b22c3a056c187031202cc55e818b14c206345158aff07120e0c1c680ad05ba01ec0b08083162e13d409b8369062a0c4c56c8ae9029a2c8c28081530232006400d801d159e2c3c0cf8209055619442fa4153831202cc05682dd00f6061c55e818d145602045708083162e13d457f813706262ba40a68b23062a2b6430a8b21015616640b48153067e1e8c3d488dd2326166c32285e522d104de0c38189016602b416e807b157a06345158083162e13d405587370b3205a40b08aff067e062c53085bb071205f409b8597164605ac4038d1d11ba1d9c39481190d1e13ec36a86751631165e28082e50ff113d62d685bf06f61cc422c841fa256103a09bc599031202cc0c38abd031a28ac16e808115c205a403d80ad15fe04dc19f818b14c2251c473838902fa0e3400c801b003a2b3c5878755083e2c8c39d82e5100e347446e913709ea166c2cb80aa8b3706241c6837b0e521a4c57981c3049516660c480b3030e2af457f8137128e239c2cc42dd831202cc57f8187157a04dc4a388e705ba166636d8b7501561bac3ab42dd831202cc57f8187157a04dc0c58a61031a28ac4a388e705ba006400d8acf0eaa1f3c2cc831506262b640cc8ae92186067c27c8d208b33062c0c480b314c202b40c68a2b05ba006c567801d161e107c59182e50e762bfc0c38abd11ce04dc4a3875500320cfc1c4817d071a347489b84f50aa6165e37c85f50aab2fec10445538cb61c3227ac18b031202cc5308acf161e107c59182e50a0222140c3894711ce0e0c2da87210cbe2dd436580ab08cf48b42f7441f831606240598a610b76217c58686770cea2ba45b78b1885bb02b40a9818901662bfc0c38abd067e063451585bb071205f405b878b05ba107c59186d502d622645868ae919720c4c1b9441f831206340598a2b02a602dc3c580ad15fe061c55e833f031629840be873b05ca378c1b980e1062a0c4c5798ad915d2186c1b7c27b0b950b760c4818d016628ac0a980b70f0623743c58aff030e2af419f818b14c21a3c16e8b231bc60384071816515e62c7c39486af01550b76056818901662bfc0c38abd067e05f40b582dd06e60c541898ad915d2186c0a686a10b950b760c480b315fe061c39e873719722c8405586f90c1e172a0b5c18b031202cc53082d705ba2bcc57486a9029902b60a9818901662bfc0c38abd026e0cfc0c68a2b0e8a05ac2cb85570aa629bc58c814b217602ac384836f08ce02dc3c1841f11ba02b2233c18b031229840c68a2b128e239c00e8b0f234e11261d38de0883f052c0c480b315fe1d1418c8739030e2af419f818b14c216ec1c4817d0f0a1e2c8c083730e260b9432f86d516450dbe85d8709030e06240b5814b01661d142a98b190aae29bc55e818d145616ec2d685bf0b6a01ec0b080831b0e2c5c22c81a5085613120b5c74502d6052e36d85ad06f6061c0c487450166052c57f416b831202cc57f83190e72054c0c38abd067e062c53085bb071205f438b88cf11b2236c46e881305ae0b9416e8af316462ba435480ab0b021ca43b1868f09f6216436a4153831202cc57f8187157a0cfc0c58a61031a28ac0be838d0b421674232846b08c229bc5908b170c2e184c3a28adb02a61c5c46d881305c20b945678b230bf22b2a0a9c5ad030e06241bd86db02971b8405ac731015502ce473818d030e) (q (ReplayFast.packedGroup 6 0x4541f888b9074e214c5ab80d1096502c60598b0d015a2974473818d030e0624511893b156204e405a801d15ee02c42a585490a3a2be48d3844915f902c6056818703122ac4473818d1446297405a813912761d5400e801b01662c345ba80ab069a15e432f806105ca140439d817d0162045445f88c10ec6204c232846b15f22c0430b861315b5045644282e50a02239c23386ca816306240c68a23015a297405a801d15ee006c5648187156202cc5868b7501560d342bc80610a021cec0be826104a602c45808add101a17ec8de8166816b061c0c480b3161a2dd405580ad156215e40c68a230cbe018452e82e50a021cec0be80b5022a2c0409b836b04b22b4c30b861515f22fe42164137831205f452e818d1446061c5588579022a2c041a6816508ca04dc6278af8822b09842358164816b0624056854d0a9610b457c861f042502ce0c68189015a04540988a23027229741c185b5016a15342a585490a3610b457e87210166006c0a68ac8816702b405a854d085a045409881890a962be42a48afd031a288c0598b01127604e403088e7030e05a403d808315f613d486980aa829b062457c893b031a288c473801d029a2bdc8d385f5074e19646e94169831a0624511846b04c216ec2da80b70f16227c57a85e3099a0e9c57b414d831a062451185bb0b7e006400e911715ed02d60c68189015a04540988a2301662c042358261127615e409c806114ba0b94280873b11ce05f40b4889b101a168c56485e1237a1d9405a814d02ce2b743168756829b053405b4167815a018452e82e507120e3400c82071bbe06dc57780e1056502d603080ad14ba14040c68189022a04c451180b3160211ac39d857902fa168c3b2889b0bc20b940b48ac904c2059c1a48345016e2b7457780191bbd02ce0c480ad022a04c42bc806114ba140439d85ad030e05f41bd816b032a2b2405985a310ca1d8c3b2883b11b20a5c56981e115f2184c0ef80b508590a5e0b5818907120e0c30a842d10f645ec57141e1831a062451185bb0b7e096402c80b90842006400e839b15ee17ec1f841df82d6062430b861315b61c5c21640b3815a04540988189032a2b240c68a2308d22bdc2fd80b2832b02b4098816b031a0624511857900c2297417285010e7616b40c3817d06f605a42328af90c2610b40ca80b58db61b7c05a4195826206240c68a2302fa29742bc816b02d2119457c8613085a185c56d801b04ba04dc38b816311aa1d9c08c416b831215342a5842d0c262be20b4c01b04ba05960a685a30eca02da09bc18d0312288c0be859d08ca2be430b861315b610b440988db0e2d045603080ad14ba0b942dd818d030e06242da8a3115620454599801b026e02ac0b4816508ca11ac5a98b5d0c2e184c4c68709064201546898881087613345ab4137830e0454599818d1462018405685ad06f604dc232846b16a62d7439987310c2642a209bca5d030e0634518801b04ba0624558854f05ca140439d817d070616d485688db1142168c2918809085a1c8437c813716ba446c05941378bca2bd208ac187031a28c40c485bf071a04548488259131a185c5a9846502d204dc3244115815a061c0c48ab10a9e0634518806114ba0b94280873b02fa0454055857702b22d440a5816502d21194235846116a62d745aa86170c262f644c6842d16820c8438b834b240d05a60568187031202ac0b285771562153c0308a5d0a021cec0be83830b6a1d8c46c8809085a154c3904165870616d436d87211609052e0c3818d146205f42f085fb0295056600e8469023742b42d14115815a061c0c48ab10a9e018452e82e50a021cec08a81370235052e44d8b5c826f16b41bd87bc8237061c0c48ab1031a28c42df838d023619245ae411b8b5a0e240be838d06f611ac2d190ad0e661cc400c86530aa904560c380ad0b5a0dec290851f0ae62d64399873116e21ab420f870a816716fc1c6864880c302b42dd8389031a061c0be818903160184098854f026a28c45328b5f022a046c42f86d910de2d442f080b316ba424427f873d15ea227c857876305ae15dc3938aee8237045405680610262061c09a8b5f0b7e0e3408d90910bf2192208dc65f00c202b409a8131030e2d7c258842d064a153c38c88d72326233c46e8189161a2dd40558b050aee04540c68a310b760e2408d83650e521a3c36b85e10bf202cc3228b5c8237197c03080ad026a04c40c38b5f096210b4192854f0e32236c46c8189161a2dd40558737022a05f4409811b068e2bba08dc187031629940c68a310b7642bc5a885fd18b1045605680610262061c09a8b5f031629940c68a310a9e0624599801b022a197c5868b75096202ac2168b05064a1c6446a876710fe2d5c33d8b45019e35aa08ac0ad00c204d40c58187026229940c68a31003609745af85bb0712062436a86d90166045405c805500ae26345a9861f223610b435086a50d46194c16f837d020a361a08ac187031a28c41c485bb0db202cc2f0818b14ca006c12e85b50f0e1e2c3b38823113e21fc3228b5716ba17dc5a884ff21c902ce235846916ba17dc5a84061815a16ec1c4818d0312052c38881370db202cc0308a5d1446045408d846b08d22c042fb8af6823706340c48a231592006c12e811b016d04560c6818914462b2400d825d05c2061c55883890b76) (ReplayFast.packedGroup 6 0x1d5a352cf2f09423caa2d0c6170c2a17e438b85a10956182439345a18b421a9238bc18f093e0e5438b90bf11620b7426784e109c63d9c79082b118c61c9e2d08f688e2f063c24f8395095642fc45882dd099e13842718f131e060ac463185a11e291a963048f148cd3063c61687d10e2d185e30b8f2e8ca71b743d186530c16182437c8f568ca71b743d187650ca61c9c7a946538dba1e8c3b286a5072a063c616875b0cd2194c07c46698dba1e8c3b286a5072a063c2e3881d0b9a0e8c1e583c709c2138c7b186691e3d1c5e0e891830dce1df2352c18f072a3cf479b860b0b9a3cec2e3881d0d4a138438b8f3e8f5b03341474765872a3c9479481910c1630b40c883950e291b7636e81910f461eb43de8f5b1e9e182c3b247bd8f7a182c30487131ead1ef60c886a88f5b06441ca8f2b1e520fe630585c7185a207443983a507f22f323c2c299072a42fc2e38c2d10e220743e8866d07461e143e447ab8f9e1f223d4c3e509b60f1a3d2c7cf03351d961ca90bf0b8e30b4438881d0fa20e8c3b2866d03361e162f487848f47173490d844d21be10cc677822f01f22cc45c1824b0c4e38241c080b48f0f03e484a86528f0b17347ac476585323c3236ecf251e721b743b247838d7619b23b2cf370ec3182c0c786a88dbb3ce43b086dc8ec715742b2840e8ec318247a08cef045e03e41868e090ebf09a4125475183a61c223a2c4d10e2a214445e4727831e0e543a08c2d0c1a1be47b44669831e0e5415887270b9a1d0440f8887115230b41d2860d08261d140e986bd037e17b433487d30c821c3c85e8bae8e8b1be47b24741831e1c52393c2b10b9a3d440e98709037e133c3ed881d0d491c5e35e818f072a172485f85c71162207435284cf019a2ff41474715809e0012389c30f19dd1c4614c8a8e8e130ac40df91ed19791bfe69e84ab1a2d17e62fc85991eb517e625085f88df30c3c0f046ed8016427a375c1d1230606f4373c21709f91b760c7859e8d530e542e3881d0d521a92366c4411be51b2e29c8b8b14fa104230ac6151e791ab62ae85c08d53133c2b946a78faa1212352c3a30d470f2c1e346a187d20f1a33fc527009e1d42265c8330809132626585af099119f611b80f88cf7066c33285f08ceb0fdc1fd87528ca708dc11d46458a4a1834521461789563c1230ac4ab1e0d183e1158c568bfb10c42e045f989563c322fbc0cd1e1a12ac7ad45f58a160f022f1c5a70a7d16ce2068411082614645fa45a390a237622d0c53921bd167e52188150b3b1464209840e8b370374864814716f1166625084a31e21165e4c785b28af31cdc53d4573873244d2036c60900d9156e1ca91a68aab013c8854553830a31aa0efc5d903bd1536009893c8a8b197457845438bba29fa291c351192510a61ec84288a43063c3aa44ff89fe19f20c0c3250301147e1ca8c9682b311b40ac451d8856294228dc24517ed13d65e58bb8896730f40e644b184822422234c00b116d119e2ed91b088cb11745e341658bae0592102c65d104d080e1028387040511860038dbe8893032c3a0442d8ca22922210c5831749107e06486dc87af013c5e043d58ca22ef21bec55b1011046e064811a81630d5405840fd86b203f21b8c5d91bf50d861b08a9286df0d846ed436d8a26217a1b5c2f9158d0da62848bac86cb11fc5cb42df8bae2e1216ec0cd17d10a5e17c8b8e84c30d5468a42398cba428a0f1c5df2421078632e91c080d315a403441df845206bc0da8007001a08446ef828e832b0f3c1d1417d839607340f281e3195105ae18182a3051905a617a812682cf11cc061416588562a920acc5b10b6e11bc1dc83b70bb6131a0a6c3031515052e064828e827b15142d28542826f1294521411b8cae0b2c14741158ca21a2205ac5610e4102ce19686ff0e4102c638180ad8b0e1cc2030c5ad030e06241bd8061015642d40c3818900c202ac5ba86f90b96186c109406180c202b40588135030e062c0c4813b14b20b94280818d143a1cec0be86ed0aee0d040598ac30a9a0c6438b88d911b61d8c409846508d6096455a8abf0c2e2632059c0b1068202b42bb86ed00c204d40c3818b031204ec52c82e5031a287439d817d0166152c55a86130c3e2afc4c68261062a08e440985e311c62acc394862f0d222adc1df8aba816702b40588135027602d41a085770dda01840c3818b03122964280813d0e7605f40598ab3101a237439486911576061c0c4893311ce0efc55b86350ead02d60c4818d030e2874232846b156a184c55f40b381620d0405685770dda1c8c0308135030e062c0c4813b14b20b94280818d143a1cec2dd85ad02fa0e0c00e8469101a168c46e87ad0e520464347869101be2aec276865d0e1a19fa058c0610e7602b40c6818702fa062452e850105ca02cc32f8b0d016204c42a78a3116ea02ac2bb80b5003a11a40ac81150ec60dac12c88d90e32263430a842c816b02b40c381890166175458680b102622dd40558577031a28c42a7806114ba140439d817d016a215c295852722de380a05ac0ad016204c40c3818901662c345ba80ab0aee04cc2a7865f00c2297417285010e7616fc1c68b53016a0454309842d0b3e228a08ac187031a28c40be8b5d212211ac08d40b5830e2d4c5a88965031a28c4280873b11ce16ec2df801900362ccc3aa91a70296)))) (q (q (ReplayFast.packedGroup 6 0x50410a851915dd2d7e0a484ab127d2d768038aa91e552d6e2ea85d9204d2cee2ea8b3a96b303247ba4b5789561f9a5aac5d50b9a3bda5a9c5d51f5d2d4606680c91d612d3e2c98176957b175c55e4b4d8bae173476e4b4b8c12413a5a2c5d71db529ee2ea8a7a96873c345548f8e968317347774b3b9eb62aa48254b338baa17348444b25964a177c2ed8fc6964b3f042ee8fde964717647e04b218baa3f7a58fc4a5162d2c660e7821703960a0c1094ab3894612845594b17808e063c14c8c26960b2c0c5824b15831e2ac2587c04700092c160a48ae696070554580c32b18e11e0e434878295ff175c75e4afd9e5e2aa48054afb9d062aa475d4af9894612847514af7a1ce0014209885123be103a57ac5d71d592bce2e68ed095e3011c3aa4aef88222ba611b84410e9d2b2e565804b02c21104855909d08221ecc10b851904260bec0a24ae3847a1d3a563c5cd2436437c1178cef01f216145ec8ac71c1214fa570c0c91fb52b7643385f095b7001c2e684332436225e1178cef01f22f6444b4ad98826166a569d0e721de1f3c20987910b352b2e0258aca95a348a40cd4acba13a1b9c3a74ac980961d5a563c0070862103c2b180769587146463a866e958304d406e4abf8eaa2aea55ec5d50b9a41aa55dc1d30f9e1f6c55cc1990dce08ea55bc2c9227a1f2255ac0bb00752ace0648f78956303247b64aaf8212029401e4aad8212036a554cbff1527091c546ccdf181a310427c4a7f839e00ea53ec1c9039a0ba41044a7b8bae419233dc1d90cf52036250880c94df0e6c6984a65807a00ec1e581cf237d2976624821294a70a642528a488f4b14843d24a51a1fa1f22525c10b053212940ec8a4981b6299c3e44a35969a036a518c7d10f91288e2858124807f02ec003803e939317347d64753842e11a6187821282d3149c0278752807f11a40b4803e812f001c1178cef01f20c0c04b856c933b0a6425580db131f36241d2498d917e1f224a3c1d303b2394a49ec2c919bd1e8e0ec810b079e065464180268b37001c14c859a8c1f175c809442d8c1e0c3c87f842d15151e1e05d90b70e8302741ae81768c2f128c2d944838a4e1c5442884828c2b08ac65a456d80de01cc2b6914e87f30fe430b8614887b10f42e046dd8b0a484a30bce05113e0aaa30ac3f9052a0e543d186dd0c2e18543c3818f0b9a3d443a088238c1630b236ec3f90dba1e8c06682951046251c8c5893c92cb138c1e3493d831e17341ca893c928f063c2e68295072a3cf479d87a30fce251c79b48238dba03342e68f251e5a1e8c7948823231638a236ec5f90db91fe629387f8927b24f4550819b217a31f43058f51079e38ba4a3cc7d0c1a1c4c7a0482383220e544118194927b074c0e88e3092772b4433648e3882210342c1855f0a7d237600383e90081236e17986d891af0f3c0ec8aa091ab06240c6806e919f126c24e88c18a0a133245fc76f0f9d22e620685850a7d22de3f38c7c91470b240e348a184fa3814109832f05551fe63fc8486913f0cbc644457982fe15e23c3c1d303361e1c3e5489985560c3c44ac2e7047117de1ab80348927428403b43f987f21bfc2fc8493073622642cc85f689271734219921b21be14bc2268453112a17040038493078e0f9c5be914f06720cd41c085fd9b42189a2d0c4e708b1109e21385fc8a9b114c6e343f98b4215341fc489b869e226a440c5c91101226e1a881cc8a9b17341178cef1706153244cc5cd01f23664677822f0012002c44d88990b6e169c22c8d9c913716c46de8d9c913317243c284dd0b9a225426684370936189c43fc70110fd225e31380770ca70cb46bb454d8b92033414782b90012153432948958b9200242a685c1110313546eb84988a9b153469c487f865a1c8243dc1d91b5121ce2088b11179121be15f8c7b0395217e2d285a7099921662d885b70999215e0f681ca90a7207c1d1482785d6049a3c2c499093a1574266471786be1cc2329c3030ca609041c946538606084411083928b3f033438b43f98b42194c1fc8f5b031e3c343c285cd0b3e182c7a7459fa436113430488571ebd0fe63298827031e0e542cf83f91ea5167e2e68d3d031e437c2cf86091ed212cc1178cef0e02214a42bc22f19de2cc470448278ca60e6c264882690a710cc6cc8626904f063c1ca85c90b9a214c4138857103e206c40e87d121aa21c42e3819b090a121c337866d039e133c28c870f0dc607240e583c917b20b2460a85910bca1c147b248278532217c26783c7104e216242fc18f0532217c2b94853831e0e54219921b21be14644ce85c710be0a644298a7290bf18243898f1490b3121c1e58db090a7214c4234857874a0e8c20983cb078e0f142678853108e1212429d0bd10d2066c0ce866f039e085c38781c917b2189a413c5271e15208e40e88118c16171a406cbf10745202617d8cee8ff3211c3f3d0bd214e21a40cd83a30bd219b23eac81d109e1d961d2859d090d1c9e29384048ca70e6c26486531e523cac677860b0d520c3c09e852713c51c5e164828e8ca7348425982410b9a368421990df045e33bc3138cb51c1202d22f9c5f30d6916861ca86530b42185c0c787271ea6182c38b472789561c9c3b247bf84ce092a3b2c4ab031e0e543b28c2c8f7b0e540c787168ecb063c38a8f0a8e4f182c7854717809e) (q (ReplayFast.packedGroup 6 0x1ad244bc4a31abe110454f4857857e215a2d9c5d51e4110de2c8870687f3128c61c4147819a051c2d983f90bb23e121fcc3f90322051c2d98007072a176421b871516b6207c25583a507461734209841907963b0444b83c4886f366c0c8901d15c610da4cec8db0d69263e1e7855a82df0f2c0b7471180ae2b9a21ec237055a073221bd01d187a3caa1fcc1470b6610f41fc898f028e16cc21b80df15522f4432f839b0992051c2d985d9072a3e146cd84ab0966058411b896d0e21263e1fc839b0cbe13242ec81470b663e146cd8b5d203a12ac6588ce6887b176480344378bb22d721fcc5b316b6051e1fc8ad30b662924066804f031e0e5400387550e8e1f3c3c78437053212ac86487c92182439c06e85cd042e074c209814700ee3bba21bcabb13910ff621b843c87f32b4c2d983fd149203340c78193072a2d0c14c84ab009e263c1fc8aa91d9e267451a8e5287f3197c06683f895a7292402785b307fa03340c7839515a61d5455d8b3295a7033459d4acb85322a4e255898e94df1d545694a35821628d2524c5b3019a0ff45378acb09560a6432f8193072a2a4c58b8ad91e9e3b944ce8a491cc52b6632f8c3d07f30fe47454a93819a2a4c1cd80cd099229bc61e8f3911422b6c5828e8a959716cc1fe80cd163d2a4e7a78de7152640fa53fc5d51de10ff60c7839500961d543e7874b02c203342d98a7f15960ff410b90c90332073c2e68bc91f5a2aec7c74acb94fe063c1ca804b0e8e1e3c3aa87cf019a16cc5748acb09562c5c8738ad91dc92ba60c7839500961d545748abb019a16cc4e44ae994fe063c1ca804b0eaa1f3c3a58161019a16cc5748acb0f9240fc0e78bc895d33e3c7d18d5d15d129fe0c7839500961d543e7874b02c203342d98a7f07fa2ccc10b8abb0332073c5e48b6a94ff03342d98a7f15962dd253fc0cd0b662d4a4cec007017626742098c7e931f10644c7499d89560a64003899d0a3e042453f4ae399ce11045714a4983a2042c52448b789560a640c78395116d311e08580da95df0f3c63c4acb8096063c1ca8acb18ea03545774bdb8baa17347b04bd1830e05cc12284b287fb063c025839521de1ed40b0821304220bec11b81450e9e0fd41fe8c449793072c0e482ad188d1d363a686ee9743115c22885c0972f115c1e44ae995d2339a597c3c9168e17245cb44a7903a42cc59783a0879b0f3425383a2972f114c6f74b6b8baa412a58fc5d520ee30f47ad4a6f9f4630f478645b38b6629bc25085ff108e429c1d183cb15fb182c2aa4a6f963e29bc2ea85d90b660e6c1ca900b032234c40b44afb812e357a55cc527157129be58f85d50bb216cc5378afd094217fc42390a7036e0e9420c8afb15520fe257eca6f163e06dc2ea85d915f929be2ea85b309020e6c1ca8a6f099205a462c8d5e94df17542ec8b1f14dd2d961ca8c56963f16cc0278b1e9573182c55c4b1f831e16cc1ca852110212ae6408884f23c62efa54fc5270b7a443453947d5831e2a7a388c4470e9d16ce2ec839517a216cc3888b971e5212846af8c391552025c8028ebf03222c3a388cbd10b661c446358c390eb61f443ca8d5f0b9a17541ca8aa9012e1f5455c86a5174231c47664ab996ca2c7c77347d596d22dac8218c2715751c4678585d509463d4c61c82990f2a43041fc8e888d4b074c55c45b389020e5461e87111a4217543528f2f0b6630e4226845317ca3c145638b031d062d7c587471189022f240c78c3d072a1f5461c87950baa17345638bdb1952229c3e7818f072a001455d804718a21c4455b4ca9961e3a3a5edcc3d17b63d847468c71853243025e4c4a30baa2f222cdc4330b352f46240839b17a232a45cb865f0942357c2648c5918e132a6654818f18e132a65e88c6b8942128c5b54bd198d612041cd8bd1195216cc658cc5918e932a61cd85d51a6131ae0c78c75031e12041ca84a1094617545638b6f1aca3a8c673804508821d543a78abb046e31aa2dcc6090b71325e14c87e69927011c7444c8588d2321487f4c8988d243fc7a88c85842e08dc3744ab78cbe0fe457d8e91156e3a1262cc0df00f6058462c896c98f705844b64c75872a012c0b090ef21ce1ed4209840f081a14642208145142e1d3a638c395176a30e25edcd6117b52f2624084a10bf235945e44c6b89663e4a62cc59302e92afe0258abe98af001461c4c5187f239fa627c39521cd31363da8144988f08dc5bd4c45809a474a621c84f1165310626c83e7078d30f622a836319cd2ba657484b29873214440f8bfe984f128c605c81d109e2ffe8ec83a297fb03942424bf989a215ca5fbc13909112fc635a835b18e52fa62048cce97cb1d8c6d34bdb97923c3a5e8c7631bae13125e4cda508aa336a570c0cd15c12f1e0648f70978303347cd4727809e1c9a3a0c0cd0e812d660668b58977b128c5b74bb9894a121a5d8c35302ed2eb60648fd890cb175c2ec9010907720ec4324bab8baa40e25d2c5d70b9a3e725d0cf8d15523c2a5cbc5d90baa40825c7c5d90baa17348154b85894215ca5bcc5d50b9a3fda5bac5d520ed2dce2ea85cd20a12dc6642856c96df17542e68fb496db17547f44b6b8baa3e9a5b4c5cd0baa41f25b2c5cd1f4917fe25085fe931f263c8604aff8bb22bfa5b0c0c91fdd1d060648fc4813f1d0404f4aef82c243bc0ad87b505f6) (ReplayFast.packedGroup 6 0x14242764b5983e2072a059c22904261894311842f01652c7e22a88e3163d2d4e25184a11f4d2c7e22a83c8962b06440c780c91f7d2c3e114846894cf299c8604ae98e1e2b8a3b2c851103e12843b24ae3842e18a2564c5050d692afe3058f568e33460438c4ab3872a2c3a44bc89719de437c2b080b2912f08bc66e474589462a7a378c53f081d04d624081348d5322cc34f45f9a12a42f435245b396a61d521fbc7250de1051e251839510a2207c6168a7307ee0e9209ac0970736367406490e10b66128c2fc81350b9630f45648cb308a6194414484410992084c10a8217046e04ec1ca83f90fa230f40a390c90d521d3c7b385b91ed11aa67fe85b91ffd051e61e81470e9e3cc42dc8f32828f3f242dc8fca826b16cc04b90e1027a172c1448cef16060e6c32884c90946051c4e2893f026a278a0a3c0c9012e43842d985f90b9619441448213042e1d141fc87d115d2110410a823709460e543a78147112e43247a986a91ed1225e7998f290d53013c6c441478192025c87085b30bf236742e586510512084c10b874507f21d6c3e88215046e0e5455486a9028e432465c8ccf22ba410a0a3cd9d0b66032404b90e10bf2172c32882891552084c10b874507f21d6c10a823709460e540a3915d02d231d23a2c3f90fa21d148648fff112e3fa23a2cfcb112e3f0a2fcc097045211842e545b3812e43841cd83950b96194414484c9042608a455985b3187a2d64564818f1a62316478245b3812e172c144821304521944870839b0b661714000818f1f1234c45c48f828b672b8c04b90e1027a2acc6ce85cb0512085411b8cef1606194406483950b662f4412287450e5a12840558d5f08821d3c78987251e2916ce5718ab3012e172c1448215046e33bc32883950bf2357c220874f1e1616cc78845f9812e438425085f915f23e9c7de8f930832183455f4ae3812e172c144821304522aa45718191031e3dfa571cd9d012e43842e58289042a0924396813d156633bc5818651072a1d142508d5f013202ac2d98fa90e4a2daa2d9c4a10b651d167d387451f752ace6ce80970b960a2410a8237042608a432890e1072a2c7c5718ab3162a357c22085b8912f183444b4d9d812e321a6c4c60d1711361e29385bc8927437c219823509260dc26b9c271018935962c6872a9a77149c428883323c616f268ac47d07e1342e255913899bb10cc3144af1872a2bc25a9c4d10f3e213c5a94ccf999e18248434c658c12319266dc71f0c41333e8a6908295ef182457b4cb98c1622f2558c71b15622c32415c82b102d32de38d868a99672f540ba845307912dee0b08b7a9963042c07548bd8b8e213c45e4c578a7a018245ec8bd0a4e013c62b4ca98c124092650c609211d1c9e29391a10e4d320e0258e8e98eb36cc628900498e3103c030842f0b812e265c48d5e97ff12845ff4c6b8f66050a62bc4cf21e60f22628c00704523282626c4a114852036294880c988b08a40da4c278c123e5a5fbd0d51bb12fc62939046979318243058fec9713149422091a296eb03247f947338e661c125b6c0c91fa12dae8708faa96cb1d6c3e886a496c316343984b5d971208325adc4a30ec92ad60038ab496b3172c8708c3d0cae0a245648215088208dc3a78f150b723c4a5a9cbf723352bee025816115f643ba5a8c1d317112d0e0258161189a43ba59dcbf10d611a9e8ae84d10d4d2c7e0648f7a960b03247e7413b92da271409d812f13c636e449f4afb8f3a03b257bd0bf1162318a574c4a31abd2b8e0648f7c95b70f3c0ea8195190631e2544c4d115112b662508a889593238c1e446a989461aa2563c52b080903ee07d81ca957f06446224ab99c0a0e4a0f4d1e903d206cc6b981b0956f381401a4ab18e0a29be1aa87328ff334ec11388d48f2b1a2c341876185e62e9a3a0c19115910a1e1438461044a05f22ffc7630929051e38a9022812f025c0a380c916b217fc7b98c3d1e06012c2ea8ab3156117fe0a3809716b2175455987610e8116ce1ca8168812f03243a0818f028e16cc04b8b7909562d942e68a488b6703340a3804f008e012c2d984a30bfe30f45638e808bff051c06685b31e362bec75745b3946a2b1c758409794de128c558809714de03343a0818f0326051c1cd8395157e16cc2ea84c911422ae425185e10e82051c6bd8b6d09660a6456c8d99182a309c2f288a70cd916ce2518fcf0baa17fc7e9409794de128c3a08193028e025c0db85b3187a1754790829907f2309c3ca87d1114e43045478ab68b67025c53784a30e82051c55485b31e3617fe14c87f8812f29bc2518741028e16cc14c8ad907f2357c3f381d30f2a211c78c90c10bfe30f404b8eae8b67051c56d8c3d0b652b6e3a0818f028e0e542ea8ab91fd12b663a08ad38f921f441fc4a6f819a1d040c9814707360e542ea84c91fe212ac14c8a6f146a30f478e874d1fa2175456388a1160a2d42537c0cd028e1d042ea8ff1159629ba558c741031e2a7e1ca8af68e9b063c0e9874c94df3ac4255818f072a29ba3a0c1470e8217645584741819217640a38741094617547e38d5f08822b4c0278527153e17fc306884b1f9620b4187840119de10647544ad3828e17543a0848109463f1c1cd84c91f8630f478b804b158e3aa45818b5f16c91d062ec8740949303345b04a35819a3f924e4c5c909d6))) (q (ReplayFast.packedGroup 6 0x5fc0c8873706de26cc1698d1d0ffa0584159436f938e0dbc4b847c7938e239c1458e0507260dbe198812f1289097601980b911ce079c12e82e38516381444f839284bb00cc04280b911ce0c0c874920f1ab60e4c8d285a90b26280c3248e0d13b5096e01980850172092a0f3c0c902e506860c7819105760af47df84d1201902a62b78720806702140c7819106ea0c241ae8357048a0d7c4e389711e4a280c0b0812f1f7e251446189d11a4a403a014c085031e064401488fb04b2265401981a1048a3c94054822f1d75068601488fb04ba26240428259132a082c0198065138e02e4473818f0322218c1c98335045625140d0828b03863c940548eba834303240b98185825e25c2032c18f06ee0dfc17a82ef05d224844d9828b019205cc4b88d4f019e034c4a289e30ad2453a019c02911f6096411489948053021405c88e7032206144fd825b04be26544c48029044a067c0d082271366030c05f85b10b5200cc84f81f703ce24840ba839302ba25c41ab8945137a033c0708f6e8053021410580b911ce063c01481c3048a08e443189b305160a34064865102e625c46a78065006607b44908393019e0cd44a24065817e031403285b10b6e251426380d513c500a605c818f032200a405f81ff2186019417a89b3128a24840678f7e8053063c0c88f25010a00a484f8fbf02c225c41ae8172830b02e423f80c319de295c05c847f0186002c84f808511ce063c0c883030612082c8748393132a25c412b898900660ba40f681f7124226f40708fbe810b2684042825504a627ec1b788fa810b26843e380b911ce063c0c882e311f602144b88081047e1fc43f087fd030a0c0c184839305a2272c4de82e905d62624490801b03b5272e168819105660ad407380e10d1e27bc49082f913fa1a4c501858d14dd0ade2b780f902b906164d081910f8e0b8c47d808512e2020411f87ef030a02e447389c7025e251410789d114021ce418c880705a20adc1c9420f866a083a15bc9a10f8e02144b8819105c623ec040823f138e04bc4a287f10ffa1fbc0c28375139626f415b89c713a2280439c8319100e0b6416b89fd052e24824e8c56f19de05724e5c9a105c623ec04289710102063c0c882c1227e3c92042c9a105c623ec0428214856f26f40c880df01920acc15b829305b20b5c347865113fa248428b86d4810b1f1c05c88e703220c0c18490e9072605e406f82d10576164c4de89db056602143ff87f3047d1f1e1a583491406356c4b8436f81720dba171c0b921fe268417189fb06df11fc63342e38c6218cc50189db1a2231ca05cc2e311f609d44fd80b913420de431886331406276c87f8c7285c702e44d08381049a0644171898904d609cc4ca89fb0f8e25c40408349047e1fd43c58b7f00a2015402c8945193a2742171c37905c6272c0bd836f1c22280a4e5c1cf017226840c7819112e202044e581c91e491fa600d87e91241272e05c89a1032209344b88081069208fc3f781850702087c4ca84b11a52272c4de82d51aee201a4e5c995017226840c8824d12e202041a4823f0fde061469489cb04ee26cc18d8e1385b6201a4e5c0b904190b8e0e780b913420e04126818f0322272c7098f25043e26543e389711a520b8a709c0b9134202043e3897093970b1c0e242e39aee0b8a3e3c0b913420de46ad81791406164c31c89da85c7037c0c2819101020d2411f87df0fea1fbc49087c7100e05c416a857d137a03dc4f740b986f2098c05c82e3140611a439847c1a01a1c94807431582aa2512171c3790172098c13388fb04ca262413489fb0e7a05e44b8834d132a1f0406f82e3124203842a989bd06360c5470989b285c7098c13388fb04ca262413489fb0e7a06144ca8387070209346bb87e910160b8c14b89fc9017063c0c8880a8fd3006400f911113951f062c0834d11f606144ca8381049a063c0c88d770fd226cc16d88070eb21f043f187eb02e2076c05382188fd30e044ca824d11f60d343ef89211aee0e1c3f48945229e05542d7856d001604aa3f4c34d030a063c02a82190fd2450c16a812f137a384e13b89c69aef0c8c19087ed940235dc4a247df831e064400d82e10aa6076c18d83150fbe26cc4e391bd04ee0acc4de40b98b4e169413388fb04d227ec23582651312098c1208387070202e48a788fb031e0644653806f0016384c72240b98b4e16944ca8989070e0e04126818f02ba251402a832104321fb43c580b90032384e00d812b124138462c989db0c7226841348e0d8c5e27ea704c2750185150e2a182909bf71da40e88e11004d37be327849a9bc7144c3684ddf89b604ac07f4ddb8c4a188419b85670e41371e207849b093a15946dfc50510e536e62ae85050b061702630cc61077536c602484190809368e17382ed0d0931861de8c61093536762c5845899230eec1dc8505192136262948b429ac71f6c0e04d5f8b9e45ca254c57f0951208e1cb882290230e5c4084715872e1c522a9c25d0aa5225e2e48896979b06445e641818e720602628c5d918a1167e32a859e918f003c46344678c9e119a2fac5150be934c60148a7c99bb19343ae4ccf8b06358a65cc71b0e0931b663681949967187c2074c7583a648aa62cc71b0d051fe600887f897a30fa43024b8989463e320f4c5d303d12dae2e68df30d420fa40f8858b0c0a) (q (ReplayFast.packedGroup 6 0xa440f09007026a400c7bf8b15017200cc47389890246021454582eb1242042c4268e44810b01940c78191066a0212091c18513660b6c0c78065032205541488f7f162a03244e383131b1e362c019899508d2095c807814b05fe403440582bd0032042c0918920830b02e401988e705ce00d410940b9938e00a40c7819100ca363c6c5803300f6239c4d090ff041a0cf40a5900d05960af405c898904a208fc3fa87ef0f1606144d9832f072609b413788fb13f61fa486e41858626384a05cc03300ca06440c790ff0296403415e820d11ce09ac1c98f7f041e0216115894502923aea032c029048e085401982c10572239c1818393005224f412390ff0e5a280c4d082c70c7218c44ed89fb04ea2d3c5f94033810a073404290ff0066063c0c880650cae08548068309029501960198065010a43fc1468309029602e20b5c65d0f59052e3478191031e403c3968c5a817326f404289a1068601944d982d3006600a403d818f0322403415a86570ffe0a3c3f980cd047e401c126825504a604d44fd88fb200611fc8a88648810b26f403289b305a600cc014818f0322091c12482431b16363c0aa814b051e0a347df80cd05f60c3c042820b200e403c4ca81350636400c1c782b522a246f480488070c8609644fd80b911f505560c781910cae196c4e88093a01a316c8074065806626f4014818f032205541238d8b1b1e01944e382390676401c0b582ef012626220b5c1550052239c054c89f1515024e0c781910052091c6c7829505e20a84490900b1efe129455584870632211c2a9878f11f60374049818480cb00a44738303061e02140a6820b05a20bc415082ef132a24844c4806504ae46f4403832306422804054894482ab00cc014815505de239c10a8309183d05564de89a1068601ec0c781911312094416a823f0fe21f843fe81db056607140b582f102a905ae06f8019031e064409181559efe042c4904033937a00a403d88e7031e064401982a3053e0a9c54589a121fe0d0c0aa823f0fe21f843fe816b13120b540ed81dd05660ad400c85e101be1a3c09186d3124227f407082d883ef0a744b8416b8052239c151829f1516067c108415584a2093c4c4819f132900ce4de802900f6239c0b58033061202140fb892105361fc40aa89a11516082c17a830082ab239c0c8823f02aa09341c9429b83ee24844de8033010a0c3c4d982d303221ff415a868f05360be44e589fd05b325c4349829d86c2280a14dc9bd006602140c889b305a61ff415980df03ee2484184816b11ce0e4c10f830103e6048a0fbc9bd0066021418489b305a605ac014807b11ce06440c181f715160e4c4d0824d043e08fc4ca83010fde0c6c13988070e7a27ea0fbc9bd006602144d982d3005201ec0c780650ffe1fec3f987f702aa2684105899506020c6c17b829b053a27f40678663128a194c5004155870e064411f825104aa094c4c489fb11f607e405cc47f0c9102161878309068e0d1450189710b2a1cc2032c3090322272c159897101be03940bb858f13dd00ce0b589b3137a00a44738191051a0a2c18885c90cae001c10a8d6703662a2c124815505ea0bdc4e88945124227f450180cf0d263e52014c03300ca00a4151816a805301944de80330052021405c88e7032207dc4e383d506760c5414f839306ba0d7c4b88a0302fe1cdc16c892105ae03841b782b285b31cdc0bf89bd138e0cec0c8833f13fa0b6434982b506df46f4403812f06321fb219fc2970a2e032436a831f8cae0a4a18ac06503ee00cc4738c51051507de0328033010a02e4473830904160e4c14f830103ca0bd449080b911ce0c241c9803300ca0214105829f060207dc4d989950322176429180bf11f605544a28055019e3a62180c1af035a172410cc007051d019601980850172239c1ab822507260a7c17480650602271a032c0b9010a0d5c4738033044a0e4c17689fd0e760aec0328971067e0862112c303191505ae181822502d61184145431191ce0a34143828a843325c40bf808506ae00cc01480b911ce0e4c168829f05da0ba44d989fd04b6280410c830184160a1412ecb8d03bd08664b889c71ace04bc4a2856f02b901961ab81728067063c0c880651e4a00cc12e8c33058e0b2410289ef1e2e3cc42688f2a8067063c0c880651e4a00cc05c88e712e2086478b80c9058e1f1c181886f07250866032818f12e2348c0c88f251a3e00cc01480850172239c0b1821907260b4415c89bd01c2248417c82f105ea27f44d9898906020c4c18d89c704162652180c18f03221d648a18d1d0fc61fdc3fe81dd053a1af415a425b831e0c7c3318c25228508664b88303138e04bc580894480cb00cc05c88e704b6019415c8393113e02e401988e704b6019415c8393010a070c4c482c9058e00a44d982db02e60c0c4e38311031e25c40bf833f0432450c401812f0602251436d83390e5a3494501421982c235c2032c25b006600a404280b911ce063c4de825d12e20d14032830304160e4c4ca82d113961ffc3fd87e30fd61fdc1b789b30636086414d805102920c521b7c2d1068a063c0c882f105e60bbc49089fd1312038439d81db03ba1f7c00c85e511f6295c4fd406584b6097401980290172239c1b7839300ca072a1b7c9bd06de280c4e8889f0519274632b865b0e590dbe1888971068a) (ReplayFast.packedGroup 6 0x2da054c03305f606440c7830f053a403c2e2800102be05143db88cd0dee00a45e180a90442046c05b40a98e460c3c18188e7151602dc32b80a90235088614a8191031e00cc187829d201e0bec2e2800102be05143db88cd0dea1ebc3c78309060600a4473821104420e4c17982a120163dfc07c8df51d7605248608661129508860c8818f00660c3c14e900f05f61714000815f028a1edc46686f700520c0c13782211bea3aec7bf8149126a18c44a4429d841e00cc1878309060600a4473826b041609041c982b9039638140f7816b1b4204f429f8be90ac2189a14dc0c910dd0a060b087251f9109d64b6895711d6259c486893101a213fa136c18f1e663c5c7988e291e0a1c94085892c84d7239c259420f80660c3c01485a5041e14d46e740638012018c583425d8bae172a0bec3090606239c258839305720c0c473817c84b7195c16486b8841f00a42c288e700660c3c673813c8343032461441518596041a049c97f12d618bc4ba4085894a04ea032c2391c160782019c20f0db600a410a803300ca34640c7819103423c940428fbf01260334803813d02c204d4109900304c6092c1af824f0ac2147429f4093834200a410a803300ca3464042820f0126063c0c88fbf0db60dd41ab835f04720a4c80386510cae02d480680b7049e13444e089f701c2160c276850b1259021610a80651a320684064808504960dd41bb8357052605441454085810a0852107cd19031e06440d0820f201d095601a8468841f064410a8d190342063c12a900b0cb6083c1af871b0e0d095610a8d190cb6197c107837506ee0d5c697420f842a019404981a1842a091412088e7049a0e4c15c81a11c0a0a2a0d0c215048a0904473824d07260ae412a8239005200cc0328d190192068436d820f016a381415c8255031e0a344e881cb049e0bdc17a8d4f04b207dc4db892901a627a212ccf2f02c23f1a12ac651148d06860648215048a0904473824d07260ae411c80290066019468c81a10cb6094e702828c84a3258c4bf893112aa243447583410e6e0c5c2a941a1831e3ccc814902f1f96083c0d08f88849f31544b1424d845a084a11fc18f12f6253c4f489b701aa353a0fbc1f70457199c33089b4841f15742f184c683ef271437089ea83b70a7c15c8310838b071481a9039094a3e2a0e2c1c523e23e3a0e2c4ab0946412a0d0c4a518f501960198215005201940ee81db038a085412388e7034202dc1098657051a0af41168a8a834306440148215006601940668247031e401c7bf8b1503b61c8c0e2800711ce000432d84690e0e0a3410b8337055a2a2c17582e903421224424884b0f321dd4075810b1c8a00ec55a80a5041d076e0e28029042a00cc03280cd048e063c0c881db0cb611a414681dd1efe401c09a900303ee121c25290fb201507de10b8247046e239c0c7800103221714424884b111622b43ba863f0882027405281f7151608ac107cc311d7507de156818f03220af40d0869f201907764738c5083b70714014821500660194123823711ce3144066813d0192001c0c78191162a3dfc80381352006076c80586510bb60a348a2853f0b4e161c2c1882712fe24b407189f683b717140fb41c5805208540198065019a0924123823711ce063c0c885c503b63dfc8038135200607140ee813d042600d4150900b03ef12942438849111618fc2208b9883bb07140c88029042a00cc03280cd048e063c0ed90071efe2c5414082950192092411b88e70b8a11a401a82a1201612942438aab1092211c387888b0f1e1c1c31f90c1188e161c2208ebb0f0e39120e2c191042a076c123818f005200cc03280cd200e3dfc13c8281052a09244738723038a11a438380350e1e0a8480584a51555071639188e7016e084c01a80a985e61aca032c24711ce01940ed81c5015a02dc32b829305ce02a20e2c24911ce196c2348d6d052502b612480ad0389076e4738c8b053e2a2a0e2c97f048e239c0c78191113e2a2c17382f1138224b40708fbf02f70aec17880fe80cb2f140f08b1f00c902de0c781910f8100ce10a8029016e02641ae88e702f600cc545418589da055628383c4806716240c1817702aa0aec17882390066230c4718102830703240bb417b81320d742c481770b12032444f815583c22f14032814b8a7e157c20640b7842a0d740f380290b1205ec05b80b991ce0b1c12082e2816f08541ae809384960216131821280cb07845e2813c806708e4149865b027900a60328d1900ca00cc014808506120c0c47382bd01250216184830300ca00a4473808501272a2c4848392810b0c3c04289a101260d2c1a481f6812700cc1748989010a268412882eb1242060c17689fd0e760b4413b89b3060600a403d8191047e096c3f78a01100e0adc18e8944810b00cc1748277050a0194105825c80cb00cc01488e7031e0644032808506120c3c049814d02960af480640938066021413b89b306120c0c014807b11ce024c16582bd0726084412688e7031e064460c826d04de262447d89fb05b61fa423581db016e1e2c3f24093810a0c3c1848065031e06440a5900c810b0194019818f032202141ab835b058a43fc049408580520194019818f0322055405c8243030a0a440f080c9200e04d4801808505d2080416781238ba2321a042c19100ca063c0148155030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1274267806b11ce000411b824107261cb418181e1066202ac06290251f963ccc223879a818b14ac3929022817344a42958529203901ae031806b01720b0416381728173018c03580c50b1e239c08d82450482079c0b9810303960bd41c983030171046e0e68062818b05e490782cd02e901ae0358062810b0b04163817680d7091c4738a8c806301ac031820f005214642088aa9006247fc0d0403180c6083c47380290a322c4410c80b707260ae40358085081e12cc1e380091c0a072c1d5803105160a3c0f78c3f041617243288b310b5e1c8431140b786060932042c0290a3201ac1028063041e2c44207841111ce031410a8213010a187c55b876318e6096c05b8da70b4e131c2628651185d0316014851900d60814031820f081e104405488e7031e0c0c1418289039a337c0e585cb18e609040f3809704b60e4c17b811b078e114c214852920250216014851900d60814031820f081e104405488e7042a084c27c909b0c3e2adc0f38c73047e096c05b8453010902de05b85a7018a1b548e482f7039503163288d5f242a0a3205bcb11078e144c638406b80c6083c0148519081e104405488e70b1600cc03580ad0192060c05b8215042613e484d861f156e31cc11f80850a1213b432b82c9051902160c78687018a40a481780851f110316343818f049e07dc12c40b7805214642088063041e01ac1418c7305120c0c2c581830192001c47380331622103c05481cd19be072c120820b07260efc16882f705ea07b435980c504da046c2b68c9d04ea063c1408d2a80d7018c47384b300521464208858b00c6083c0e3806b050a337c0bc83030cae19442e488e7081e02dc120820b07260a6c27681cb0b5e07bc3908bd90c45046e0c790311f963ccc0b0811a80d7018c10780290a3210442c581c70cae1cbc32888e7081e02dc0198b110152063c10a821309f2090405c909b0c3e05e427685090a16002403580c3156e0a2c44e8251047e0964115813a841f0c2461541c780c6098410782e7038d083e031820f11ce0882130c20f11ce0a3c15c82218726086612084b2841f0c0c44f8290838f239c031828f0526227c18484b3035b090455c417d838e218c108411b92be25dc349897e816f197405b4063815200a428c88e7031e0644807852b0a5240140319006816f02b45c08dbe8153046c14f820f015219448d682f705da08648f040a9841e046c0be829f0052146405480b70452098417481ad035e076c00385c904263124467822084c308a408d817d016e02a4107829f0052239c0b5821319f63124110c4c90441076e00a8d6882fb05f40ed4221832207144f4893f135e198c4f282f9123a033c7cb85291f1d02de107811b053e00a428c81910452176466181af0aca10bc0f280b6841f046c14f837f04421c8411485d9041e07940d742218236194414f822903be07e4049411b91ce046c68c830306120e4c10f84b1041e1c8432882a7012607d40ef420f805214640c8856b0ace103c05bc0ad016d046e114822511ce4594108826917060e4a05bc0b7209e14ac81f40b78a522fc2056c65d019a126a054c0290a32239c0c890570a5214ac825904300c719740668dc680671d8c6df4029805200cc187820f00c602a40568cc300c600cc184830311ce02dc1c9821f061e00a405a8ca3012502de031820f00660c3c1818029053e02dc2b080b50a7e17741148ccb02d502de031802900660c3c10780a9198602b62af84090a8102a6031820f00660c3c18483030052239c0a580a907260a7c0b582e9015a082c6ab40ad995a018a054c0ad0066018c10f8029061e0c0c05440ad9212018a054c26504d2024c05a916481270a9c2ee81ae80c7083c019830f061200a40c78191053a02a4792817900c6052c058811b016e02b47df816112d6024c31c875f12b1046e4bf89df1a1a02243df89aa815b033408d4063853a063c0c880ad1f7e00cc01480b100c6054632b84eb05961ae208dc4e502a102b601982fb061e083c14e80a9061205e40c781911e4a058480785c5000205143db88cd08820e1437b87b10ef6023411b8211016e18c432b89a50c22172a031c29d0322063c8068029006609842208309041e02a40bc8f25061e403c17d85c5016e25fc37b8161118a2c5444588df046e0204482847300c60842054c191031e00cc187829d201e0bec2e2811b046e02a422080ad201a02dc46f81818dee232c44740ad815200cc1878029015a115409e40ad80660c0c473811b15160af405480290162083c0c0816b0a5e113c17985c109ae1ada054c0290066046c058830311ce2a2c14e820f061e063c0c8814b0302103429780a9057a05ac17982a10d6e402c7bf914f09ae122c21385c11d76108c5af9002815303340c78191053a046c014803301620c0c4738a8b01520c3c80782fb0b8a403405b897f015a1bdc0b588c5055a0aec17588ad1f7e24b40718c628303033414e811b005200cc058820b01520c3c10792130a820b742b185610abe138405b80ad13aa254450789eb132e26e402d866701aa06020a5c14b0279046e0548191031e00cc187829d201e083c17d80290002171408d9213027a401416e84e1014602dc22086f71062101a08dc0a908aa028a054c191031e00cc187829d201e0bec01480010b8a057c5e181450f6e233437b80a90596) (ReplayFast.packedGroup 6 0x44603f807b11ee061c0c580c901fe0ab408084cf034a107c1c48383071a0dec0888d0519ee00043ab87db212614a411b90ff1a2504460b681870316032407f81010cea06942d6818d031216d4053814911d228745088a250686044408983bf0ed21dcc513802500ba017c22e82570826103429e8061145629bc13b854b145a1c5418d85788763012c00042ff80961efa03fc18b030e03240808051001201fc1df82af002603fc15684cf034a06340c48ca702da107c1c48383071a0dec17f8d171aa635741d887b085ff0bfc6968dd31b5e364c1d8c04b07321e6a17fc39505fe366c69084a3090a012c39842ff872a0bfc04384a3009636dc6fd834285ff0e541d1881f103643542428db70f5e34d20b6c2ff02da44bc0058013099e330466881a50762335a17fc0c90b5a0e240c68187070616d40c581a50cea0404267909f00aa23dc17f88c7001a1b84030853f042a2f143e0ca4f05551b862d685b5061e14fc3708dd31a060b442098419081e379a370c6e10f7f14a43ab46e19ad637841d8c4a31b690bfe66b87570a3214a417f806080ab061c0c580c901fe04040d2818d0b7e16d4157809b077e01fc1b186e1050a082c02a85cb076210fa3d8c18d031233a46538d4c8f5f012c5ca46e7811e1b9c02e47ad831a062400580708f4f111c3058d868f37074439e42e38f360b8c6dd479b83a207546cf478ba1821e3c1a14787856e1f6a3afc0010fb51d5e1cc87568eb3175c31447578e6212223aad0db0f660d023a7c18d031600f202ac18d031228f45848a4d00aa2f4a3a5c42b0f191d1e047910503791d161c48189071a062c0db81d103fe29b239ed22706911cee15b8d628e6f0f748914731800a214238ac18d0312029c0a48a208def2bac0688a828deb001442946e18b5a16d462b46b7872a0e5c6e544cb800a132a33ac187031619d234fc31108051a1e66a810b1ab119fe68d8cbf0696345a33ac2cb01fd191665e88b1067518762d685b506f60184032853c862320b41a042db809e3562141c41304520b6c064821705060c441c6838903fe04d41ca81890316033466b8d9b1aba36dc6be810b03a2460c88a8a5b0f9e04b42904311826a0e5410b818d030e06240c58bf3019a335c6cd8d5d1a6a35f4085855b0096058440f85531afe2962141c135000e0a0c0668d9a85b708a410b8413030e062c16d831100c2082c32280ff0c3a19be14285ca8c8b0bec1ca818d030e0024005809b11ee191447b838907060e341bd8d211ade353467981610292056a329c3950956150a188c2db042e104c08783110c8b0e540c6818b05a20d0c1e590bd02e744640214001800205ca321c001170918be0008a9e8c2f00043a2461180022aca2fbc00115ed16ce00085b28bc7000457845dd800222f20a3c001028d171e00086448b8b00044c745b980022fe22cac0011045161e0008c4c871700041c5457380022bea2b7c0011021156e0008bb48aa7000484e45438002439a291c0010cfd120e000848282d300040b444ff80021c5209bc001026d13e6000867489cb00043ab44d780022a9a235c001148511860008bbe884f00042b943d5800216e2036c00100d90e3e00087a686fb0004464436f8002474a1acc00110ed0d2e0009132869300043a5434380021d1a1a0c00121550cfe00090ee867b0004616433b800242fa19ac00118f90cc60009098864700042e3431d800221d2002c00100090c66000874e82b700040ad431186221024114831d170e0c646a6431d8c3a172a18cc6171b350c5e000887c862b00046ff431380022d0a188c39b060316fc2da922485b708bc16d42ff861e338a16dc22905b50b8e0ec81d51b190b6e1cd8b7685b300046c442d388260b46000855a856f00043aa42b58002313a14ec51905f60182141c18d03162992140c657051d09d6684836d07ba236c0ed426d8ca24792135c511024909862b284c684b307940e542558b1613b2129c221024d094669b8042849f161c102423f839609940e6422b85e205aa110c50b0a22126210dc50911b5086613880c683ef174c61b41f38a0a159c2e041ef86ae0d441bb83750556194414941e786b2040c0ba41dd86661c820e3c5d9036106b61a782ce8323177c0d8418f81862c1c133820c830711fc7044181843e07cc0d8417d8ca20a9c2a1415d866205720b9c3990ea904ee2528c012181046e17384690bee43fa062c71b161a1c1c2c3855d0a7902de25287c92192430406e866f04ae0c8c10d912d06f902ae46f8725030102a68dd81d522c22bba035c6510521018e2558ada806315742c385c0805300a4293852920c100a6834852b20b10006473802900020c3c05b803109f243fc5458063015201ac14f81dd178902a600084690cb600a428c830f19661c2a018c0b7000200a428c830f0cb61c34473803101520a341ad82131b2a0852054c00121fe00c400080290a320c3c32d870d11ce0d7c12a4031806200041bb8387122d01ae0c78191200a149c803406380020c3c44a86f8806302dc000865b061e239c018824504820e4c15c8252806343fc000c02911ce063c0548063006202e4000816b04720c240be8001031e00a40548031017208e4184830302d6018c47381ac8003018c554800104d6018a000c06305920b1c16082b9055a063c01480a9006202e432e8519019a)) (q (ReplayFast.packedGroup 6 0x197c2dd818d030e06242da80751a9213340b88217040e35bc14c90c916921f3c03e8314840308bc03a40cf8376007402e8d790cbe16ec2da818b1a92133410380cf074a0a0c40f87d1040233b446a8171001635bc66282990f92006c5404201803a01746bc81191a360e540228004819f06240c58c0f1626033c54a4119803a01746bc81190402352402386528403007432f805d037604646a485bb0b6a1334103818900ae01645738ad7053208a46b741bb803a01746bc84ab1a91046600e8ced1a9205c46b78299023105a614188d48233007402e865f1a9216ec2da84cd003a0dc46b7818d030e2fcc1178d7511aa002c3a28cc480bb00740c6818900ba2904676405d808e00740b48d4900ba346c0dd8119093e1e2a0b4c01d02d235f46a482991ade03343c441bb803a0e5c1b18d7a80bb00740b48d7d1a9206340c4818b00f6080417282991ade07840b581db0bbe00540da817105f60ab40e7821719da052402e857911d101760a4801d056e0d0c0ad87db0ee601740538081180606ec6ba42e580f6080408c849f003a35240c482e519da43040a4879112720cfa172c01d02e235bc00e8189031a32ac6bd8397002601ec1008553042e23520b8c189031a329a08cc01d02d235f46a481710231080600e8d1b031a06240228201195633b20b8c65f031207840b582dd015a0da40b882e50cca03543338b2c85cb06240c58a850cc21bda0b8c3830b6a1c043904119803a35242a2818b1502061c5a489b10b66081c0b48d7d0cbe19740f0816b05ba02b46348369021e306c60b8581069a0b9428081710f8a1d9c08c801b068642f43e48d6f0bbe172a2a2c01d02d235f46a4865f031216d40c582991ade07840b582dd015a0da42a285bd019e2a6c3318a9c8b7b2c6c3318b1c8a8b1c042a245b3803a16cc0b48d7d1af602b428c84d68b6700740c68189195633b400e818b031a35241038579814e16ca0b4c01d1a92197c2dd818d0b6a062c24084a5098e05a410385790b67231c662457980f60e6400e818d0312029c6768cab002608041a1806f217a085c8648ca71add081e0c681890316291451480cf143105a600e8d49094a346c1b18399003a05a46bd4201803a346c0268d7a834f43fc00f838d06f6092c8708469061e196c66e81a70592186c8e741a785260a340e581a71141071e00e8d2d062635e2088c01f003a16ec2d685bf02220f1c1e2830f00c2116429c90e309d9044600f811080f308a40e34021871206341c6818b130a081a00fc02100f219640c38579003e0abc0c68bf30b760e241c6818b118e16cc003800d0402010c1df85d50f0916ce2bc801f031a061c5f98389071a062c01d8201034611a22bcc7bb0b76007c350801d0b5a30d4276401f803e14f632d911a803f06340c3836317e6007c6d984858c160c6e1cb81a5809e139200fc18d030e2fcc00f83630136069418d8363031a061c5f9801d0b7616b42da830f0c3a018429e80cd09c2431c61f441f872e012418fc2b715750c6e1718237063e37b418d8d06863f0c7c6428cf0863f0c7c6428d96863f08dc18dc1bd0fb60e5c02482b6834b16fc1c686490712081c0c68189194e16fc2da82290bb218940d88015087d05b632d830f052501fe187823880ab0e642d9401f831a061c5f98ccd00420c3c0668061003e146429c8cd5031a061c04e809b088208dc3059093221216f2010c16d0b5a16d41b1853c803f007466282ad05620c7c670401d8192062c00e82cb191d007684f801f003a01fc0108055061e230c15680c9178a0a5423490ff042e06a411b8a331991015618780c9178a01541e5838907061d3c00687c121fd01fe02a83cb07320e5403f874f001e06946e9407f873200740d28cd6804300840c5818701920402010c4cf003e007402a83cb019206340c3818b01fe0ab40108ce10e9e010c00581cf00fe343a12bc7d3025f42f43e44021830e062c06480ff055a007402a83cb025e1f644588c6319c61d3c00580211a2504be0c3818b019203fc156801f003a01541e5818d037e070484981cf046e010c585407f837e00860238786803f007402a83cb0192107c0c681870316333407f874f008619d408082ad0016003400781cf1b82133c67b8d8d1b5e011c1ca82b70f9e22cc0cc821708d2318c6e2401d803a069400f401d80aa0e3420f83890032095c0ff831b004236340c68d51025e007406788ef00fe1e92097c055063616b40c385b50316298c098812f14f229c418781a50a7d095e20f8021003201540c68189194e33dc60e82570635008600c80550192061c0c581a501fe0ab400f82570636008400e8a63122204b439e431b831a06240c58a1f003a296a12bc1870316032407f81a5083e16b41c485b5071a095a010c1a5003e061c0c580c901fe0ab400c841f0b5a0e240c685b5071a0084517825783fe081c2e990e10a7e19bc03040218b5a06342da812d026204bc0df87db056e23d430388fc803f01542d6818d030e06242da818b003e00845088a13026204bc50d86071429044618790ce80ff043c0c68189143e04cc51c40558192107c0c3818b00fe069408084cf0222015447b8d351a4e2f3442887571bf214646a2816d861e018202ac07f01920154004411180fe01ec47b818b030e032408084cf034a04446ae87570a3214a4030830f1ad5) (q (ReplayFast.packedGroup 6 0xe241c1805b0f860aaa02dc01f0cba454403080cd031606344638021003a0e240c3838d06f607840b582fb055a0b3c5f985cb14fa016c11b800907660ebc24d8499078a1464267844100e2170c010805d073e35040558d4480e323dc00e82e500b9018600f8389070643ec15586f880430084643405b803e004c46a8ceb00e100862eb801f803e446c32e810f003e1ee400e85bb0b5a13b41e3401f80ea016c21983630136007c1ca80211a0e34e403081491ac1008603a805b08660d8c04d801f072a104c2e28119079600843a780868043007c02d84130136171403a843306c60e540108087997632fc60380608043001c08c83cb003e01741ca818d0316010c00681cf00420f141e38441099e021c18c843d0ae5021e02d807508120d8c00f84131a2e348409687cf103a0e9424f86ff1bde021a096c7c922ea34f208cc05b01360b4c00f41118f22035a087c09b003e016c209817081e300340fb409b80ea04fc3a4807581e20b6c03a80f1021e044400f85b50b76026c32f84cd00ba061c0c584ab02162a6409c8a688223013c66a40f18b7616d404d865f099a007c02d8395082616b416886530a860f2c2508d5d015a04442a0409b834e026c2da85bb0b5a150418b85ad0b6a150403a801f00ba16ec0c584c501e237dc6ac8de70d0e14a42518a9881e3016c209804f09fe20cc0788e030c1a2b1a078c01f09fe0e5402d84130a4618340a38d6a813716fc2da805b087e33bc00f839508260c3c328865d1c1e37c418a8dfc80eb16fc2da805b087e05a400fc01f00ea016c023843319f901d60278dca803f007c22080751b960abc2238d2c80eb007c2208aed01e1007e02d805d030e06242df85b5003e33f421f809b06c634b40b08074813716d42df805b003e10fc1b18d2d003e026c67e401f803e04fc6e5401f80b6104c02e8397023220cc201860d01f2378411b801f063234b2078c05b0826075c69681450d6e372c157844101e2043c0e140f180ba03c467e81d71a5a016c0a2830111aa002c6688d5502160abc2208dcb0826061c0c4818b14d6298409684ff106610020a2c0f10289075e0788cfd027e135c6e540f180ba16d42df805b00a210fc1b18d2d02c2061c0c480f100eb01d449940f18b6a16fc02d8051087e0d8c0788d2c83870c44200414599fa04fe219805a81e3012c04dc06100eb05246aa406180ba0cfc3da806080e306340c4807080c3058409f829d04f9016e0d3818d0312070c02d806100ea08041ca805d031a061c6898d010a560c4c67284ff106644841eb407580ea016c030805d081e14641ca81c306261b2203ac05b00ba103c28c81bb0cba03341ca81c3031a062403a8ca702d20c4c1418217021e154c1a18295217a0a440cc820b039e03c465f91830392349a030c04700c2070c02d81870b5a16d42a0839500ba062c0a283710136075c70185270809075e30681d686e3070c02d80610b5a16d42a081451bee101c1b88de6880f01740c3818b0a5210163ab8b6701c62a5a0a2c05d072a06340c584191bee0d043d983711bce14a43ab8143028a015c0718a1a86e316ec2da865d062f02b43ae84cc862b183429141d78a56132a0e3c3950009026e056849f056901861b1805d00a223dc02d83950386103c28c83130629016e0e1805d031a061c0c48de1013633f402d806106c634b4050c16112d224cc02b88ec80c3011c18b405b808e37842d6818d030e16d435b8dcb0a8214ac3068061038e00141a088330f66101c20281430882016c050820b147d026e6f081c30b5a06340c381890b6a01d40eb86b71b9615042958061038e082c04d41d780ba06340c48d550f5a33440858075042e329c0c3840f0a320dc40e38bf301e208dc0eb437180ba061c0c5890f06c60584696436989a21d5a18ac7551a2d0a0e1b18d20838716b42da82fb00c2061c1038541047201740c6837b062a3784206821505062fcc16481c31a5a1cbc6ee834d82c21c944c043158b5a16d417d8061040e15041ca840d042a070c141c38d06f60d8c12541c3842a061c00e8239055a0784030810f00ba16ec0c6818b17e6070c14184cf077e010c172c5730cfd0a0e32e80cd05ba1e1434085ca84fb05846118340840f01842d685b50a7d06ee2d685b50de1017600e805d22ea360a0b4c00b02d21eb20b8c3cb05a104661cb8004819f14ac305838e80fb182c1cb84470d3d017600e8389031a06241c1865f00ba01f46768ca7055501f600e807d1a360d8c00e8d4900ba0a546bd80cf152635e2067c05d0b5a16d406780cd04fa315a067c65f071201741c18789055501f603e804500ba197c00e8389031a06241c182ab1a92033c24f84ab1af22fac209814911d2046402f40cf80ba01f414a8045003a35240c68189019e052447441198eea0d0203ec01d014e331432f85bb031a16d40c5807d118e1332067c01d0f16352203ec01d014e33140c6818b118e00740538cc51a9201140c48d79072a12ac03e8005103e0e9402b805915ad01f600e8d4909560e5432f838900ba0e0c155818d0316067c02183cb0de9017632f801d00ba06ec08c8d1b00fa33b406785d9188a00742dd85b5001a35242668cc5014e081a067c01d1ade007403e8ced019e06ec02e865f0b7606242da8d49099a0a64388820680fb01740678413003a046468d81bb1af2) (ReplayFast.packedGroup 6 0x1cd46d586288e6700543dd81e28617196c18587328fdf001c1d747ed849208523f5c267193d030e061803c846311c430140c3828a142c06180c104e208c204ac09517bd1c1e0c491aa86bf0d7c1a8870686a73ddc0ea8f6e82f316241a981788fd338640a48e368f170524746430d8f1611a432685d50e361a0c179830c865f09bc324411789e2045a186c32f044604fc1868707042a0d7c01a47e58abe160c0a247e387320e2a3f0c5171cbe074c72745338b0a14cc3a7c44d0289046e058811a8b3f167c164874e8237197435c407f80fe046c37c47df8a4e135a152c2a1054a04fa201c23d08051d2e21585d722921d2a055c609015517fe0258b7a85a7195427085cb05a62cec3ee852f0bfd1f76270845308de0f1a3ecc81d109e2ffa398c73115d21f1e55190c88abb039c5ce851d0aba026a3e2c2f123dd124e209805d809e0172008c01109251f062ec87f88f7701e42a18d46875f0f741d7438d8bb60e323d8c7b11ef23f7c2518ff08f631ec47ba84ab1fb51ec625284a11ee10e762a88463073a106a28bce47202a075480142f98a2e0be436b47afa01639540ec9050822f034408b43f5959e0fd456647ad8abe14ec3268c5883d300540f447a181961974163874f051d0e3e024838e8f370a6489c81d3146222a2214c04908511e6622883d907851e2e32685d5196d1e1e1cc83348ebb193465c475582d61d3e3a2823881cf1134073444f8a3a0a242278b988e931ad4359835516c11d1611f81cd1c0a076a39ec4dd09720512329c65322711cc6252829915551cbe02387548cf3172435a8679051d1ca6227840c875f17441e383c5075e17443654255878e09541e243898c1a0e2207dc0fb078d1c561a4879901d11c463b487968e0332f407686ff8f4222d237bc0cd003906c60fa81b084b30ae412c46878cb61a1a37ac0070dc3138424ec49d0dbb12641e48b470b0a15762ae831085af1824191411785ae039408b46d58b0a11b40a246cb8b160d8a1f7c5d1001e1a841f78aa51be614142b2858b075e0512364c34f036a06cc17481d68d6f143c56446ad8a4e121c02783990e611a7e27484530785094e1298511104e08aa34dc43b0fb91a1e1878405852210141494501800e1402340c473028910161738215080a084a13dc27704f6473a161c0c905860c24145467f917e009233ad20f020d11fe23f84790c4d19be2e68ef88ccf0f3c0ec819b0ccb2b7c2f845aba37613cc3ed86650b55198e271812c8ca721a419a461d89c2138c7f5460780b2447a2fdc2170dd240fa096c5c9025a12720b4c3c9168e05a22e0c399008e0cfa019c205006602b20a3c28b028e084a2dfc2c7039915ee1338d8486af15ec1ab430b86161c341ad82928b7b14241e345bb87be0f122dac267018516ce2c284588b5b176c32791b68b03013c0238e9c876f12e42bc83bf076e0ed400385c9093515e624a84970b9246ba196c32d027d007600e826c8a8b0c3409f44c3864a130a2a1c2730bf611ea29bcd81059d11d62b284750289148e28b82f90da90d5e34b872883b70c9c1a8813e832300540e481cb03b606441ab83708a032e642eb8b9d02e21d2a265cb1109c6114c16d84968967234419d446f8a2611bc0a2443d8da2139c1e4442d88760ef2214c39709c9108e0ce917d0745079e0f38178880f215441c440586ae00d2201d15d02c2441a1fec5850aba12d40a2817122cd016e08081070a22016a1f5c5890b1e08121c8c60907210ece172800883db07ac0f6813e875f11b41f583b8873f162c1dc846d06c50e4e24c86dd09390e3632784bd06f50e26292846086f70dec24c438385260a3c44d8327027d05f60ea8da8803b00740be437b803a31821b8c01d156d0d8e00e8c9083e700740f94033803a00ca18bc01d10e5046e00e811a806300740184315803a36e2188c01d1b4d0c0600e83fc850f007414341e9803a07a2172c01d18a10b8e00e8ba085b700745f242d3803a2cba157c01d0d950a7600e842c851300745d441b9803a06e20a6c01d02990a0e00e8d4a846700741194231803a37aa103c01d1515080600e8c8c83ff007460f41f7803a328a0ebc01d1831070e00e84288377007467341a7803a12ca0c6c01d18b900d600e8034831700745b14189803a14da0c3c01d117505c600e8b3e82d300748ac4147803a218a0a2c01d0b8104fe00e839282730134002412d803a0f242c28b4709322204356410f9166221435e810f0c5617b42f581cf0796072c1e38119855a133c65e410f8d7a22cc44286e50d36133c15683c703960f2c45740e78846103204dc01d0856175c1da83dd07b60f6428e8b9d0b821584310862904de11ea043c23104e6064203ac395074a01c6853833480c3030c5838bb280bb149c1c7405b85d604aa00fc5df1775007600f801d0bbe172c00e801f002a196c32e820705120022010c65d22a100760c5801f031a231c010801d0b7616b41c4838d00b613b404381ff00e201d4030805c810f16b400e85bb0042016c276818b003e06344638389030e16fc1c68bf3078e0f248ab8209039611640d3820703760a1488940718b5a00742dd84ed0316007c0c688c707120e341bd82cf03fe01c403ad15705c6336466481d3199901c602e8187031620ba030c06101ce039488a406180ba061c0c58a7701c22ce202dc65d003e)))) (q (q (ReplayFast.packedGroup 6 0x2ccc24d85190c1636c2373cb6f02b62da455e86e716661dce25186ac8dcf056c5b48097025a198c2678b79009e2e3c0e88abd072a025c2e48343069642f42cdc2ad1122066a0adc83110222af41ca80970b3630f48c58bdb03762d545b7844102920d0c1a487730ef61b9c0ad831916f2198c417415b846e020410a82fb02b5166e411884d16e62aa42cd8bda909b208c5c78831157a0e541a18349217a4254375484b8f9e1f6c3754831809630f45ed459b96de204455e859b105f0fe4599459b957a0e5404b8663025a2de4267859a90232e3c3e8875b10222dcc41786eb104520be04b918b16aa011c0e38abc902320445548bda904717542e68e7290232af41ca855a90170b1c11f47fd8a4e2fd2335c4d111a509ee14a866b04f51d163a2828e8233025c11f811902590cb61a8832c80cf019c8ee408b80f6012c0459103068223b490788f08f8f11e406045ab812e172414a8cd30b551ec60f681c885d7025c2e482eb05e20a3a1c1c2c9047f08fc04b85c9070638141474723857204fa38ac65b05261c2c148833305ce04fa0dcc09703711b4e58886d3081d1b9600387770f26017c55780d88da710bc0a2461b8a52376487b83f68bff14a423545cf87b613541e3459b82c2012c085871484af0c3c12b44838096148216dcac5099e0b6a21bc60d09c90b6e2528299233e0a5c42381cf0f1e2ab442642978f9243f48cf427d85ea381a09cc1390b29095e2e48ac3090d025e2eb8096834715d441d8464812f025c0d18257019a29ea12bc2570346186a13cc1db0425095e2ff82db04fa068c04b82791782033481a823d03a6095c11d427984f2068c16d827d012e033414b8441088e06ec82c429787160b6c14b827c84f3068c04b8ae08357011419f41a38bfe068c2cd81ab0346025c4038865034e08dc0dd844105b609f41cc83188347068c2f081ab0902025c5e380c90baa2c8426487b1100e0a645d68483039e072c3dd82b904f20b2460a86d3086d120e14c87c909061f3c28c879321be430475641a385b609f40258399034606ac1c5c237034d06ae04b838b17560e2c064839905b609f404b823d00961b940d585cf03463f7a372c2db04fa012c11e838b01920e6404b874d03462c921c5c38b05b609f411e8399009617340d5874d0346166e064809716450e2e16d827d012e012c1c584a5073217648018807162e000419f90331d961f3c3c8859a886f179460b42db9552025c16d80cd086e40d216dc2db0bfe1b9418fc397009e0c7a372c4370c37025c06685d92025183e3e487d10b29120e5288bb8886f201c16dc097187a219404b8c3d155240cc0669059071617342ea81ab20ba074c099427d812e10dc04b827d0baa3d2213ec097019a3d1413e8f430a4e120c1c58299026612945dc81cf03a6211c79a8869039644e416d4483812e03347a2838b0356174c2e78f271e9209f425286ad1e8510de2ec8f2684fb025c61e827d019a3d1213ec19304f90b6e1648f4a84fb09f41c58097187a06ec226845305b6069c2ea8f49114204cc58c843684fb025c61e8f35187a025c2e685d503563d240e981330715068e0b0838b012e001c00282b7067e0d2418c88510f9e1e743bd844101160f240dd80a5099e37e40748109021609f472d9061007611a40e7821703460664808427d8a4e120c068827c852f0c641c580cd0192025c2e480070b860e64001839715c241640b081bb0882183c81a823d08060244833877f22061e043ce87d71126424c377863f055a073c39186b90d66133c1df829701d201040858e5c8c1f032403d80cd012e0e641cb90590376114c0ba8161071617642ea8a7b0c1e228414c895c8adf0e5c15b856e8c3303247ef45dd8a4e2ee221bc4a5053243243e38bcf0f9e082c3c98ac1181104ce14c87c90f9e03763c9884f094a2ee406e813300010e2e04b838b1f3e2f045e383990bba3e640dd8c3d08823c240b0804b086e3e2c16487fd039910de11e809122061f5c5d2823b086d177604b860b10062f0221bc5d91f010e2e04b868f0b920e2c30586091f323e8418790ff0376186c21b438b812e2f041cc8bc70b9217741c58f990a3214a42078fa1061e1864385461b8c3611a2315c5ed0c561b92393c00716e117fe2e681aa85b3104c39341ab8356033464d41ab9016025c7a382d905f6085411b82130b9203247ee804b03560a3415685ff069106ae10b82950356154c80a480b812e30f482d860b019a177483142d9812e0b64066906285b3025c16c905b100f182c401c3990bb90b6604b8c3d1e8e06ec22080c91fba0e6416c8319220241ba3ffc04d056d1ff611b83188ff714bc0a246858d0a1a2c28792148fef1af45f68cbc8e8b1d1414941079bbe041a3fac56318911fce5cb84748d97003c56283df02b21b2c1e2415982b246422e2c049083217123f8c1d90335132e06584ca84fb012c13e40c5818a0c32201c04b0805033e02780ce8b7b144c2de42538cba094a16cc39905b11cd639a8a5487ef18241fb47c7894a1f1a0bdc0c902f503ce2ef80f28b5b12f42d64357868e0d5a37ac5d71895021e00a8086830300340c046d58caa1bd22afc55f0da9198e065866288eb143423a464d8ac221fa27cc39709f108d63268ab081e70b7c21d823501e6150c312403788fa00dc6b947bb9b32072239ac0150bbe) (ReplayFast.packedGroup 6 0x16c433785408233198c2eb840110463ab47658119047e22cc45a82ad0f3e03b40b08e8709fe30f476c427b880221d403281a5012e172424d84cf0bae175413d85310a5e0d3c185817d10463b6477183970c1a19120bec663072a05f4757857315523a220bec17d1dfe04641fdc4ff11690c2e200887500ca069404b85c9093609ec298852f069e133c2eb85d505d20c2c0df88231dfe3ba43ad83950ef50d3e33185d7055a08fc17482b115ea3ae4757860d03ad0ba67658ed710de3b3213dc40110ea01940d284cf0cc6175c2ea80970b9209ec17482ad051e0a541a783fb1d960e540cd87cb217a21ac456862b06690fee20080970b920ab414782950cc60ac457a819b03ae1f2c84a886b047618b42f6434f9d6a0ac476942e984f621d426e84d5028a100403281a5012e172424d84cf0cc6175418588231d6a3b4c900882f24561f6c3e98295042e207485e886702d60a441a7864d059e11fc17582e9074a0e84209887c874b208c1e583cf00861c52185ccbd115622d485e875b0f9206fc74c427b90ea137426a8145080201940d280970b92126c267823f055a0c2c2af82e3089a11c41d28119115642f443485d5012e17242a0827b052219345d743a58cc617544118eb51d1e0e542b9430b847e0ab443a84dd09aa05142008065034a133c33185d5078a0f2c23e830b10460e5421f430b8d7a046444185f0834b025c2e4849b09ba13542678663034a0514185823f05720e940e781d91c4a0f8c1e284730f450e962eb8ee1072a08fc15683a50baa3bf4775804f0f4a0a6475243a58cc63adc61e85731d210c2e76a81d3061619bc775430b9daa175c770860b03af0e5419a833d217a1d6c0cd81bf052a0ab40b541a58bae3b841ca85310a5e3c04775817d8c1a0692032c4010bc2175443a84d509ba198c2eb80970b92127c210817d00ca3b8477e839511822e042b382531d4a0a640eb8ed503a61f2428f87a5217a00cc77583fb0669075e2ea8efd0532175c770823f0582075c1e58aa10846073c10b87bb0c4d075e1e281d703d709440e441d78b9207ac0f68ba30bf901960be88750cc6127c26785d70802075c0328ead0ea23b2c08c88ab10d221dc89c40658d7a127c26786e700ca0f141e583a3102e206c43588710be244e40e9917e80cb133c26e866308421b9c1ca849f0bae17540c980970b920efc4608b810ace094c03283a5187a0c2c386816b055a32f432288ab17921f9c3a8917e8e1b17542f08193052a0c9c89c82ab11520e1c3e88da118de06721d2c5d50326025c2e483a5055a0a3c19382ab070e0bbc0b38042874b0e5465e88ab192e0e92373c395093e08fc08c82ad11561f9c14c8aa9074b198c74a85731cfd075e200817d10ea198c26e85d50bc2208c75a83950dce3b4c11f83a5103220b40eb83c5055a133c2ea8097001200ac21fceb5013e21320ebc5d5047e0ab442985d7012e17240eb8b8108da10fa0ebc3bf0baa08fc15688531dd2198c04b85c90e1a075c0e7829103921f1412843a5847e0ae41ca849f0cc60e941d1841307960f1438681cf039234dc3d1c12900851c361e285d5047e0ab44298ee90582198c21084dd0bae1c340eb8859105207cc85e8199042e189c5ec83030f611c3604b85c905220a540cd87d10ef63bfc6d6870c8ef7183419e41d7878a08fc15c82c10cc6108426e84d50bae17542e4885903e61dec5d181d723de04fc3d8826700851dee220862717b21ec418283d71dfd1b9e24f84dd0cc6175c2ea85e1012e17240db81d3056248044178c750fb60a5410b881d02d60a441d2834f08260b3c1c3885903e617f20bec49f10ea133c33185d70baa100437381d30ef605f44118eb51c4631b4900417d88021d4457a817d1c311b9e24f86630bae10043738ee11d6e38943d18ea48dcf198c24f85d508021b9c20085d71022046445988ab103a21a489c82991d36065470b481190223b2a43ac0970259204643d8e1c8ef73b8477e8e25079e16ac46b46e790463ad471187a31d4519be226887480cb025c2e4829105260194173837505550dae165836a88032d340ad85cd08022d0425084f91df61dec2e38ee68803100457985cd169a0e5404b86631d6604b439184cf0cde1b9c27c8efa8dcf0ac42fb44f9861e2042200c5cd169a0e5404b81b7070608fc373866f0ef60ab477384f9168204b42678573080113e60ad8b4d0942134433584f9084d21f604b85c9033606642f78295042e1904148864d0c4d21de14c8e9a90eb1094206487386062ca409f486f809e18343ea4865a1d6310c65e4863812e04b439184cf0c8a3b1a3ffc3970ffd214e04b8663025a30f475a84cf109b15cc7474831980a3a5a391c0970e450dae04b8c8f06d62722417c1d305622b42411c5d50bae3b7a38ac5d51c450c16066837507020c1438a48118b92025c202477b987a3a341ca804b0ab60adc1ca815b0eca2d0404b82af05ae3bea391c4e102591b9e4058eb28c2b17242e68bfb1d8510067688aa91d19056e0ad8b550dce2dcc0d3824504821854391823e85a3025c8c5415b82b62da455e84190ef62f6c0268395012e172416882b5000a0f2c24f8833078a1104200851909362ef4599436f8c160dba3bdc6e715522dca373c15b16d22af41ca80970b921b9c411918b16aa10640248005056a2dbc419849f0946)) (q (ReplayFast.packedGroup 6 0x3aec10e8ed70c1a1dec19d87d1116209e424f82dd099e32f4156828f052a1fc404a82571c3909e68bf865284c308a452a416b852a0a640b581e11d7600543644257801e0dea128c0150765075e5a381d7078d086e3f085170436076481b42498a6a1fea11dc42f084a0512038c39500e20e8210dc1d10a2d07ae0ea85ee836306c409f41d787ca05120d2c42b0e962e741de9145089e131a0cac3bb04c20ee20c5c309027d0616064868682fb0334157417b87320e5c82c412d8ec614340a240358486092401a8278805700ac27a412980963a1208cc1d303ad036e1208303027d025606d80650b922fec57f81190d4604a404a40db80ca2bfc04a85c917f6036c76084a1012e37643438ec88253211c85388308233133c0328aff012a17245fd80db1d82128430a817d023243ac4248847212a429c434819502f6386c7638643025a01941c18ebb09b2160c2ea85cd0b92061415686af037e073c09481450ac2432a0c2c0970b920a4c147870304361aca0bec06515fe02542e48bfb01b63b042ea85cd06d63b1c0bd8ad9114d05ee0328615012a2bfc2e48bfb01b63b0404b8a8f052a0a3c15688648233019457f80950b922fec06d8ec121d6211c434864300ca2bfc04a85c917f6036c7608119025b18247644119812e172418782910e160a5438791f481b701942e48bfb01b63aec03283831d8e202c75480950c2a025c5548e8302c208fc1568701099e04b206dc5c917f6019406d86631d51036e03285c917f62bfc1cd85d5012e037c3918ec70562036c096842102f604640198ebe82f7025c09685b111810466032809515fe0e542ea8615012e172409688630842137430681f31d921be438583031131036e15880df00ca025457f83950c2a025c2e484990936133c2c187090c8a073c0ea8e1b09aa04a40c581451d9214bc3068ebe812b01942ea85c917f63b12032c4010baa019404a882301b61c8c77840db8baa17841b58eb507063b4c08c885103a60e542eb80db02f60ab416281bf24561f6c10b82b7196a084409f8243190505ee2ea85e107063b4c0e980970b920a4c1478dc3064e0a541aa813f03361f2c84a823b01c308dc59440db8902025c2e482eb057a0a3c2648af905de2e7c5fe8a74812b01942eb84010706025476581d301b62d140998e9a81b71c8c0324095880217842ea806506d605ec04a87231d610256200806502f6175c2ea818503a607ac0d2872306161c8c620818502fa074c06f85e10326025c2e487cb0f9e42543c99097055a0a4c1478327052a236c35a8e9f09920aac2558c0501b60e1c17582ef0796038409483c50086025459b41eb8232221c0be81d3072a0f3c0ca85ef0cf60cf43e590950c5a08ea0d2c17b030a074c2ea85e1012e172471084e105ba06943e59095212e0ab414786b7133906963e48e1682331f443ad8118830b0e0c3918ece82fb205c40f90950fa204620bdc39507061f643e787db114e0c8c08c917f09421f9c8fa8847090e1b8c12b8ed68233025c2e481d30b36425a032c5d50802019408c81d302f6208c77e8ed3101608fc75a82ad09a22be49028db5109217a487c417b880204640e980650bae05ec0c28ecb1d36202c2528ead151205f20c2c4a10fb205f635e80970b92229c459866d052a0a641478e99055a202c65e84d11d2905ee1cc8ee11daa3a9414c8b57108e2aa45ff8e910ab6207a08cc0650bae100408c817b1dc22b4c752417b8bae05f40bd880b0bae3b2c74d84a50f3505f60bd8ead09a20a5c74d417b8fb2025c2e487cf110a22cc0cd89cd0fed046603283990baa208c77e81191da6202c75a8af9240a21442ea8aa91906001208cc8230baa046475a92010fb6213c57c92048233208c2ea8119055a06fc3ed8af91815046604b85c905260a3c193829503361f3c40e88230baa10040c98af905560e8c1c382eb05de05ec1e583a5078a11cc04a406580ca10045a28a7f1de604641748ef302fa06141e384cf034a3ac43a88ecf061608fc3e582ad115a32f20d2c80b04f63b3a0c2cef30d7a0f2c2f888870fa20c2a0becef30d7a074c767823f055a05f44558cbd099e0f1c1e58e9f09560a6449d8c0482fb073c0e98ecf039208fc156880b214e06141e383cb02f906168538ef3072a133c322818509da09542c583cb0742104c205860b1dc906162d3850b0a0e09440c241199de609ec767880b047e0ab408c83c704aa0f14267850b197a22ac85e81a51c420c2c0e781ea86171f2474f41a590ce42f41e781d90cf636a208ccef3023209ec767880b199e09ec76786bd034a0ba671081d91c023a7a0d2c3c90b0a0f2c11f82b90582178404b85c907ce05142af8561034a073c0e48bd90c4e0dc41318291065204fa13dc1d304f6066c3e688711a163a7a13dc2991d3d06962f88885103a05f66028e9e8233146477986bd0b6216dc08c880b1d9e05f471083e3078a0b8c2268e8b09ae3b920bec3cf0b56199a08cc5b70b5213b45a34065880221d403281a5012e172424d84dd09aa133c33185d704f6073c0ec81d3023205f4156823f1c3a04a40a281890a5e0ba20bec39509ba135426785d70baa0c2c0a281890a5e05f4174430b89ba135426786630baa0c2c29c834f0252388c1fd8cbc82530f8c1e2847300860bac094434f8b623abc70f857307c63a2417183c48617) (q (ReplayFast.packedGroup 6 0x246c48c890f02ee117420d857f0d7e20ea00dc395072e41741e5905f07c211f482d8de30d7a32f40bb89011156006c56e40ed872a01a41cb8ed9003205ec2718fd909c2417c0ab80e9099e0fc42e68c3501da02bc0894157872a05ec1cb82ad05621d54819411380d20e5c1ca817b186a0efc08980a702ab02747a1411380d20e5c1ca906102f6138482f88f317361c9448340ed818e08641b283870c0102be1cb839520c2417c0af80ed0f3e22cc631406981d20e5c1cc82c500d210e421d84350fca05142b884e70b1616342c7816b09ba3b940899077078a0f741ef90a520ea378c73186bd13ba27fc506897902aa279c31c8549134e14b4904885d1202210c05780830895044e0748069086a10e40a2858b078a0e5c1cc80e900d210d421c814509ba0b142748fe509ce05ac21d85d707ba0f7c8528e63022645c40748069086a10e40a284dd072e0e6416283dd20ea139c0b587e50b1616343ae907b09d23f941ef8e6302260554361843b214a197c6f48de50ae20e54309872513c228144f68a090a92117c43684ac82ab1c945064113872e0e6483a83cb0d76434490a82f7039640fc15884f280d30b142eb80e9154a01a408983b507ba0f640ab84e309ba13840a281550c9e1c7c3ca41558a8e288c1da8397072a0e646f181551f4e3ea47d286bd13ba274c4f3892708ba13ec20d8407095d05561da8de314460ef400983cb17d60e5c0f1827504d60e5c0ec907d1fce0a64085891f124e24543308155125509d61cb8e691cce399435e89e7124e03444a685630159078e1cb81e31c9239a473382751cc9078e1cb81e304d7408480f8fc320461af4085892683c70e5c0f1826b1fd23f9c13ac27b0f9109ae1cb810b18f22464488876b04321f2c47281990f92016477441e3872e1874841898d18f1055e2eb8113076a0f741e58beb154a0b141cb83991cc641d47d1901d03b2055c83b87c90f961dac4358c790be23f9435e84eb20f1055e1628399072e175c5528e6302260ed41ee907517d640740ec83bd00263b941ec830d20f6055c2c1853b0ac62cd483c8d650e4a275c4c889530432068e02b890682af2cd41628399072e044c186907b0bae2a9473183b507ba41d45f5901d03b237a46f28069072a41e46b2872513ae27844c88a0513da117401c854b0aea24bc20d84fb1075044e2eb8aa5058a03a41cb839903c60ee41ec83150e7a398c08982891f461634274875d1fca09ac83d810b124624bc36f86711255044e0ab80510bae078c1dc83d9062a0f7403482c5072e0e6426790770346044c86c8d9082270e5c1cc83dd20ea175c5528e631bd2379402883cb093e0e544ff89dd13a6152c2ba845d08ca20dc40780f3203a07642f888850a06044c7d141a38bae078c1dc83dd072e0e641629075154a398c6f48de507b20c5403480e9072a1b1435e907909d6139c7f281450a8e3e8c135810b12362464491845d0345055e2eb81e307720f6418a83dd00d22a9416280e9072e0e64173827505d6051425c85691f463b94731907520ee0bbc35e907909d6350c7f2826b0e6a042c5e5890b02ae2462177c14912990bae1cb8395073215c4273858d02d613747728e6320ea41dc35e89ff141a27744e9854b08ba18e420d89a7106a482441f8901014e112a173c5d703c60ee41ec83dd079601a455282c501d20e5c1cc85c305ce139c0b584dd087a3b9480e8e6320ea41dc0ec86bd0be2274c2cb888704321f44303890085cf127c1cb8399028a12e4772901d1cc63e8c83a907703b20a6453387c883c701a41d683c480d3175c1df878d05be0ed40f1847100d211cc22d85b1072e0e5417788f911d2156420d883d11b203a417382eb098d0bbe2eb83bf05be0ed40f18451154a0b1417482eb891a172a174c39707323b9473180a71e9d0b9e32f84c30ce2240a0f1c5d7077e0ed424f81e305be162c16280e9072e0e64144814503e612e4772901d1f4641dc14c8a6715c64322162c09b01ce0c545ce42af8b06162c205415d876e0512069c9ed01a603444dd815d12a509ee35e866484f310d41f6800f0f1905de07586ff0d3901a603491270c4d055e02b88e482ab0ccc1de8beb000e0aac32e80ad05ce193414940e982aa141428385d7076a10ac20e800f05be142c28485a70b5e0e5c1cc84d509b63e8c7318fe50216247c49380e902ae14ec3d690770cc209e449541579246055c098890a81d31424285839902aa141c282841d0bae0ed4215839709aa3e8c26d8fe5001e398c085892706ce407426c9079099e03a44878797217a05dc83b830d20f60d8412bc725125d05de1cb83990d7a1f2483a81cf0c09055612b815507320e5426a84db09b2419c28285090b4e16bc29f827b02ee2ec41ae821484f70e641ca830d20ca25bc4bc86bd0cc2418c4be85cd04f31bf42e5425782aa0e641ca84d509b60e5c82c8fdb09b2419c28485a7099e104436384411e8a05d44bc8403206a0e2c220874312b61dfc2c8879d13021a4c0764061872a0e641cb90590d8e018447e415587320e5426a84db072e41647ed815508aa05847a2421d90722154256416b89ba41e206ac49f052a035406986890d162b548938a5a812b3b4c1cb80951d9e182c191884f0bba3a6204ac397019a197404a85df002a0dec74c849f02d6194c306821d1dad025632e80cd072e) (ReplayFast.packedGroup 6 0x304053806111e2240c38b86df120d019e04586db08aa114c1cc83950882006c2d7842b1e8a40d411e84331db6075c64d81131cba0f9c62090670e4a019c39589ac80cf1c9464d86db0e2e2f6403389cf1322179c50441138006029c0ea8746811710ac0454105941a27cc34b89be81eb28344d38631140d022e204801b040a022a048cf4d046e08f40d3903c811703d404585af21362972045c091003603d41ca839920d211547a284531ab6022c0b08fdb078e1454082810106b6025c0cb408b8812022c4b94091803603d40488513078d02460a7801b08120e541cc906922760244833808b0262044a045c08b1265053e00d840901ea16bc1ca839920d2114c0af83c708de44ec04890670116044e4a189530d222532048ca0513e20e541cc89ff22761a44833408b872a11541cc8f4501ea114c23684410036024481a83c707160f9c67f84331db60304053808a8123153c1ca83991baa37441cb80030b8608f4663809122061e043eb8893037a18fc31e82d50aee0d1c12f852d10c2211440988e106420c941ab89930c3e27d2086c131126d03d6229823a81db07640ea901d032240fa075c0e70492102a041c1b9218d019e3928399072a40d40e78f45047a1bbc4d687d704ca092c640837506ee0d7446f81f713021104041840d00ce241a074c20f027d02f600783ed017a00f2069c5db0c9e1e542b585610b59034600783df0839031e658871118f102be1ca817b0026003c17440898b6216dc04440a1812e0022044c4c700f70f641da846d232101a611e903480cb001c04b83ba8077027c063920906f247f200dc0e9003602bc01d80e900361034299840e807703a400d80d10076178400d806901d20e541cc80af055e10342078089089a2cf429f807b1b4a2cc42b090671e8a351c310862709d6404c1178b071fb62f54050806480f70e64034839520ca41a401d80e90d1e01ea057c42f084a1f9418b40898baa0abc206840f089a14fc5988cda8077006c03480e9072e0e541cc803b0cbe034c8348b351aca419c057872509d206ec11d86d3089a0efc4eb8089062a273c4f684f7043a0e72069c01b01d2034201dc01b01d200ec068c4dd04760106206840f089a092201dc03b0082042400d868f1aca01a40748395073241a483180af0e4a17342748c3d0476172c06985bf01920b1c90780fe807701a41ca8399007613843dc90628077006c07480d1047601a41ca839920ce41b401d911a81a301a41ca839909ce1374833408980360abc07485470e9e103400d4041803601a4074839507321a3c6b28089008241a48319065015e1c942e684e9125e034411d85cb01ee03d435f86c113ae270c4c0834501a606dc1598801100a03ac4e783bf081903ae1ca846307a1034e4eb8399072a30f47a29035047a26b40dd840f112e113459e8d371db6068c4a94041811201a41ca84e31fba010488d40d1925e148c506408981be0224057c01b0d1e359403480e9072a0e64834906309da1c94229858f055e260461e921b1be627843e38f450106241a044c0df00361a3c6b2806901d20e5426e823b1b4a2f54020911b20de0d347a34041803603a426e823b00771244207401b80d20e5c1ca8041099e01a41ca839702f6138c7ec84e120be006c01d905d015e0e540bd83970cb230d482d86bd02ee0ab41589033047e172a01dc39500d205ec27084dd09c600ec1868421046900ee1ca806902f6006c1cb84e120be138c07490610076359412b403b904e08ac093401b80d20e541cb817b09c2417c01d801b09760c346b290610e4a02b47cc89ed0ac603444a9401b80d20e541cb801b0083416c2e685cb00d20e5432e817a80370e541cb806920ba02bc01d8109003601a41ca839702f613842718fd90cb214c438e80410e0a1c2c8198f9906aa0f1408585911cb60c143d8403b803601a41ca839702f6138482f84e31fb2137407484cf028a00ec82e808920b60f1417181571e8605843804041803601a41ca839702f6138482f84e31fb2133c3a887092022073c0ea8e5b001a0102057c069072e0e54830905d02f6138482f80e900f73594392807a81131734323915480f7178435e86d1141900ee074839500d205ec26e814508b6006c1cb84e120be138c7ec803b08423e64085810d046a41846b28725140a273c1e98821106e01ec4eb854b083501ee23683c480770e54034817b072e138482f84e31fb20c3483080cd1f32359408587251cb6462c069401b80d20e541cb817b09c2417c2718fd909ba03a42678157003600ec0a283e300f6396c6588f988077133c034839502f60e5c2718fd909c2417c0ab801b0112193c2ea84bb0e3e1a0c345876107d200ea044c0eb00f71e7c4598397072a318c66e90608077396c0858f98803701a41ca839702f6138c7ec84e120be055c1df83cb09ba03a4267905d0036396c6f983e320b6378c0a286bd0e0232f42a389dd02ee057c45988ab02121ddc43385f10bd6073c170845f04be00ec03d89010106055203dc395072e3b6405280af00f602242da89a6815f15fc1cb83951b923734001844b1082209441b816308360dcc0a7805e80770e541cb800b007602ec0b08f4280370e541cb806920ba05ec2718fd909c2417c0ab83bf09ba37246e680e9099e006400d814507e203b42a38c3506023e6451180af0216))))) (q (q (q (ReplayFast.packedGroup 6 0x317c90040eb806a0852073c14d061221ca072c0031119038e18780c481a71974060c2a703bd02fe102811b047102d606084670b9e157c1e4407b89c2137426a85db097a034c03d81448163000c39d40af819a197427186dd089102ae32e8090812b217c90940918ba6172a047c5230c09023600184368117443c3ab403d8a22143401e408189c6032c24b40699da23b3404a8ed480bf1834292838e80af000c3be404183ce040201bc00309c900c602781c68037033432e83930791000e00d815d008200c40bb8543006e000c02f839502f6006c562804100ae02bc63f82e880af000c1cb839900be0e540bd80310036455c83a8ac51cc6073c2eb87330c4a40740bb8217079619fc88f403180820e54001817b072e0e64018805f00d2398c00d85d70e66455c80e907503b2260c02b862504c608bc17480bf11dd015e1cb8003073201a4731805f072a05ec00d915720ea1ccc80e81d90082295c3dd88ef00ae40fa034c041072a000c0bd805f0b762b1408980ef1b7a162c3404057815e0ba4001803100be0e5c1cc8073042e089c374901c8083000c1ca817b032e000c1ca817b00361e645988395000605ec1cb83990062017c83a85d71a8e2aa431285fb2039000e02f8da50006015c020805f081a103c229853f0ec6026a033ce531cda074c725400387320e540208003206a069c0338241048a0ae406d824d027d019e1ca80410732000c81a805720d2017c20684531a7e072c00d83c7047e096c2e590670ca20db40334003836e01041ca83991e8a015c834805f081a114c69f840f0a32110401880031fb62b84004815120ce01a446f80ab11120bec85e821304c6092c1618217072a0e640d48295033a404a001c05f081e1464206844107320e54020803100060ac48338c870cae025c20282fb0709000e02f840d088200c40018161198d01a61ca839920d200c4833872b02bd015e02f840d00d2026c1ca80410732017c7a28453089a11040188003081e14640c281751fb60e140b0874305f625a43bf8cef031e1ed476d88ed00ae0502034c05f081a1d8c22684530621019631480690c4d010602f8da51716017c20780810116023402f804100ca12dc32682128117023402f840f0082085425b864c810300c4047839900be02344d480eb089a114c048899f1336155c39c820509be14bc124895b011604b4277850f0a2205fc2be872b1332269c48980811359024601884e309162f544d1831112b615a4086408f80be1034046805f081e0194247862722362f62046c05f081a03b4226824909aa0b72040c69101c6118c269407788e22e62034c5cd17b10196105815480b7004c03b403180d208dc02f805b0062026c07380eb081e085422982890c9900c602d803100d2006c5628081012228dc11b81c9072e0e6483a903f1cc607544c586330c6208544c3899106aa1bec639405b80d2175c040805f0c4100c603485d70102017c310801b040a017c034801b158a01942eb808101620f6408283bd0972051402d8125012228dc046846700c208dc0e483970312123c1fe80310b1202d432681dd02ae03d4358808f06ea0dfc29b89d901ca0642082c4670bae001c1d687070af203863128621066e02d2058c05f00d2006c23385d7046e02040a783b51bb618848d5864d042902461c5806900be006c5628091237202c2030c06500c102c6101806900be1cca048c01522ae080a040c06901020414048847100d2065c324409184de13f2040c3dd01c211ea034c08100be05a42068237072a0e640d38da505a601a2040c169046e017c1ca8399034e369405880810e4a02445c5806980d23d12040c05f02d2369404040b19e9608f481d408182d208dc594805f081a03e40b38215081e05e40588c77072a275c4c0890701023a1c02b8df512a505a600d8395072e0e6482c815d8cba033424e414f800e025c1dc413184521cd2089c3db1bae2b92076c05f081d03ae02f840c811b119c0328de30db21b5432a82ed077a1ae425c816880b7032c02d859322bd019625a83db00ca22041da406181ce03ac124845302b9017e02f81970225017e00d8113158a044c21d839700c20e640b58e6320ea053c3e382e900be01841cb839902d603b4089405f829e1f1c00d816b00c20ba4089817707560ea41e5839707323b947318f4f0826000c0e780250eda1dd4881805f079211040b8808d026223f2076c0ed11dd05ae00d816a83233fac7f386bd1fd105ae0c8846d00c205aa0c8c3c30322044a072c0e501c62582089c11308da006c0308395072e0e6482c816b829e16cc102414f803605ac0898457029e0f1a0cbc01b22ad06461d382dc82d705ac0bbc01b078d05ae0308113072a05ec1ed843905c5058e3f983c282bf1c944d641578c7218cc50441558cba0334202414f88ea0b72030c0610227006c1e4410580360f0a060c4bd0c9e1252047c925125e18c448940618812018400d8204811719543ee8b3a80cf1c9408289f90d2a270a030c45300360f1c03083e704750186229801b00ce0f1c0e1806119360e641ca84551e8a0e2c1e5846d0882000c61f8cff0b7a10cc76d80c1014e23c4047890117b21de447f87690bca0092030c399072a114c00d8067078e070c22a8f450716022c36d840908da1a840eb8cff086215ac0308eda80cf114c033823a80c3) (ReplayFast.packedGroup 6 0x63c366907e82df033432e816e87230e4482f40b184d603341da80b11e863c6c1e48f371eae0ac4304814f0faa38bc8c580ba816309ac1da807f07a6012c7f680b1208d09ae1da859f02ba09ac7aa839d0c3909ae0ae865d019a1d1415684cf076a09ac13a807f1ead09ae0ae865d019a1d1415684cf076a033413582750d0e3fb21e0c23d0c12015a1d2c3a503750b4e0d382d303750e9e003839789c62d1c4b2915f08a60e5c1d3824885a708dc220824c830f138432a90f105a6126429a840d078248340c343a5834e11041d243d585620a221e9c60907a309740e343c99e6e031479443bb9f8603147e740ad8b6221642a080ac812b081404a82dc877300341d942218442133203cc01504521ccc03c916504e611da1dbc0cd0cba138c16e87850a1a25921d1c2ef07450ed603f813907520c6a118c23108b105be1c9816e875b09bc7fc43ab979200da1d4c3f3075102c615880b08753183455f41e18cba03343a282c1057212c409f82a3060607820b7c2dd02de0f0215ac0cd0cba0ad21d3c51500810e9611b818e874322b4089c1a319021af4392806d0226133c35191f6873f00541d7439d82ba1d54267839b855a09aa08fc5a7023d041604b810487330a645ab43978996457a059c5c9016507ce2d281f2834b175c0d240db848a036a015c47d00550e5625a873c84a7033412943918caa1b82170c42b0eb103be17080ee818b064c062438b894a1cc21bec2391fa90d36026834c868f013c187432787ae11048c3431f9e6609ac7e541f38ac207cc056421d863e09d47fd8e77043a3ee218fcff91f6e087473a430f82d20aca14ec4cf064d096e2289190807b001c01e40238216008a062c3450d0e0c7c12d853d068e031464280cd20ea3eb487f8eef009e11a411b8169042e1f3c3ed90c922ba422414e908a818b0d14343825b0a7a011c0b487cf190a033432d8fad061e11a410b90c9018a422201fc03f1d410c7e12d853d068a1a1c524831f06f90e2668a84dd013d096e1c4804f04b50e2664286870a7a0d140648fe721fe08dc0bd835520fd0e16024856e869f149c1a78326807f462c71e403d807a00fa1c1c527009e11821b2c6ad093e0d941de408f812e23741f4808e86fb032451a436f809210641b742b580920ad21bdc16910950ad60028833083236c490182b486f3011c76c43738c0a0f2c2114371800a30e21b6c3dd0aa90dae251846a86cf013c5e68d3a86c701340228ed8868f1a1c066834686ab025c88e4347868a1a1c29e8363009e0d9c1aa804f012e04d41998f47009e1ab424f9199068d0d9e1a286870a7a0d8c027800510661e9c1378447047a063c52443639912012c04b826f06820d8c83a80c9026a3f9c82d82b107be041483f417b80aa05ea1b2c60b09250ba6174920086c70cf41378e6486c3146413d4337899e0cda1afc5af04a90c160e9830486bb0ab41a040738af601ca1adc5d707690d5e2e883b486ab0ccc7ac42d9954a0b648cc434f899e2b1216cc49f05b104ee14c813a81c7196c071434d8c161f521a5c30f178902ee027804b192500f605d803c84b700043ed865b061e11a487f8217046e424c156825b05190d263f58210868f0ccc000884b1c610d1661e81b706890cee025833a823f136c08f8040868b196c1a242cb8596121a1a2c30f08d243fc131824b06ea0ddc4a0835f051a1c6c15543438b4e010212dc29504b50d0602580b0837f0ba40df433f8956095a19ec1d106770ba43774337856209aa19ac04b066705a455d40eb81ce03ac0f0433185ee0bcc18480db03fe228a104c27d04110ca606d81468433303466f8451043203f45f941ed848a07b2193c48921aa070a192c1350d0d022e045846082d70e240ce8441109e05ac1e44323851608b45f14321847206a417d90bd16b90c761c4910f11490c6629284d6862f1f640ce4315859205b2138cbf3048e30341388d3100110c4e0f88bd08623302c0ce430b8c961f0a182c23d00ad0c0641681e285ef195c3a4829285c3032417042cba1aa075a0a9c657059613ac0a985f3190d0bbe85381a885d713840ae42e982d21f6a173c1970bf206a2170c4eb059619e4643400380061dea16bc0030ca50b5600184828357000c0d542c580061e9209cc00302710ade001872e8567000c16b42af800612ca144c003072109ee001831284eb000c2fb426f80061d32135c0030ae5097e001874084bb000c2ad425b8006154a12bc003162d093600183d4847f000c5f3406d800601b211cc00306f908d600185208457000c5ca421d80060d2a0fbc0030691079e001834283c7000c1a041d780060cfa0e3c0030679070e001833a8353000c19a41a380060cc20cec0030645065e001831c800b000c002418f80060c620c4c003193105fe32e825c82f71f6c8ae4179801e2b141ef839f078902860078ac507be0f14050839e82ef000c19e87d103a2166c0a740b5800619a203dc07b016905d620c8049094d05c6350816b899e22920b4c003056d058627c90e082bf10641c792031029055e15880e482a3074c072414f83a20392081c0ff195e040a0a6c383190d04b632b82c90e89046e328806b051e1a1417d870f0de5044e0e781c9039608dc156863a821b133c35040f5801e0f7c07a4105800e03d61e3815909ce0d8a077c36b190d03b626882b11962)) (q (ReplayFast.packedGroup 6 0x84343919700f60054031848500d2408c8438e69208a18240bb406980d202bc0588609019d01a601b804700d23afc0bb8e1e80c703f40ae403b8072000c06883df097212d412982e3017a0e541e140038cba446c0368085007645d40018091090a018a048c48520bd01b6042803b003645d400180cd0146463403680908147006c066868701fa40340578f952076414c45b9054810b465c01d801b019a1a1c8ba80030cba462c00680fd01460214242902321063ea419f8eea814740340579045019640ea031ce6920fe3fac84180631f51024681d9053208a395c2e28ed4810b4064770905f083e41b2001c0030cba00ec00d84d509ba024406686870cba034c056814503e62e04661406d89ba00e40669185231a091c3aa8219010a028a001c65d0076006c88d800280370334343801a800700ec00180cd0d0e133c054806d018e02fc0668687007602c418d40c780760334343865d01d6031c0be8bc902ee3902063d0811cd63fb40e983cf018e3eaa075c04f011a033432e80eb179205dc72140eb809e0ac417481d3043901b601d80cd0d0e02a4267800300da02c418d80bfa04a05f47e1406d819a00e48c584cf00761a1c32e80bf019e05f413a806d055a064407582a1051d033e8408fed1dda074c0a140bf809e0234066918b0d0e02fc7be8eb9159645d47ff40bf809e0ba40e9860b056a3bea054c03b019a1a1c07e80a9200a0d1c80740a98076000c05f80cd0d0e03f408c8203049e033c82080a91ca207645db4119877e05fa067c03b019a1a1c00180fd015e1ef205fc03b019a1a1c8c580fd017e4014807807f1d7502fe0668039099e00ec343865d017e411c820827500da0ab435e828f20860a8407540bf819a1a1c01d80af2316197402780bf0a56033c0ce81a30352057c2308417082a207487a8ed11d3233d467c8445079a027c1fb8399101e0bf438c40bf819a1a1c8c58f971dae2b2c8ba90568007061c0668687017e006c0db821b019a19742678003202204647e040bf8072465c06686870cba02fc10282dd0726484c1e183eb172502fe0c380cd0d0e133c05f901b20223f0427f82b1116a318a05fc4cf030e0334343865d0007000c7ec8fe3179214ac3928275228e0aba001c2b1017e013c27f82e90006074c837418780760334343801b019a1a1c07e9033068e40f207ec0cd00721d5407e8270818f0ac4063417f807213541c4417d856209d20a1c04705d1046602782e88203075402b40cb82be3b52058c60b195102be3058609208d02ae304903c81531c94823409f8e4a304201dc03908aa1b1c2068535013e11e412484d507860f9c90d803a81031734189407f8832033a01cc07f09be0184066865d015e020427180390892040416e80d30a5e0882040c119016205fc03f80af0152055401982fb0fea146404080ab0c12146411c8037008e3a42055cf15056e3a4a054c0af02fe02c403f80cd0cba0554019918505f61fd428c808104f602a4048851904f60df413d804b03c60cec3d981430fd207541a982b71d6502a67be82b71d7102061138349194d010611581c6807301fc33180cb09c602bc0fd87a9074e2d1c4b2854d049201040408c21007206ca04ac047006d01fe05780cd0f12197488d80ab015e0ed403f826b1e3501fe1da80ab015e01fc08c8f55030e3c2c79b8f511e86033415880a91c5e00348c586f71d1202547a98611099e078208cc65502f902ae0558251015d02ae05780ab023104962fa8124823301fc08c80af076a0bac84386090f823bac0228036823301fc1448119015e2f24135c0d3076d046614483b5015e197413580cd038e06a43ad886902320ab4147826d052a0edc7f48fe71a163dca08cc1c102310a26057807f023219740ef82a7066e0252135c0af023219741da81df054e0edc0b78fd883c322d465e4119876a05fc08c818783c202ba0bfc65902fb2fec057411987a6411a057c17f015d01862158060815f0334057817d04d604640c38f30823309ac06680af02fa197403f8289030e3d2c88d80cd030e3dac30481191ec50a26135817d015e03340c380b11e7d09ae057817d05de0a241a2826b1e650bbe057826b02fa01fc144865d019a055417783091e460c7c88d8f64863f0ac40db868f068220ba144c0af02fa01fc144826b82aa09ac019428981623d020bec0af067a05f414482eb05de3f22144c15500660bec1b0417d815e05f418f80cd0cba08f4144824d055a1104149826b08210c7e19e80af02fa0d140b782ef1f9505f619e80af02fa0c7c1e9900e863f02bc19e817d019a19740ae87450f42133c156831f04ea1e842cf839d1f910cf632e911b015e0334058833d02aa061c01982ef05f614641ae804b04f60eb21aec27b1fa90cf6058807f015e055401982ef05f6146411c80330a32055417d833d04f60cd47fd434198ea0a5410b828f04220b3c1c3824a867b09ec7eb424f9aca093c39542ef815e03341cb426b85f6146411c40b18cba03343a282b902aa036c0d340af815e02c205fc27520c102c61da80b11e523f0c1ce900504d6408c270835d017d09ae7e1839d200a05be158834081630ed413580b1067a3d0c7aa83c909c23d5c0b7860905dd0cf60668391067a3fac30e83bb1f9e02fc0b782ad10550cf6025825d103e01fc0b784e1208a0cf411e83351cd2) (q (ReplayFast.packedGroup 6 0x1b407e8161018645d40698bc91005030e010806d02c203f409a91750186034e163880b10ae16fc0a280db0645030e5e48fed01863fa205cc34d02c213448ba82ff00364212044c089004204d4343806d0172012c1d54089811201b401084d122ea006c17f812a811313440108135073605b2036c06d0112069c0dd814d02c208dc2208f5d049a3d7a044c3a5011201b40698097190e2dd2069c12d021e3fca044c06d074a058404480c905a63fd2044c06d074a0584169810f1fe900b67918f69058e00b2036c02100da04d4164865705260a041988135062901b60368021064a034c7b581350112043c0dd865108a614a47b38d3301ee2032069c021064a034c09a810f05a63c8a069c13501a6134406f81bb05a6114c7b484a10cd636d407bc41307960d7c37840c38a52161a036c02100da0e9407b813501a6030a087c2c7039616fc1078147021e040a061c13501861f643e781190b7e0b1c08181cb04fa073c0cd829501b60a2a08cc2b32001030e7fe85bf058e030c08180090482072c13e8b9081ef008409a80d300da0e9407b410f84fa036a07bc021026a006c10781a705a63ffc1638103039609f419440d38ca202263a282b9034e036c202406d864a008201dcf6b02d63d52010c06d004205340b08f451e9a3d2c30482d310063d0a010c0210aba0222010c06d02c200ec0a681530042157403980ba8077157409d8036804300ec01040c3841e032416380f7018501b60b0810f00da022408c80d307620aca069c80720c102266af808880db0534087816101a601b408cd0590052135a036d1750232012c09c860905661e1c036819710ce416c1d0905c82731f7c8304119a0be0c6483940d3821e0584069811380960c3c09c908681a7043c0b085d70d9601cc8ba80d3033a06a40cb80370ffe219c45680451dda3b9c0898ee881a7182c3048119210a420402280d282a716fc06482c71016090408181cb0d960822087c161021e05342ae820f034e06ec11b8441031e054c0ac8fe082a7032416380f7a34a03da087c161021e05340a9906905a6419a0a9c161021e0e940d381bb02a6114c8398fe10a52483c304829d0341054e10781a70376114c907815302b30b4c7f1415381920b1c14d80f78652072a05cc0c9058e03da03bc6f500ee02e209dc3a9027505160e581ed0399050613c843b045e2cc4312413b8c123d5a08cc1191db104ae84287df211d03ee0238e8a81ef0734081827d0256169c28586748073000c01c86a10b9a07c45ac83e916d603ec07b80430c06462c0c141198c1201cc77641178c12182c735410f81fa175c215809b0dea19c46ed40f98026175c2164089800617448ab91870112367200dc04b0035034e11a810f006d0346293813a81730b8419786f480c7018c3f840a788763bb2045c04f06f10106305860920f500b63288744804f000c0b08027205200b41a3901c805b009c8148609187a0f44795402782c2010404580a7004e02c41c1844701f1009e053808b017202c40168041069e02c40a9804f07061ab43ab81e303ce07dc068805d08821114221844709e2133c3d98769212a15446918f051a3e38a479683c310b607548dd887907961d9c63c84a9004e045c0a040a7811602e4058802d0082409479480d3023239241ef800f014e408c0568fc30dda107475f849f17ee06aa08cc04b06761d5c0ea84cf22ae407a045c55d0082022c3048f891e66406c251804b0c5d022e2ae8041006e012c7998f051e4e14a41b5402d805a0fcc05c804f0c16022a068c04f06020c9a053c00f07be2b140ac85a1078900b602080a7005a02c405c80d2805b00b408c81451e4a034412e85a2828b14a40d381bb046e11040a68145031e0b4c79841459eda3f247e088df187629ca08ccf33201e0e947e5402d805a403c06881078c1217fa016c0c90012069c0dd82c70206114c0e5802d020d029e02080a70c1215741e88f28820f03240d382c70206483c13e8106814f403c8128165014d010661e80b10172010418d80d28083057461e80b106ce30f481280411f860514056c2b109a204646fc40418192431c056804082bb30f405c80b115524014027808a82a73ccc72690250ffe111c11e87db112618f443c81bd0c8240b40e78a36828b1a3481140ef82a603ba017c515005e04aa0a1c4a30b7104666218c6281fb1eec1398da081f33ca479387731e0903ae5818149159d034e7c1836b2021029e79990251c9a020c0d381bb1d9208dc22080a681a33dfc251900281970ddc06540cf845e33bc624805a81970e1c15d80a8818f08bc21980f90fd6314a061d1a5059a07fc0e44073802610ec16f822f00e603e205fc3750702092c63b40a7808a029a05ec047000902b60238ebe81530a9454840a7814e1cfc0fb4091812233ba051c04703ad019690d80f9086608bc03240758b3a01d2048d21b086603e486f822f010b193403240818a5204da03ec2fb0a320ada03dc0470292055401981e305f61464635406d909e0c72034c4cf0882182c2138359093e104c1ab4063a17a1e1a030c04d00f9008600783df00062b1401083c480770b4436540218b1609542db802080731a845ac86ab0101008628585af0185006e2508370800700e400184e305ba006c22a81631b49006e00184e30035000e175865d019a000c03090c70076) (ReplayFast.packedGroup 6 0xac0348185015e04c403a4069801a01a4006849f0056000c02080b10d5a03fc260809d0056011c067808481ff03fc04e41178c160214023809c81ff00342eb802d008e013c0158eed1dca160475f8ee90a520e2a060c2151652062a015d09f030a00ac03280010032000c61e855d002e003461380c1015603ee30b8b4a81d32fbc000409d86f6000200dc2f1003502660e282ca810b1824776407b8962089412c80e8803f2d4c6ec40018002016c00f81610c123962000c3b90001016e0b0802b80ea12c411485d90422084c100802b065a07940d782a901f500ae2ec822917ae330a00fc00d0001002e04282128003058403d800b0c12013404c804b000600ac013807500ca00048348fb304de423488d86511dea0cfc650400180f60264025860903ae1e4400088a70f9e0584005804d004e027400f917500b641c204ec099009601ec3048005004e0cd40b0802b0c2e1d947de815b22e5026600186090056002c03a81611c6a3d7c03281651d263d3402386171e2901ee015800b00ea058403280c10c1239640b2903d0132413c03d8c268133182430b8f9680f70584032807b01e100ae305816100ea02bc005813b0252009c304804b06660cec84081cf0b9a00ac5e486a107d237cc2748230805705bc643908680170584005802b00060102015c00b0c1204ac0b080990012462c001802a813305840018e70801701d4005848102560584032800900571154363814b11c60f0c2c4802b0139002e24086090c1604ac03a8161022e02bc05890ed20c23eac251800b0cae1944843908509921e6c14c9081027202640738213042a08b410340998c16182432b908706ee274460d86350c6e304c5f086a701322f2415d811d01fd04e632885c9113e09fc155821303fa0bcc10b8372801705843058609022e43b483080091f56002c776803506ee0e1c09c80a9067e421209cc6090c160af415d908702822f2201ac0e7042a00d4148412b812e321c06680c900ea04ac09c800702c2182401381431f66069403290691dea0cfc8ba8ca0828718240038161026a050c0a2814102ca3f8a0a2c1a50155050e0b2907282830ac4268817b00aa18dc354413980ea058402080af026a182c304802520c104ae61e812982c2045a087c2590962043a089c00d0689043e14180a7860e1512034c0c5004d0136034855d003a015c01280a7009a0c1484040a78aba013c7ab4069806e00963058069004a15747d540698c16007402b81d300d2059484040258aba009402b860b000641ec1e384cf052e014e8ba9084804b007430580a107960f642ae8057210239ac19985d72102015c598884b16ca1dbc443802503d618b4374821700a6029c312406983a6074473b401da2ea00740018fb30aba201c7d5401d803a157484283dd05be3bfc0248003211e0f1c03483c4803b00742ae83dd00ae074400187c9078e1f4426782970082071a00ec3ef000639c473d84a50aba39ac1f780030d5a39c200ac01505ca007207ac8b9081d031e24f830d208501960488a0b018e1c7c03240f18c123b5a060c047025102ce2408f99005204dc82e4093838e2d9412f8f58811b06fc4e682c481172be48fc4087818a015e0068026803f18247d0401b85ea06ba006cb0f001a0a9c00d811304520b940498cb500d607e40c5401b801a1944060400d836e08a42ec800d0422084c184801b003e06bc01dc2650495007e2ec829f021e2f8a00dc225045208442ec8243040e0a7c0d781f903be02cc59884770e51003600687c10006015c05d801f0076021c5a981d721aa3764842801b1ead021e29381e30d5a20b425084a315f23ef43068db0807702ec0208036801b1764114800d030203c407d81b4803f000c3e080570176022c043803b04521f0402b80bb0bb20054130801f192a0a8c0e780f5061244fc11b875f0379021e3e080bb036e021c01dc02903ae4354095803b0c1a41c42ee8fa08117000c3e080bb01160e7c0148f4509ae4162045c1b7010e41640469068810f17641148261003e2f8c04391e680af08a42ec87c1000634641d9821105f6039c00a8237053e06bc0e7808b00ae06f43ed884f0bc6000457c804f1bb23bb202bc04100ad022e0148139011604ac305803b9f3200ec82e41399db60adc7cd412d8c22071a095c19d011605a208cc525194a44341ff4113843e07d4049410f84d2076a082c42b031903ee5f1864908ee16c40ee8cc281ef012c0238e8681eb08cc0d840df809603ea06dc6050a46010a069c28f035a0a42061c69b0281019e03a80668173000c08240b7800603d2044d00700eb2aa4010406d8c120c8202dc299016d00ee5e68851177100e603a846a805b175c009843b19de08bc1de805b0c5215a419587208043009c001814d007200b47ae8039005a01b47a781611ebe183401082b302ea3a2c7a78f5f0c1a068c87a8809013d00e60b0802d00da01041e8402d804201b401c803b0112013c036803902c204ec010803b011205ac09a83170059022609a8f1b058e072c3a281cf0ca23d4c3ec87ab1e1500ee0108135025a0584044803900da04ec05c804f007502e6036803902c204ec04480390042050c3f185251e29022601c8021026a01b40968f5502c204ec0a18f0a807300e4010806d02c204d409681128073022401c8089004201b405c8021026a)))) (q (q (ReplayFast.packedGroup 6 0x3c0168033010e3e8429480b7010a3e7a037c8071f3100ce09a800f005a12943dc800d00de017426890d5203237640629072805b02e4019800f026a3e2c06681c500f601bc29484d1207a0d5481d400f819601e406187ef017200cc0038501076600b4007900901a23b42061c0b9000e0ebc7c84079812e001c1b280cf0a0200340658097004e031406a84a50266074403c82571cd6030c77640d5800e0ebc83e405580aa00ea067c501005a1604002402d8e2600b2065c0c7012e001c05c83650a020112063c0af00ad02e603a84b104b20a1c112813f06120b04122851b051a067c10640b7812e321a05ac807008902ce07b800481630b94013409f80960012049c0c9019501fe04187d100fe413c23482172192038c019407f80a243d4022807f013e20247674011852a0042000c001012502be00082e68157000405940a780020402052c00102a1027e000809e814700040ab409d8002046a04dc001029d02660008176812b00043c3409180020aba042c0010fc50206000825e80fb000452f407b800204da03bc001102901c6000846a80df00042134063800208fa02ec0010385014600081a28067000c8258033008a149c028804f013101467c980511da6017406490c680bb0004031806f1caa000c8258033008a149c0288ed30026013c7e9810b08c201742208413237205843d78203027a049453c405180063e4c0008033008a412c293806f00c6014402781490bae321c82a83691fa603241b687af040611841c784410d0e2c0c09e83f480df000401980450bae000c16c904a80c709443e08ed30066011481c8419000640e482581c50ff900ce019806f0d0e018c82b406fa09604d4280903880c7024476980470066412c294855d013100ce0488ed30066055403e8f92808b003c03d4023800204b2007c00f200a01bc038400f810240cc7c68193010a410403182992086176c011800f0ca23b34728820303b203540a480490f1e03640858fcf160a0114065803480c700040429041010240cc03b9043001e018c728407780020214820808120663e3425282db05ae39448228a4b00ed021604090331f1a17441ee9157099e02146af9043094a0a5c8cf81cf108e1e0c30240859f1a0a646af904280df0944819808500de410a042c07b00023e34255831080df174c8b940238002431c3f79041160a3e343288013001e39442ed80f3038e40143b887d103b21fc488f802318f20a5410b80a5079615b4037872701720ce4342828c801f02148c580011d9a003c042838d207e176c1ef8aa52332159424f84bf084e133c1e182e30089021600085db000602dc8cc903f208a127c2dc8b04810700040e3408197120004188407b800640fa038c071208101e60008080808b0054022800480ef03bc7e74071800640fc03883b91ca101c60388251206501c600083cf17120e8a034c00101c901060008070807300040cb40159e0e00e479b80031e7200543b98f34802b0054010803900823cda01cc0531d0a020c01c8f3480a7000404a40158ca2014c00a8f3680a7000c79c911b013601dc24f830b0e1e1c6c79f861b1e8100563288b2700063ce40298f410bb619447838f3b0b2a171c3e8849f233238ac00a802704061fc40ec80f901a9014e00080031e720c3424f852708d5012600081a88083000c79c86ad00063ce42528f06807700040ce403980063ce478384a30002000c01c8f38806f000405a402b827e368c05440218076000401b802b1d1e012401380211e7a03147b4800302d63d6a015c00100423cf401380c51ed200640158f610ba200dc009800307ba46e439b8f5b032a104c24f920d08820462015c001005600ee01d80f3003100ee000803708523a3a01bc01b1ea500ae0108f3d05ce009a00dc55d003300047a480031eb61664188401180020622002c0370003182c0b080010aba004403a800100ca0012008c00103260044172807b00361a1c002c019184e02ac0788047000603ea000c0050002006403d80ae800b000400c8075015d00060008075021e0006015800500323f3c0008f8d02161c4c1728ecd0696028c0a48295022100ae00280191f9e00047c6810b200a1c4c76680a302921e4406b80d90532031a00dc105004d006630586090032015c062801b1f55006600c86090056015c00082d5109500ae02b80c500363c52012c3510075006602b80050002006450584550d8e19bc9058bc3042a084c11b821701d1006e00680270056006c00180c50002212c40e884f00822d6c3048005004a3f8a020c0050c123fd2015c0c50006006c00081d110961dbc63c83cb0056213c40e809d036e019461e80df16b603da015cb9d0a3a10ac29f876306b5006e3058003018a0104304800103a203140028fed01da042c8438a53166a4212002c053005600140c280ae800b01d400d802b101601e4034860b010a18247d59061000a000c1fc80408037176411482e5096208441098247014e0afc00d810280a7182c000800d0056009c06281d10c123eac05890bd0f92014a058c7d303ce06f433e808480f31fe403a40698bae00ac0c28069015e01d40f485cb01fa01e411482610ce62f8a034c02b00d2061421d8085001a027405840698bae01a41de8013000e2fac01580cf0d0e02bc08b80b0810b013c0238084819f01a45f5807480d3) (q (ReplayFast.packedGroup 6 0x840118011070a1dcc01d8083109e1f443ad816100d2005475381710d4a3a82008c06902c20014023858100223bb2011c069090a000c0118ee48043000c0108083000200c47314021800200ec4278161003629cc29485271cd5007e2ea803480331c9473c401783a20232008c4a3020d002e02b8014800300540068027187a00540db80bf022600340008211042608dc184824b070e09a4008800b05562f7431185c900a60ab400c9092802300542ae81b700ca003400880170011004600a81b700ca1574000821304220c241258387166a175413486230e3e004403882950c4a19445938267004a0bec00d80090042007c1f38043021200b401d80490f2642f406b819b03a61e2a016c003002a044c0008211036e084c184824b04d21754311871f0036019417d8025070e099c3288b35164e18942ae80110012008400f85a70a7e104422082370096063c199816905663fea00fc4130aba08ec0938453008610441e58519005a007c00a402d807601043db90db1d0d00860428087005e1a7c11d40118ca22c9c1848003002a00340db8277059e002401e8017022a021c2624001802a044c00181b7017e006c10b8223005a030410a837700220a1401085d500021c7c30f80f48043012485e90c901020082008c217002200540db80bf005a03041bb82230116085c02980770b9200cc00a8083006e00143e8804b1c6500ce00a8113036e01940dd844d08a6059c0198b3100da020c11d87d107ce04840b9403387d207f406d402d8446005400681b70416092c4a0805b00a9007e025827b056e0ccc759401b802a01f400d808f001a009c0628fab005a3e940308e3907de3e6402e90d51abe007a00dc08f005a00540068027018a006c01c8fb91f6e14a40198441037500e600a800d004e023c00d8063009200e401d90f5217a4254375803f00de30f404482fb0a52319403c4089802a00340db8213042a098c125805b058501e61d88f1280df30f40378e271c7e0f5471b406f80ba43540868df8807f00540628081187a3c5200dc657005a005400680270036020c03c80bd007d006e00a865700de0c0c047800d004e0314595812300ba00e486a909501120aac03b82ad038230f400d8f151e1212846ec4089857a1b3c044408f800600b47d687b900063ec40018015001a009c0628fb300fa3e8c0168fad00c238ec61e8f0d047a1b34126407d800600b400a800d004e201c7d6808f1f36018471d806900f9023e01c9095009242f400a83ef0dd638ea03ec36f1d3d01d600a800d004e018601b8014805b031c00ac005005a01d43e0802d002a2aa405d40358ca200d41bb838706fe0184150808b00020bec176870f0d12127c03e402d802a00b2015c09301cd0006000802a806b000401a408d80020232045c001015100fe000803e8113000417b40878002047a042c001020501fe000809c80f3000404c407780020a02038c001152101be000840480d70004035405b800207ba029c001051d005600a805b000601940298ece80db0384207400b881e10340058210802b016c00a40698002462a026c087009901860008a8680ab000414540458002431a004c001001100f600086510cee0be436b8ba70686034a00ac03b187a0ec400a4033849a285c11c402d890a011200cd0950071003e0978048800f1a640244001800e140400080c9001e025c64380b1018a006409a8f711fc23f8c392852900f618643288b270092024485e82fb04262d447ee4007800e201c00c40078162003c0628001019202dc00c8135012e001c7f58fed1fb214a41d78fe703a601b40388237093e029c8cc8e408033033400780010192020c0408f1d187a08ac0278fe4801f000406480b9019a2db409a8fcd012e001c00783651609003e06480b9000203345b681351f9a06e40298eaa800300b40068027000200b400780cd006600640579062803300cc0168019001e03340dc803c8067006461e8007075e000400780cd013e3d12000c02d001a00641a2800f0192033404b80070066104c206840f01ea16142b185af0b62321c6d284ed00021a840028b7d01bd00060078019005a033401984131b4a0002019c019017201940198651005a003c0668b27007b001405780471ddd00ce066800500ee011c045402d803202e403280b9019a003c7c782e5011200647678501206a0cfc8ba904a80330b9405c8019008a013c00780cd01123e3c0648097016e413403f90350fde412401683df154a4664209849f00c2005401e8ecf02921b9401d402d928e05a43e782b303321d4c8274019819a003c01380b70032121483c90750562029200cc00f019a00140279079056201a404d81cf1cc645d4047400f82c2006405c8135001e40f428080b4801f00640078135017214a424280450a022cd4042903a8033003401380c5005a00cc00c8097000e02bc1b283af210100ce0068027012e321c00c80330372001c0578055000a011c1d78ef88067006400383af015e006404b800706ca02b4643907e805b140400cc019026a003401380b7001e02b432880af164e41b200cc00d004e02dc09a80c500aa41ca007c00f026a00b40068033202e0314041808109fe006461e80aa806700b40068033004e00ec14c80dc806700cc09a800f005a00347ce8f81010e074c7d083c11e1230f40374033826a) (ReplayFast.packedGroup 3 0x58473e80070c1e028c14a8e7b1c8600ac035400f802a0584010872d0a4a02540078037003e42f471180190332017c02c8a3a804b00540128525006e01ec00f8e72804b05840308e76802300540b08037010601747328e6b1cd21f4446581d30e4a1f240cd80111ccd008e0508073000202ec00240178002000c00a8161001a006c01380170b9219440bc805100c220b47318e71064e000c033800f1cdd005e00180090026028400a801b001a009c0b0813d036e45441018023009e005c7388e2100ce14ac0754017802e0052011c00320ea3b940e980470119008618487ec801701d40054011852a01fa005c00b0002))) (q (ReplayFast.packedGroup 2 0x1a405940099c5a0c647304007802a000400b8007008a096c5a3804d099e02ec3df4007802e001c00a80090026058400e9157099e0f7400d800122ea14a42448afd21aa01ec2e08ee8800f005c01180090026028400a800d003600042eb84f5004e00540db8c87001a080c008802503a6003c030801503a6) (q (ReplayFast.packedGroup 1 0x1a482c83851db500160008005100e000c005800702c24184014801f0155001603a8007001600247a18e5b00d20d8c002400980ea001c0b0800b0012) (ReplayFast.packedGroup 0 0x3000e001400a800d0016404c0308e5d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37029 : (runProg 6 (evenMask 217) (s37029,get4 s37029 0) p37029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h67 h69 h74 h77 h85 h89 h99 h115 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37029 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3578,Z7397,(R u1 Z13 1)⟩,⟨Z1037,Z4701,Z1037,Z1037⟩,⟨Z1893,Z5581,Z1893,Z1893⟩,⟨(R Z2676 u115 115),Z6648,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z308,Z3794,Z7807,Z308⟩,⟨(R u89 Z1290 89),Z4984,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨Z2992,Z6885,Z2992,Z2992⟩⟩,⟨⟨(R Z560 u67 67),Z4039,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5144,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2261 48),Z6070,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7036,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4251,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5322,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6272,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R Z7205 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,Z3653,Z7543,Z161⟩,⟨(R u85 Z1124 85),Z4755,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1950 u54 54),Z5648,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6724,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3832,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1337 89),Z5048,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2144,Z5865,Z2144,Z2144⟩,⟨Z3026,(R Z6911 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z611,Z4101,Z611,Z611⟩,⟨(R u32 Z1533 32),Z5183,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u13 Z2310 13),Z6114,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3207,Z7065,Z3207,Z3207⟩⟩,⟨⟨Z921,Z4401,Z921,Z921⟩,⟨(R (R Z1735 u2 2) u50 50),Z5357,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2468 48),Z6380,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3430,(R Z7256 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3682,Z7606,(R Z191 u67 67)⟩,⟨(R u85 Z1175 85),Z4816,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1977,Z5716,Z1977,Z1977⟩,⟨Z2840,Z6771,Z2840,Z2840⟩⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,⟨(R u89 Z1397 89),Z5070,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2179,(R Z5962 u74 74),Z2179,Z2179⟩,⟨Z3056,Z6952,Z3056,Z3056⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4165,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1576 32),Z5224,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u77 77),Z6162,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7106,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4509,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5411,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2487 112),Z6442,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z7310,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3741,Z7747,(R Z272 u2 2)⟩,⟨(R u32 Z1221 32),Z4916,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5770,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,Z6847,Z2958,Z2958⟩⟩,⟨⟨Z518,Z3885,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 Z2229 99),Z6022,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3109,Z6999,Z3109,Z3109⟩⟩,⟨⟨(R u13 Z735 13),Z4207,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1608 96),Z5266,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R Z6210 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,Z7160,Z3335,Z3335⟩⟩,⟨⟨Z1015,Z4647,Z1015,Z1015⟩,⟨(R u99 Z1850 99),Z5514,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2628,Z6566,Z2628,Z2628⟩,⟨Z3510,Z7360,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3615,Z7495,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1041,Z4719,Z1041,Z1041⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6668,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z320,Z3818,Z7820,Z320⟩,⟨(R u89 Z1299 89),Z5001,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5843,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2996,Z6893,Z2996,Z2996⟩⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5148,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2274 112),Z6080,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),(R Z7043 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4293,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5333,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6292,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R Z7214 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z179,Z3661,Z7551,Z179⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4761,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1955,Z5668,Z1955,Z1955⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6734,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z356,Z3849,Z356,Z356⟩,⟨Z1348,Z5057,Z1348,Z1348⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨Z3032,Z6918,Z3032,Z3032⟩⟩,⟨⟨Z616,Z4113,Z616,Z616⟩,⟨(R u96 Z1547 96),Z5188,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2314 13),Z6119,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3234,Z7087,Z3234,Z3234⟩⟩,⟨⟨Z926,Z4415,Z926,Z926⟩,⟨Z1750,Z5363,Z1750,Z1750⟩,⟨(R u112 Z2474 112),Z6396,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,(R Z7270 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3699,Z7612,(R u1 Z201 1)⟩,⟨(R u85 Z1188 85),Z4849,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1997 55),Z5735,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2891 u119 119),Z6798,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3869,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1401 89),Z5077,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2186 u74 74),Z5974,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3077,Z6958,Z3077,Z3077⟩⟩,⟨⟨(R u13 Z676 13),Z4173,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1580 32),Z5240,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z6170 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4535,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5415,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2508 113),Z6537,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7318,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z290,Z3760,Z7753,Z290⟩,⟨(R u96 Z1236 96),Z4930,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5781,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6861,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3979,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5122,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2233 99),(R Z6034 u74 74),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3119,Z7013,Z3119,Z3119⟩⟩,⟨⟨(R u13 Z739 13),Z4219,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1632 32),Z5287,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),(R Z6228 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,Z7171,Z3351,Z3351⟩⟩,⟨⟨Z1019,Z4665,Z1019,Z1019⟩,⟨(R u99 Z1854 99),Z5547,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2648,Z6603,Z2648,Z2648⟩,⟨Z3528,Z7374,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3619,Z7523,(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4733,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5624,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u118 Z2773 118),Z6708,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3823,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5015,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2121,Z5849,Z2121,Z2121⟩,⟨Z3005,Z6899,Z3005,Z3005⟩⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,⟨Z1519,Z5154,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6096,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3179 u54 54),(R Z7050 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4311,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1657 96),Z5338,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6352,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R Z7221 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z183,Z3668,Z7566,Z183⟩,⟨(R u118 Z1134 118),Z4773,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1959,Z5702,Z1959,Z1959⟩,⟨(R u55 Z2796 55),Z6742,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z372,Z3855,Z372,Z372⟩,⟨Z1380,Z5062,Z1380,Z1380⟩,⟨Z2159,Z5875,Z2159,Z2159⟩,⟨(R Z3046 u115 115),Z6925,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u13 Z622 13),Z4121,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1557 96),Z5196,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6138,Z2327,Z2327⟩,⟨(R Z3261 u119 119),Z7093,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z932 u81 81),Z4443,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1757,Z5371,Z1757,Z1757⟩,⟨(R u112 Z2478 112),Z6412,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3443,(R Z7276 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z247,Z3706,Z7620,Z247⟩,⟨(R u32 Z1206 32),Z4862,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 Z2010 99),Z5745,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6810,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨Z1413,Z5086,Z1413,Z1413⟩,⟨Z2205,Z5990,Z2205,Z2205⟩,⟨Z3099,Z6965,Z3099,Z3099⟩⟩,⟨⟨(R u13 Z680 13),Z4185,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1600 96),Z5258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z6182 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,Z7146,Z3322,Z3322⟩⟩,⟨⟨Z992,Z4601,Z992,Z992⟩,⟨(R Z1839 u35 35),Z5459,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2551 113),Z6541,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7325,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3764,Z7767,(R Z295 u69 69)⟩,⟨(R u96 Z1244 96),Z4941,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z5786,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,Z6868,Z2978,Z2978⟩⟩,⟨⟨Z541,Z3995,Z541,Z541⟩,⟨(R u96 Z1451 96),Z5128,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z6046,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3126 u57 57),Z7019,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z749,Z4233,Z749,Z749⟩,⟨(R u32 Z1640 32),Z5304,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,Z6239,Z2401,Z2401⟩,⟨Z3359,(R Z7178 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z1025,Z4675,Z1025,Z1025⟩,⟨Z1870,Z5563,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),Z6618,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3539,Z7380,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3635,Z7529,Z141⟩,⟨(R Z1116 u21 21),Z4744,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R u118 Z2777 118),Z6715,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z346,Z3828,Z346,Z346⟩,⟨Z1327,Z5037,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z5856,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6904 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,⟨(R u32 Z1523 32),Z5173,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6104 u74 74),Z2295,Z2295⟩,⟨(R Z3184 u54 54),Z7055,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4383,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5347,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2457 48),Z6372,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3424,(R Z7249 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z187,Z3674,Z7594,Z187⟩,⟨(R u55 Z1155 55),Z4794,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u118 Z1967 118),Z5712,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u55 Z2807 55),(R Z6756 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z379,Z3859,Z379,Z379⟩,⟨(R u89 Z1388 89),Z5066,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,Z5951,Z2167,Z2167⟩,⟨(R Z3051 u115 115),Z6931,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u13 Z633 13),Z4139,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u96 Z1561 96),Z5202,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z6146,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7100,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4465,Z941,Z941⟩,⟨(R Z1761 u97 97),Z5399,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2482 112),Z6424,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,(R Z7282 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3719,Z7741,Z263⟩,⟨(R u32 Z1215 32),Z4904,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2027 u119 119),Z5749,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2936 113),Z6817,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3878,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5097,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u99 Z2223 99),Z6006,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3104,Z6993,Z3104,Z3104⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4197,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1604 96),Z5262,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z6202 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z7152,Z3327,Z3327⟩⟩,⟨⟨Z1005,Z4627,Z1005,Z1005⟩,⟨(R u99 Z1845 99),Z5504,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6548,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3503,Z7354,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z299,Z3771,Z7801,Z299⟩,⟨(R u89 Z1283 89),Z4947,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2071 112),Z5801,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2987,Z6881,Z2987,Z2987⟩⟩,⟨⟨Z551,Z4015,Z551,Z551⟩,⟨(R u96 Z1458 96),Z5139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z6051,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3132,Z7025,Z3132,Z3132⟩⟩,⟨⟨(R Z774 u77 77),Z4243,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1645 96),Z5309,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z6254,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3382,(R Z7185 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z1030,Z4691,Z1030,Z1030⟩,⟨Z1880,Z5570,Z1880,Z1880⟩,⟨Z2672,Z6628,Z2672,Z2672⟩,⟨Z3572,Z7386,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7491,(R u1 Z14 1)⟩,⟨Z1038,Z4705,Z1038,Z1038⟩,⟨Z1894,Z5583,Z1894,Z1894⟩,⟨(R Z2677 u115 115),Z6650,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z309,Z3797,Z7815,Z309⟩,⟨(R u89 Z1292 89),Z4988,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2105 u9 9),Z5833,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2993,Z6887,Z2993,Z2993⟩⟩,⟨⟨(R Z562 u67 67),Z4043,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5145,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2266,Z6074,Z2266,Z2266⟩,⟨Z3147,(R Z7037 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4259,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5325,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6282,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,(R Z7207 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3654,Z7544,(R (R Z162 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4757,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1951,Z5649,Z1951,Z1951⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6728,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3842,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u89 Z1338 89),Z5052,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2145,Z5866,Z2145,Z2145⟩,⟨Z3028,(R Z6914 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R Z612 u74 74),Z4103,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z5184,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u13 Z2311 13),Z6115,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3211,Z7067,Z3211,Z3211⟩⟩,⟨⟨Z922,Z4403,Z922,Z922⟩,⟨(R (R Z1736 u2 2) u50 50),Z5359,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2471 48),Z6390,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3432,(R Z7265 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3684,Z7609,(R Z192 u67 67)⟩,⟨(R u85 Z1177 85),Z4828,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 Z1980 55),Z5720,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2847 55),Z6778,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R u89 Z1398 89),Z5071,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2183,(R Z5964 u74 74),Z2183,Z2183⟩,⟨Z3060,Z6953,Z3060,Z3060⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4167,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1577 32),Z5230,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u77 77),Z6164,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7129,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z4511,Z967,Z967⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5412,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u49 Z2500 49),Z6444,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,Z7312,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z285,Z3756,Z7748,Z285⟩,⟨(R u96 Z1229 96),Z4921,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5771,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,Z6856,Z2959,Z2959⟩⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5116,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2230 99),Z6026,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3113,Z7000,Z3113,Z3113⟩⟩,⟨⟨(R u13 Z736 13),Z4209,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u32 Z1627 32),Z5267,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R Z6212 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7161,Z3337,Z3337⟩⟩,⟨⟨Z1016,Z4653,Z1016,Z1016⟩,⟨(R u99 Z1851 99),Z5520,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2645,Z6568,Z2645,Z2645⟩,⟨Z3512,Z7361,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3616,Z7498,(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z4725,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5603,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6672,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨(R Z321 u3 3),Z3820,Z7821,(R Z321 u3 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5002,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2110,Z5844,Z2110,Z2110⟩,⟨Z2997,Z6894,Z2997,Z2997⟩⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,⟨(R u89 Z1505 89),Z5150,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),Z6090,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u117 117),(R Z7045 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4299,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5335,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6349,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,(R Z7217 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z180,Z3663,Z7554,Z180⟩,⟨(R u85 Z1129 85),Z4763,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1956 118),Z5669,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u55 Z2789 55),Z6735,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z359,Z3850,Z359,Z359⟩,⟨(R Z1359 u74 74),Z5058,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2156,Z5870,Z2156,Z2156⟩,⟨Z3035,Z6919,Z3035,Z3035⟩⟩,⟨⟨(R Z617 u74 74),Z4115,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5189,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2315 13),Z6120,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R Z3258 u119 119),Z7088,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z927,Z4417,Z927,Z927⟩,⟨Z1751,Z5368,Z1751,Z1751⟩,⟨(R u112 Z2475 112),Z6398,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R Z7271 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3701,Z7615,(R u13 (R u1 Z205 1) 13)⟩,⟨(R Z1199 u119 119),Z4854,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1999 u35 35),Z5736,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u113 Z2921 113),Z6799,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3870,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1402 89),Z5078,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2187 u74 74),Z5976,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3078,Z6961,Z3078,Z3078⟩⟩,⟨⟨(R u13 Z677 13),Z4177,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u32 Z1581 32),Z5242,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z6172 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4569,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6538,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3489,Z7319,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z292,Z3761,Z7756,Z292⟩,⟨(R u96 Z1238 96),Z4932,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5782,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6862,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3981,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5124,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2235 99),(R Z6036 u74 74),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3120,Z7014,Z3120,Z3120⟩⟩,⟨⟨(R u13 Z740 13),Z4221,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1633 32),Z5293,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),(R Z6230 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7172,Z3352,Z3352⟩⟩,⟨⟨Z1021,Z4669,Z1021,Z1021⟩,⟨Z1856,Z5548,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z6604,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3531,Z7375,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3620,Z7524,(R u65 Z68 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4734,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z5625,Z1924,Z1924⟩,⟨(R u118 Z2774 118),Z6710,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5016,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2122,Z5850,Z2122,Z2122⟩,⟨Z3006,Z6900,Z3006,Z3006⟩⟩,⟨⟨Z580,Z4067,Z580,Z580⟩,⟨(R u32 Z1520 32),Z5158,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6098,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3180 u54 54),(R Z7051 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z883,Z4347,Z883,Z883⟩,⟨(R u96 Z1658 96),Z5339,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6362,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3418,(R Z7224 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z184,Z3670,Z7589,Z184⟩,⟨(R u118 Z1139 118),Z4774,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),Z5704,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u55 Z2797 55),Z6745,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z374,Z3856,Z374,Z374⟩,⟨(R Z1381 u25 25),Z5063,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2162,Z5879,Z2162,Z2162⟩,⟨(R Z3047 u115 115),Z6926,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u13 Z627 13),Z4123,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u96 Z1558 96),Z5197,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨(R Z3262 u119 119),Z7094,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z933 u81 81),Z4449,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1758,Z5372,Z1758,Z1758⟩,⟨(R u112 Z2479 112),Z6418,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3445,(R Z7277 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z250,Z3708,Z7621,Z250⟩,⟨(R u32 Z1209 32),Z4863,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2014 99),Z5746,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 Z2930 113),Z6811,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u32 Z1414 32),Z5091,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,Z5992,Z2212,Z2212⟩,⟨Z3100,Z6968,Z3100,Z3100⟩⟩,⟨⟨Z697,Z4187,Z697,Z697⟩,⟨(R u96 Z1601 96),Z5259,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z6184 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z7149,Z3323,Z3323⟩⟩,⟨⟨Z993,Z4611,Z993,Z993⟩,⟨(R Z1840 u35 35),Z5464,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2552 113),Z6542,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,Z7329,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3765,Z7768,(R Z296 u69 69)⟩,⟨(R u96 Z1245 96),Z4942,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5787,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2979,Z6871,Z2979,Z2979⟩⟩,⟨⟨Z542,Z4003,Z542,Z542⟩,⟨(R u96 Z1452 96),Z5133,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6048,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3127 u57 57),Z7020,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z771 u77 77),Z4235,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6240,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3372,(R Z7180 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z1027,Z4683,Z1027,Z1027⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨Z2668,Z6620,Z2668,Z2668⟩,⟨Z3540,Z7381,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3637,Z7530,Z158⟩,⟨(R (R Z1119 u21 21) u54 54),Z4746,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1945 u54 54),Z5637,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2778 118),Z6717,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3829,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1328 u25 25),Z5039,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2134 u97 97),Z5859,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6907 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4091,Z591,Z591⟩,⟨(R u32 Z1530 32),Z5175,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2302 13),Z6106,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u118 Z3189 118),Z7060,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4387,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z6374,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3425,(R Z7250 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3675,Z7595,(R Z188 u67 67)⟩,⟨(R u55 Z1166 55),Z4798,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u118 Z1969 118),Z5713,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z6757 u74 74),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨(R u89 Z1389 89),Z5067,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2168,Z5954,Z2168,Z2168⟩,⟨Z3052,Z6946,Z3052,Z3052⟩⟩,⟨⟨(R u13 Z634 13),Z4147,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1573 32),Z5203,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7101,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z958 u51 51),Z4467,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1762 u97 97),Z5408,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2483 112),Z6426,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R Z7290 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z267,Z3730,Z7742,Z267⟩,⟨(R u32 Z1216 32),Z4905,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,Z5750,Z2030,Z2030⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6840,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3879,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5100,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u99 Z2224 99),Z6008,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3105,Z6994,Z3105,Z3105⟩⟩,⟨⟨(R Z721 u77 77),Z4199,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1605 96),Z5263,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6204 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩,⟨⟨Z1010,Z4629,Z1010,Z1010⟩,⟨(R u99 Z1846 99),Z5505,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z7355,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z300,Z3773,Z7802,Z300⟩,⟨(R u89 Z1284 89),Z4950,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2073 112),Z5813,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6882,Z2988,Z2988⟩⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,⟨Z1466,Z5140,Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z6052,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,Z7026,Z3135,Z3135⟩⟩,⟨⟨Z775,Z4245,Z775,Z775⟩,⟨(R u96 Z1646 96),Z5310,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6262,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R Z7186 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z1031,Z4693,Z1031,Z1031⟩,⟨Z1881,Z5571,Z1881,Z1881⟩,⟨Z2673,Z6632,Z2673,Z2673⟩,⟨Z3574,Z7387,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3613,Z7493,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1039,Z4707,Z1039,Z1039⟩,⟨Z1896,Z5585,Z1896,Z1896⟩,⟨(R Z2678 u115 115),Z6652,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z310,Z3799,Z7816,Z310⟩,⟨(R u89 Z1293 89),Z4989,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5836,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2994,Z6888,Z2994,Z2994⟩⟩,⟨⟨(R Z563 u67 67),Z4045,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u89 Z1499 89),Z5146,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z6076,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),(R Z7039 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4275,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5330,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6288,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7208 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3658,Z7545,(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z4758,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 Z1953 118),Z5652,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6729,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨(R u89 Z1340 89),Z5053,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2146,Z5867,Z2146,Z2146⟩,⟨Z3029,(R Z6915 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R Z613 u74 74),Z4107,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z5185,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z6116,Z2312,Z2312⟩,⟨(R u55 Z3222 55),Z7082,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z923,Z4405,Z923,Z923⟩,⟨(R (R Z1737 u2 2) u50 50),Z5360,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),Z6392,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3433,(R Z7266 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3686,Z7610,(R u1 Z195 1)⟩,⟨(R u85 Z1185 85),Z4831,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1991 55),Z5727,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2866 u54 54),Z6793,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z404,Z3867,Z404,Z404⟩,⟨(R u89 Z1399 89),Z5072,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2184 u74 74),Z5966,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3066,Z6956,Z3066,Z3066⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4169,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1578 32),Z5236,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2347 u77 77),Z6166,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7130,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4525,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5413,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u49 Z2501 49),Z6446,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3463,Z7313,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z287,Z3758,Z7751,Z287⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z5779,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,Z6857,Z2962,Z2962⟩⟩,⟨⟨Z522,Z3975,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5117,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z6030,Z2231,Z2231⟩,⟨Z3114,Z7009,Z3114,Z3114⟩⟩,⟨⟨(R u13 Z737 13),Z4211,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u32 Z1628 32),Z5272,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z6222 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7162,Z3339,Z3339⟩⟩,⟨⟨Z1017,Z4661,Z1017,Z1017⟩,⟨(R u99 Z1852 99),Z5537,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2646,Z6601,Z2646,Z2646⟩,⟨Z3514,Z7370,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3617,Z7499,(R u65 Z64 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4727,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5610,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z6704,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3821,Z7822,(R Z322 u3 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5007,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2112,Z5847,Z2112,Z2112⟩,⟨Z2998,Z6895,Z2998,Z2998⟩⟩,⟨⟨Z569,Z4053,Z569,Z569⟩,⟨(R u85 Z1507 85),Z5151,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2279 112),Z6092,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u117 117),(R Z7046 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4301,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5336,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6350,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,(R Z7219 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z181,Z3665,Z7556,Z181⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4767,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1957,Z5671,Z1957,Z1957⟩,⟨(R u55 Z2791 55),Z6738,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z365,Z3852,Z365,Z365⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨Z2157,Z5871,Z2157,Z2157⟩,⟨Z3037,Z6922,Z3037,Z3037⟩⟩,⟨⟨(R u13 Z620 13),Z4117,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1549 96),Z5190,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2316,Z6130,Z2316,Z2316⟩,⟨(R Z3259 u119 119),Z7089,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z930 u81 81),Z4419,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1753,Z5369,Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z6400,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,(R Z7272 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3703,Z7616,(R u1 Z207 1)⟩,⟨Z1201,Z4859,Z1201,Z1201⟩,⟨(R u99 Z2004 99),Z5743,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 Z2924 113),Z6805,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3871,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1403,Z5080,Z1403,Z1403⟩,⟨(R Z2188 u74 74),Z5978,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3080,Z6963,Z3080,Z3080⟩⟩,⟨⟨(R u13 Z678 13),Z4179,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u32 Z1582 32),Z5247,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R Z6178 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4577,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1832,Z5417,Z1832,Z1832⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6539,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3493,Z7322,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z293,Z3762,Z7757,Z293⟩,⟨(R u96 Z1241 96),Z4939,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5784,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6863,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3983,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5125,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z6038,Z2238,Z2238⟩,⟨Z3121,Z7015,Z3121,Z3121⟩⟩,⟨⟨Z741,Z4225,Z741,Z741⟩,⟨(R u32 Z1636 32),Z5298,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R Z6232 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3353,(R Z7174 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z1023,Z4671,Z1023,Z1023⟩,⟨Z1857,Z5550,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),Z6606,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3533,Z7376,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3632,Z7525,(R u65 Z71 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4740,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1925,Z5634,Z1925,Z1925⟩,⟨(R u118 Z2775 118),Z6712,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z335,Z3826,Z335,Z335⟩,⟨Z1307,Z5022,Z1307,Z1307⟩,⟨(R Z2130 u97 97),Z5851,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3009,(R Z6901 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z586,Z4071,Z586,Z586⟩,⟨(R u32 Z1521 32),Z5160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6100,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,(R Z7052 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z894,Z4349,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5342,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2437 112),Z6364,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3420,(R Z7225 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z185,Z3671,Z7590,Z185⟩,⟨(R u118 Z1140 118),Z4779,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),Z5706,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u55 Z2801 55),Z6747,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z377,Z3857,Z377,Z377⟩,⟨(R Z1382 u25 25),Z5064,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2164,(R Z5887 u74 74),Z2164,Z2164⟩,⟨(R Z3049 u115 115),Z6929,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u13 Z628 13),Z4133,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1559 96),Z5198,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z6142,Z2332,Z2332⟩,⟨Z3264,Z7097,Z3264,Z3264⟩⟩,⟨⟨(R Z934 u81 81),Z4457,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1759 u97 97),Z5375,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),Z6420,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3446,(R Z7280 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z261,Z3710,Z7630,Z261⟩,⟨(R u32 Z1210 32),Z4900,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2016 99),Z5747,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2933 113),Z6815,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u32 Z1418 32),Z5092,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u99 Z2217 99),Z5998,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3101,Z6969,Z3101,Z3101⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4189,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1602 96),Z5260,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z6194 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨Z999,Z4617,Z999,Z999⟩,⟨(R Z1843 u35 35),Z5499,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6543,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3500,Z7330,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3767,Z7797,(R Z297 u69 69)⟩,⟨(R u96 Z1247 96),Z4945,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z5788,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,Z6872,Z2984,Z2984⟩⟩,⟨⟨Z545,Z4007,Z545,Z545⟩,⟨(R u96 Z1456 96),Z5137,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z6049,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3130 u57 57),Z7021,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z772 u77 77),Z4237,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z6242,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3375,(R Z7181 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z1028,Z4687,Z1028,Z1028⟩,⟨Z1873,Z5565,Z1873,Z1873⟩,⟨Z2670,Z6624,Z2670,Z2670⟩,⟨Z3542,Z7382,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3639,Z7539,Z159⟩,⟨(R Z1121 u54 54),Z4751,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1946,Z5643,Z1946,Z1946⟩,⟨(R u118 Z2779 118),Z6718,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3830,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1329 u25 25),Z5040,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2135 u97 97),Z5863,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6909 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,⟨(R u32 Z1531 32),Z5176,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2305 13),Z6108,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u118 Z3192 118),Z7061,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4391,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1723,Z5353,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6376,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3427,(R Z7251 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3677,Z7596,(R Z189 u67 67)⟩,⟨(R u55 Z1167 55),Z4803,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u118 Z1970 118),Z5714,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6758 u74 74),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R u89 Z1390 89),Z5068,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2170,Z5956,Z2170,Z2170⟩,⟨Z3054,Z6949,Z3054,Z3054⟩⟩,⟨⟨(R u13 Z638 13),Z4149,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1574 32),Z5211,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u77 77),Z6158,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7104,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4493,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1763 u97 97),Z5409,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2484 112),Z6428,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R Z7291 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3738,Z7745,(R Z268 u2 2)⟩,⟨(R u32 Z1218 32),Z4910,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5751,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6841,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3880,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2226 99),Z6018,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3107,Z6995,Z3107,Z3107⟩⟩,⟨⟨(R Z723 u74 74),Z4203,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),Z5264,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6206 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7156,Z3331,Z3331⟩⟩,⟨⟨Z1011,Z4639,Z1011,Z1011⟩,⟨(R u99 Z1847 99),Z5508,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2557 113),Z6562,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7356,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z302,Z3774,Z7805,Z302⟩,⟨(R u89 Z1286 89),Z4969,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2074 112),Z5815,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,Z6883,Z2989,Z2989⟩⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,⟨(R u13 Z1476 13),Z5141,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2259 48),Z6062,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3137,Z7034,Z3137,Z3137⟩⟩,⟨⟨Z777,Z4247,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5311,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6266,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3385,(R Z7187 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z1035,Z4697,Z1035,Z1035⟩,⟨Z1885,Z5577,Z1885,Z1885⟩,⟨Z2674,Z6642,Z2674,Z2674⟩,⟨Z3575,Z7395,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7494,(R u65 Z21 65)⟩,⟨Z1040,Z4711,Z1040,Z1040⟩,⟨Z1897,Z5597,Z1897,Z1897⟩,⟨(R Z2679 u115 115),Z6664,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z314,Z3800,Z7817,Z314⟩,⟨(R u89 Z1296 89),Z4992,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5837,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2995,Z6891,Z2995,Z2995⟩⟩,⟨⟨(R Z564 u67 67),Z4047,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u85 Z1501 85),Z5147,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z6078,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),(R Z7040 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4283,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5332,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6290,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7212 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3660,Z7549,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z4760,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1954,Z5658,Z1954,Z1954⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6731 u74 74),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨(R u89 Z1342 89),Z5056,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2151,Z5868,Z2151,Z2151⟩,⟨Z3031,(R Z6916 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R Z614 u74 74),Z4111,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z5186,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u13 Z2313 13),Z6118,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u55 Z3228 55),Z7085,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z924,Z4411,Z924,Z924⟩,⟨Z1749,Z5362,Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z6394,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R Z7269 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3697,Z7611,(R u13 (R u1 Z199 1) 13)⟩,⟨(R u85 Z1186 85),Z4839,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1993 55),Z5733,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 Z2878 118),Z6796,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,⟨(R u89 Z1400 89),Z5075,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2185 u74 74),Z5968,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3075,Z6957,Z3075,Z3075⟩⟩,⟨⟨Z671,Z4171,Z671,Z671⟩,⟨(R u32 Z1579 32),Z5237,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3317,Z7131,Z3317,Z3317⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4533,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5414,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6448,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3465,Z7317,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3759,Z7752,Z289⟩,⟨(R u96 Z1235 96),Z4927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5780,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,Z6860,Z2965,Z2965⟩⟩,⟨⟨Z531,Z3977,Z531,Z531⟩,⟨(R u96 Z1440 96),Z5120,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2232 99),Z6032,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3115,Z7010,Z3115,Z3115⟩⟩,⟨⟨(R u13 Z738 13),Z4213,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u32 Z1629 32),Z5280,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R Z6224 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z7170,Z3341,Z3341⟩⟩,⟨⟨Z1018,Z4663,Z1018,Z1018⟩,⟨(R u99 Z1853 99),Z5541,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2647,Z6602,Z2647,Z2647⟩,⟨Z3515,Z7371,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3618,Z7500,(R u65 Z65 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4729,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5618,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u118 Z2771 118),Z6706,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3822,Z7831,(R Z323 u3 3)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5014,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2115,Z5848,Z2115,Z2115⟩,⟨Z2999,Z6898,Z2999,Z2999⟩⟩,⟨⟨Z573,Z4055,Z573,Z573⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5152,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2280 112),Z6094,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R Z7047 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4303,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1656 96),Z5337,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6351,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3412,(R Z7220 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z182,Z3666,Z7565,Z182⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4768,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1958 118),Z5692,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u55 Z2795 55),Z6740,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1377,Z5060,Z1377,Z1377⟩,⟨Z2158,Z5872,Z2158,Z2158⟩,⟨Z3044,Z6924,Z3044,Z3044⟩⟩,⟨⟨(R u13 Z621 13),Z4119,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1556 96),Z5192,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6132,Z2326,Z2326⟩,⟨Z3260,Z7092,Z3260,Z3260⟩⟩,⟨⟨(R Z931 u81 81),Z4441,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1754,Z5370,Z1754,Z1754⟩,⟨(R u112 Z2477 112),Z6410,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3441,(R Z7275 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3704,Z7617,(R u13 (R u1 Z212 1) 13)⟩,⟨(R u32 Z1203 32),Z4861,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z5744,Z2007,Z2007⟩,⟨(R u113 Z2927 113),Z6808,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨Z1411,Z5083,Z1411,Z1411⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z3087,Z6964,Z3087,Z3087⟩⟩,⟨⟨(R u13 Z679 13),Z4181,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1599 96),Z5253,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z6180 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z7145,Z3321,Z3321⟩⟩,⟨⟨Z989,Z4587,Z989,Z989⟩,⟨Z1834,Z5436,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,Z7324,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3763,Z7758,(R Z294 u69 69)⟩,⟨(R u96 Z1242 96),Z4940,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5785,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6866,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z3987,Z539,Z539⟩,⟨(R u96 Z1450 96),Z5127,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨Z3125,Z7016,Z3125,Z3125⟩⟩,⟨⟨Z742,Z4227,Z742,Z742⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z6238,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3357,(R Z7175 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z1024,Z4673,Z1024,Z1024⟩,⟨Z1860,Z5562,Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),Z6608,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3536,Z7377,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3633,Z7528,(R Z87 u74 74)⟩,⟨Z1095,Z4741,Z1095,Z1095⟩,⟨Z1929,Z5635,Z1929,Z1929⟩,⟨(R u118 Z2776 118),(R Z6714 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z336,Z3827,Z336,Z336⟩,⟨Z1324,Z5024,Z1324,Z1324⟩,⟨(R Z2131 u97 97),Z5852,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3018,(R Z6903 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z588,Z4083,Z588,Z588⟩,⟨(R u32 Z1522 32),Z5167,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6102 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3182 u54 54),Z7054,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z905 u50 50),Z4365,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5345,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2456 48),Z6370,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3422,(R Z7226 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z186,Z3672,Z7591,Z186⟩,⟨Z1148,Z4789,Z1148,Z1148⟩,⟨(R u118 Z1966 118),Z5707,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u55 Z2802 55),(R Z6748 u74 74),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z378,Z3858,Z378,Z378⟩,⟨(R Z1386 u25 25),Z5065,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2165,Z5943,Z2165,Z2165⟩,⟨(R Z3050 u115 115),Z6930,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u13 Z632 13),Z4135,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u96 Z1560 96),Z5201,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z6144,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7099,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z4461,Z936,Z936⟩,⟨(R Z1760 u97 97),Z5381,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2481 112),Z6422,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3447,(R Z7281 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z262,Z3715,Z7631,Z262⟩,⟨(R u32 Z1212 32),Z4903,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 Z2021 99),Z5748,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6816,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3877,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5095,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z6002,Z2218,Z2218⟩,⟨Z3103,Z6970,Z3103,Z3103⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4193,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1603 96),Z5261,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z6196 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩,⟨⟨Z1001,Z4619,Z1001,Z1001⟩,⟨Z1844,Z5500,Z1844,Z1844⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6544,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3501,Z7331,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3769,Z7800,(R Z298 u69 69)⟩,⟨(R u89 Z1281 89),Z4946,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),Z5791,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,Z6873,Z2985,Z2985⟩⟩,⟨⟨Z548,Z4011,Z548,Z548⟩,⟨(R u96 Z1457 96),Z5138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z6050,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3131 u57 57),Z7024,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4241,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1644 96),Z5308,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6244,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,(R Z7182 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z1029,Z4689,Z1029,Z1029⟩,⟨Z1879,Z5569,Z1879,Z1879⟩,⟨Z2671,Z6626,Z2671,Z2671⟩,⟨Z3564,Z7385,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3641,Z7540,Z160⟩,⟨(R u85 Z1122 85),Z4752,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1948 u54 54),Z5644,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2780 118),Z6723,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3831,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1335 89),Z5047,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2136,Z5864,Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6910 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4095,Z600,Z600⟩,⟨(R u32 Z1532 32),Z5178,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u13 Z2308 13),Z6113,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u118 Z3201 118),Z7062,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z920,Z4399,Z920,Z920⟩,⟨(R Z1733 u50 50),Z5356,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2466 48),Z6378,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3428,(R Z7255 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3680,Z7605,(R Z190 u67 67)⟩,⟨(R Z1169 u21 21),Z4808,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z6762 u74 74),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z400,Z3863,Z400,Z400⟩,⟨Z1394,Z5069,Z1394,Z1394⟩,⟨Z2176,Z5958,Z2176,Z2176⟩,⟨Z3055,Z6951,Z3055,Z3055⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4161,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1575 32),Z5217,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u77 77),Z6160,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7105,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4503,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u99 Z1796 99),Z5410,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2485 112),Z6440,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,Z7307,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3739,Z7746,(R Z269 u2 2)⟩,⟨(R u32 Z1219 32),Z4911,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5752,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R u32 Z1426 32),Z5105,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,Z6020,Z2228,Z2228⟩,⟨Z3108,Z6998,Z3108,Z3108⟩⟩,⟨⟨Z724,Z4205,Z724,Z724⟩,⟨(R u96 Z1607 96),Z5265,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R Z6208 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7157,Z3333,Z3333⟩⟩,⟨⟨Z1014,Z4645,Z1014,Z1014⟩,⟨(R u99 Z1848 99),Z5511,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3508,Z7359,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z303,Z3793,Z7806,Z303⟩,⟨(R u89 Z1287 89),Z4981,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2076 112),Z5816,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z6884 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R Z559 u67 67),Z4035,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u13 Z1482 13),Z5143,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2260 48),Z6064,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3138,Z7035,Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4249,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5312,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6270,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3386,(R Z7202 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z1036,Z4699,Z1036,Z1036⟩,⟨Z1892,Z5580,Z1892,Z1892⟩,⟨(R Z2675 u115 115),Z6644,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3577,Z7396,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37029 ok37029)
