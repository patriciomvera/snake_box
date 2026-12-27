import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27817 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 7527082313574408159256) (lf 1155209) (lf 1155209)) (node (lf 3154468903) (lf 9298239994716249522262) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 9932292116) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812360920)) (node (node (lf 6493974569610265067656) (lf 9371927861033094037534) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655849) (lf 1157554856136638478) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 8707610884998695272474) (lf 51133398278219) (lf 51133398278219)) (lf 3350935)) (node (node (lf 981886983952629915) (lf 9150666019036560490540) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 11409825834) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 9002920928561263624234) (lf 1827025) (lf 1827025)) (lf 3473723)) (node (node (lf 12215189671) (lf 9371846811632964010042) (lf 12215189671) (lf 12215189671)) (node (lf 13893214411) (lf 84671522357256) (lf 13893214411) (lf 13893214411)) (lf 7584161841) (lf 3309935))) (node (node (node (lf 13490069641) (lf 8043537106642709839900) (lf 13490069641) (lf 13490069641)) (node (lf 3288719401) (lf 141302814277665) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045589) (lf 137448886583316) (lf 64327672045589) (lf 64327672045589)) (lf 13946306041455445950522)) (node (node (lf 46731190542357) (lf 8855274917277769089064) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 1157562553120800788) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 134150754304026) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 121506572230797) (lf 9298077843139431333934) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 14093533217) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 137452510462026) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 128104984289447) (lf 9298239979323086733370) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062963875027697804) (lf 137448081276936) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 68727329415253) (lf 3424633))) (node (node (node (lf 10537279629) (lf 8855419025868775440412) (lf 10537279629) (lf 10537279629)) (node (lf 16174686377) (lf 1157560353292206088) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 1125984577425457174) (lf 65426780905495) (lf 65426780905495)) (lf 139104664527069)) (node (node (lf 5838675991) (lf 9298140890235679752232) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486385306) (lf 10805788698) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353243) (lf 7748398213060121411620) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 122606218076303) (lf 9297978767246163886132) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167328839) (lf 1157562556476244038) (lf 179226167328839) (lf 179226167328839)) (lf 1941707) (lf 3490133)) (node (node (lf 163830319906859) (lf 9298239987019668127816) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912858267791) (lf 7748371178268217606156) (lf 114912858267791) (lf 114912858267791)) (lf 2023543) (lf 3359103))) (node (node (node (lf 1216014783430656015) (lf 9371765731446508404766) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424767508519) (lf 1157540562351046668) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 945864778902454294) (lf 8120901719) (lf 8120901719)) (lf 9445881521099733975230)) (node (node (lf 2080612379) (lf 7527109346167288709164) (lf 2080612379) (lf 2080612379)) (node (lf 16980091061) (lf 1157559255659610148) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 111061815083046) (lf 17114587355) (lf 17114587355)) (lf 3506473)) (node (node (lf 160531650773029) (lf 7822338321638029361206) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912455614601) (lf 1157559260491448428) (lf 114912455614601) (lf 114912455614601)) (lf 139104396091597) (lf 3228003)) (node (node (lf 97318390292621) (lf 9298276018015710412876) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965257) (lf 6272586617472006963214) (lf 7583965257) (lf 7583965257)) (lf 139654621749462) (lf 8043681215233716191248)))) (node (node (node (node (lf 1351821) (lf 7822338305145354944536) (lf 1351821) (lf 1351821)) (node (lf 97318524510375) (lf 9298239996915272777818) (lf 97318524510375) (lf 97318524510375)) (node (lf 7718264915) (lf 9224065672569438814228) (lf 7718264915) (lf 7718264915)) (lf 2056315)) (node (node (lf 188437) (lf 7527046293573482151976) (lf 188437) (lf 188437)) (node (lf 3825639449) (lf 765700457271476244) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 7305676349792728727578) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 15944730714125) (lf 9372080991117006307372) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 1157540564364312618) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 111063962566726) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 31338833174565) (lf 9371864826031473524794) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448843) (lf 8707556831907562078216) (lf 5436448843) (lf 5436448843)) (lf 1153054011597390000) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 8855247889082935050268) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 1157506477221642248) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206611) (lf 9002902902068126203924) (lf 134705007206611) (lf 134705007206611)) (lf 16980599003)) (node (node (lf 99516339658901) (lf 7600959370658021179432) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 1318934) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 8560181047596826542106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297)) (node (node (lf 1302559) (lf 9298086850338686091310) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 15570108449) (lf 2105505) (lf 2105505)) (node (lf 1621357445551554600) (lf 135254024044626) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457353)) (node (node (lf 128105521160357) (lf 9298077857433082495048) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 9224038646573628030988) (lf 1695823) (lf 1695823)) (lf 66528305913909) (lf 3539321))) (node (node (node (lf 112710479126669) (lf 9298239962830412316700) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 1157506477490077708) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 1125991174495322134) (lf 135804250415303) (lf 135804250415303)) (lf 9445872513899808129212)) (node (node (lf 3691241495) (lf 9298275998224501112872) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 1157540563290570778) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 115459727441956) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 1318945) (lf 8855355988668131672116) (lf 1318945) (lf 1318945)) (node (lf 14362935495) (lf 1157559258209747018) (lf 14362935495) (lf 14362935495)) (lf 1663147) (lf 3359067)) (node (node (lf 11745468587) (lf 8855365009061525962828) (lf 11745468587) (lf 11745468587)) (node (lf 122609439662223) (lf 7748398199865981878284) (lf 122609439662223) (lf 122609439662223)) (lf 66528440148023) (lf 7526956208386795044880))) (node (node (node (lf 113811198713999) (lf 8043681222930297585694) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 1157560353560641548) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1126015363751493654) (lf 8120901705) (lf 8120901705)) (lf 1056895)) (node (node (lf 6107144219) (lf 7822338316140471222316) (lf 6107144219) (lf 6107144219)) (node (lf 4228341807) (lf 765703206922960934) (lf 4228341807) (lf 4228341807)) (node (lf 14967038111) (lf 134151559610406) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 11611218085) (lf 7896134305132256542774) (lf 11611218085) (lf 11611218085)) (node (lf 128107132035209) (lf 1157562559563251828) (lf 128107132035209) (lf 128107132035209)) (lf 1135039063399170220) (lf 3178857)) (node (node (lf 130303739076749) (lf 9150548944137946316878) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 9224110705267177717774) (lf 14027448521) (lf 14027448521)) (lf 139654554370230) (lf 9298239956233342550032)))) (node (node (node (node (lf 22541666230281) (lf 8855419023669752184856) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105872015) (lf 9298276037806919712880) (lf 105015105872015) (lf 105015105872015)) (node (lf 14363033811) (lf 93468420816916) (lf 14363033811) (lf 14363033811)) (lf 68727732068443)) (node (node (lf 679959) (lf 9150368779262130241576) (lf 679959) (lf 679959)) (node (lf 8120639513) (lf 9933168660) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 9002776804577094483994) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 51129237069837) (lf 9297996778346138517550) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 1157560355573907498) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 134153707094086) (lf 2105561) (lf 2105561)) (lf 3522881)) (node (node (lf 57727112241161) (lf 8043735281518988918842) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 9002776794681489833992) (lf 59929625469003) (lf 59929625469003)) (lf 7852679251) (lf 3473779))) (node (node (node (lf 1155085) (lf 9297996768450533867548) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 9127862280) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217428) (lf 9224281845351552991252) (lf 990910679573217428) (lf 990910679573217428)) (lf 2072701)) (node (node (lf 117110136316053) (lf 8855355982071061905448) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751533025091610) (lf 141300800765974) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 9224317877447106904090) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 34636696870927) (lf 8855419035764380090414) (lf 34636696870927) (lf 34636696870927)) (node (lf 21743894600) (lf 17248993398) (lf 21743894600) (lf 21743894600)) (node (lf 132506789159081) (lf 135255500439656) (lf 132506789159081) (lf 132506789159081)) (lf 3244363)) (node (node (lf 8560118009301034123428) (lf 9298086864632337252424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435743043599) (lf 6051225687487578062860) (lf 43435743043599) (lf 43435743043599)) (lf 139104933028053) (lf 3277179))) (node (node (node (lf 13758734477) (lf 6862963501421172195358) (lf 13758734477) (lf 13758734477)) (node (lf 134702859460773) (lf 765700456734605324) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 13288128534) (lf 135804653068487) (lf 135804653068487)) (lf 69827243728991)) (node (node (lf 84628054252200188107210772) (lf 8855220876281263800364) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 1125984577425514522) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 135250937036836) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 270353) (lf 8855392017465150701620) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 1157554860700041298) (lf 5973286983) (lf 5973286983)) (lf 68727060930605) (lf 3408225)) (node (node (lf 26941055131685) (lf 9298113888429124780108) (lf 26941055131685) (lf 26941055131685)) (node (lf 999913480378695822) (lf 127552744914956) (lf 999913480378695822) (lf 999913480378695822)) (lf 69826975031351) (lf 7526983229984559317008))) (node (node (node (lf 113261375783055) (lf 8855355976573503766558) (lf 113261375783055) (lf 113261375783055)) (node (lf 104465954168998) (lf 1157515273717448718) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384969) (lf 7748371185964799000602) (lf 14564384969) (lf 14564384969)) (lf 2105599)) (node (node (lf 50031738740763) (lf 9298077842039919706156) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 17248337958) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 111062083518506) (lf 778333) (lf 778333)) (lf 3457325)) (node (node (lf 1368103) (lf 9371909859828724056118) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258696) (lf 78074452492296) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8523472943) (lf 3195245)) (node (node (lf 8707709976289488486540) (lf 9150666037728258162766) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948557) (lf 111060204470286) (lf 16174948557) (lf 16174948557)) (lf 66528440393785) (lf 8043483061248158040088)))) (node (node (node (node (lf 1188972293469110281) (lf 6862900449926877265948) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 855780697969082510) (lf 141296371245064) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7852433491) (lf 127553281785876) (lf 7852433491) (lf 7852433491)) (lf 69827243696187)) (node (node (lf 3557007381) (lf 9371765736944066543656) (lf 3557007381) (lf 3557007381)) (node (lf 16711622839) (lf 1157552657516003348) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 111061009776666) (lf 138003676356819) (lf 138003676356819)) (lf 3293453)) (node (node (lf 86322065875085) (lf 9371846805035894243374) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 17248600134) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 127556905664586) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227973)) (node (node (lf 97318121824421) (lf 9150566947541339553850) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 127552476479496) (lf 114912724082829) (lf 114912724082829)) (lf 13651140118578579005522) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 8855355975473992138780) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 1157552656710696968) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 10334978070) (lf 65426781003847) (lf 65426781003847)) (lf 68727329366077)) (node (node (lf 14295670933) (lf 9150512894450206359592) (lf 14295670933) (lf 14295670933)) (node (lf 138001528610971) (lf 141303082745878) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241755165) (lf 9224470999834437779482) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 52231030431767) (lf 9372062977818008420398) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468220762757857351) (lf 1157552660871446598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 131957033337000) (lf 137454792163436) (lf 131957033337000) (lf 131957033337000)) (lf 3277139)) (node (node (lf 8560118009301034107016) (lf 8855419050058031251528) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302181903) (lf 7748326142271943819276) (lf 5302181903) (lf 5302181903)) (lf 138555110105268) (lf 3441021))) (node (node (node (lf 25840603766799) (lf 8043564129339985739806) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925844) (lf 9396297740) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1108004270019068102) (lf 15838576662) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8523800639)) (node (node (lf 972878685320454292) (lf 8855247897879028072492) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12685107381) (lf 1157533966891794468) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 9002902910864219226148) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 1319057) (lf 8043618185729653817398) (lf 1319057) (lf 1319057)) (node (lf 7047028745) (lf 1157554862176436328) (lf 7047028745) (lf 7047028745)) (lf 1639378441600868396) (lf 3514795)) (node (node (lf 59926403964941) (lf 9298140910026889052236) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 137448349712396) (lf 7583965263) (lf 7583965263)) (lf 13798732086116386258998) (lf 8855211853688846254096))) (node (node (node (lf 82209907429036952849072140) (lf 8043744273325080887326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 1157533965415399438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 9224110711864247484442) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 120409073885339) (lf 9371900847131911159852) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 1157552658723962918) (lf 12819325103) (lf 12819325103)) (node (lf 729169) (lf 134151828045866) (lf 729169) (lf 729169)) (lf 3424565)) (node (node (lf 161631833489447) (lf 9372080996614564446262) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486237360290627659) (lf 7305577260705321746440) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1974385) (lf 3211631)) (node (node (lf 26941189349415) (lf 9298239993616737894484) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 134149948997646) (lf 16174948497) (lf 16174948497)) (lf 136905775554793) (lf 8855193843688383250456))))) (node (node (node (node (node (lf 1220745) (lf 7527091320773662916632) (lf 1220745) (lf 1220745)) (node (lf 3154468879) (lf 9372026971011221946454) (lf 3154468879) (lf 3154468879)) (node (lf 7718215763) (lf 909808493555531796) (lf 7718215763) (lf 7718215763)) (lf 9445854497302812229816)) (node (node (lf 7674638256168252850316) (lf 9298239963929923944478) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 1157559254183215118) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978123) (lf 9076545766473557393434) (lf 67626206978123) (lf 67626206978123)) (lf 3416479)) (node (node (lf 119859250954395) (lf 9298239971626505338924) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325175) (lf 17248370730) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 9076707904856236048426) (lf 2105567) (lf 2105567)) (lf 3506491)) (node (node (lf 12215238823) (lf 8043699252721969889338) (lf 12215238823) (lf 12215238823)) (node (lf 14698520779) (lf 7305604282303086018568) (lf 14698520779) (lf 14698520779)) (lf 111225898279994892218925104) (lf 3342703))) (node (node (node (lf 11342651529) (lf 7527046286976412385308) (lf 11342651529) (lf 11342651529)) (node (lf 3288719377) (lf 141303082745889) (lf 3288719377) (lf 3288719377)) (node (lf 7852433429) (lf 7453376399873705295892) (lf 7852433429) (lf 7852433429)) (lf 13946297033705831219258)) (node (node (lf 46732801155093) (lf 9150422822457658785832) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 141298250317846) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 135250265948186) (lf 138003407855771) (lf 138003407855771)) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 9371864819434403758126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105529) (lf 14094180434) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 127557442535506) (lf 62129453998121) (lf 62129453998121)) (lf 3227975)) (node (node (lf 128105521160359) (lf 9298276008120105762874) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 78074720927756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 64329148440629) (lf 3449251))) (node (node (node (lf 11611021453) (lf 9150566931048665137180) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 1125988426656464904) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 11006148630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664527037)) (node (node (lf 30238650343447) (lf 9371927866530652176424) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998013082) (lf 10335821850) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 9002776810074652622884) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 999903581619609754) (lf 9371765743541136310324) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393167559) (lf 1157540566511796298) (lf 118211393167559) (lf 118211393167559)) (lf 1941675) (lf 3539285)) (node (node (lf 163831125213227) (lf 9372026963314640552008) (lf 163831125213227) (lf 163831125213227)) (node (lf 122609439695047) (lf 6272640659568023879692) (lf 122609439695047) (lf 122609439695047)) (lf 69827109511283) (lf 3383707))) (node (node (node (lf 1216014783430770703) (lf 8043618172535514284062) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 34638307581975) (lf 1157552656979132428) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 945866977925742614) (lf 5973401625) (lf 5973401625)) (lf 1153061709118423230)) (node (node (lf 32437673631771) (lf 8043618180232095678508) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 1157560355171254308) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 115459861659686) (lf 14967070879) (lf 14967070879)) (lf 3522857)) (node (node (lf 160532187643941) (lf 8855355989767643299894) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107668906183) (lf 1157560360003092588) (lf 128107668906183) (lf 128107668906183)) (lf 139104396091565) (lf 3260771)) (node (node (lf 95119232770189) (lf 9372062994310682837068) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 84671925010446) (lf 5436416017) (lf 5436416017)) (lf 139654621749430) (lf 8855355968876922372112)))) (node (node (node (node (lf 1351829) (lf 8855355973274968883224) (lf 1351829) (lf 1351829)) (node (lf 97318524477583) (lf 9372026973210245202010) (lf 97318524477583) (lf 97318524477583)) (node (lf 12470512453668972429395) (lf 90169885884436) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 69827377979507)) (node (node (lf 221205) (lf 8855211866882985787432) (lf 221205) (lf 221205)) (node (lf 8120639541) (lf 1157518572655034388) (lf 8120639541) (lf 8120639541)) (node (lf 67626072629275) (lf 7748398207562563272730) (lf 67626072629275) (lf 67626072629275)) (lf 3547567)) (node (node (lf 33537051025429) (lf 7527091332868290822190) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 1157552658992398378) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 115462009143366) (lf 2105565) (lf 2105565)) (lf 3440961)) (node (node (lf 22542605918217) (lf 8855364999165921312826) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241755211) (lf 90169080578056) (lf 6241755211) (lf 6241755211)) (lf 9445818463007429755056) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 7527091322972686172188) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 141296371154952) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785941) (lf 9076689878363098628116) (lf 121510330785941) (lf 121510330785941)) (lf 17114816731)) (node (node (lf 117108525703317) (lf 7822320299542938452008) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450027) (lf 1056790) (lf 67624193450027) (lf 67624193450027)) (node (lf 9224371956933029609626) (lf 8707755000186771390490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490065)) (node (node (lf 17044242358287) (lf 9371873826633658515502) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 17248878696) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 137453047332946) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490121)) (node (node (lf 128104447385737) (lf 9371864833728054919240) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139655) (lf 9395421196) (lf 44535523139655) (lf 44535523139655)) (lf 68727329169461) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 9372026939125384740892) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136868) (lf 141296639590412) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976631495) (lf 11408850966) (lf 122609976631495) (lf 122609976631495)) (lf 9445872510601273245884)) (node (node (lf 5838725143) (lf 9372062974519473537064) (lf 5838725143) (lf 5838725143)) (node (lf 8389107771) (lf 1157559254988521498) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 127554355527716) (lf 16980353181) (lf 16980353181)) (lf 3309861)) (node (node (lf 270367) (lf 9298077846437966217268) (lf 270367) (lf 270367)) (node (lf 14362984647) (lf 1157560357721391178) (lf 14362984647) (lf 14362984647)) (lf 137454792818858) (lf 3539291)) (node (node (lf 12550774955) (lf 9298086866831360507980) (lf 12550774955) (lf 12550774955)) (node (lf 999913480378728646) (lf 108861046964236) (lf 999913480378728646) (lf 999913480378728646)) (lf 69826975260759) (lf 9371630615761105649680))) (node (node (node (lf 113811198828687) (lf 7600977379558972555294) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512784544570728470) (lf 1157562552583929868) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973286937) (lf 6272631660065350516762) (lf 5973286937) (lf 5973286937)) (lf 1056893)) (node (node (lf 50031738724379) (lf 8043699245025388494892) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1157518573862993958) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 135251071254566) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 12148088997) (lf 9150512902146787754038) (lf 12148088997) (lf 12148088997)) (node (lf 1044953874766045382) (lf 1126035157578367094) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8523751503) (lf 3211625)) (node (node (lf 6936768500368374268044) (lf 9298122896727891165262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948559) (lf 91268994875406) (lf 16174948559) (lf 16174948559)) (lf 2039929) (lf 9372026932528314974224)))) (node (node (node (node (lf 40133852274697) (lf 9372026936926361485336) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 9372063014101892137072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14631469267) (lf 108861583835156) (lf 14631469267) (lf 14631469267)) (lf 68727732068411)) (node (node (lf 679963) (lf 7379517376979811090472) (lf 679963) (lf 679963)) (node (lf 12416639157) (lf 17248190484) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 9076563780872066908186) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 7600959373956556062766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 1157562554597195818) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 135253218738246) (lf 1777825) (lf 1777825)) (lf 3547567)) (node (node (lf 57727112224777) (lf 8855392020763685584954) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 108860778528776) (lf 59928551710733) (lf 59928551710733)) (lf 8255365235) (lf 3178869))) (node (node (node (lf 24740957921293) (lf 9371783744745506291740) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 1157533965012746248) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716052) (lf 738675003700232214) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 68727732084845)) (node (node (lf 12147990677) (lf 9298077839840896450600) (lf 12147990677) (lf 12147990677)) (node (lf 103916399583387) (lf 115457378631702) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820749) (lf 9224416956638909235226) (lf 6241820749) (lf 6241820749)) (lf 3473689)) (node (node (lf 52228882915343) (lf 9150666020136072118318) (lf 52228882915343) (lf 52228882915343)) (node (lf 21743960136) (lf 17249026170) (lf 21743960136) (lf 21743960136)) (node (lf 136904835670185) (lf 137454523727976) (lf 136904835670185) (lf 136904835670185)) (lf 3293515)) (node (node (lf 8560081976655523119240) (lf 9371873840927309676616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (lf 139104933028021) (lf 3375485))) (node (node (node (lf 112711552966797) (lf 7527046288075924013086) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 1157518572118163468) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 13556596758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523833439)) (node (node (lf 84628054252200188107210760) (lf 9297942734051098345516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 1125984577896005658) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 137449960325156) (lf 6376054863) (lf 6376054863)) (lf 3227943)) (node (node (lf 1319071) (lf 8855419039062914973748) (lf 1319071) (lf 1319071)) (node (lf 7047028807) (lf 1157559258746617938) (lf 7047028807) (lf 7047028807)) (lf 62129722466349) (lf 3440993)) (node (node (lf 33538124898341) (lf 9371900864724097204300) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 129751768203276) (lf 1712209) (lf 1712209)) (lf 13798732086666477846614) (lf 8043492064049366286352))) (node (node (node (lf 113261375897743) (lf 9298077834343338311710) (lf 113261375897743) (lf 113261375897743)) (node (lf 1107989974287311014) (lf 1157516373229092878) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885015) (lf 8560027925209495666714) (lf 16711885015) (lf 16711885015)) (lf 2105597)) (node (node (lf 6107389979) (lf 9371864818334892130348) (lf 6107389979) (lf 6107389979)) (node (lf 8523341871) (lf 1157533967026012198) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 115460130095146) (lf 778329) (lf 778329)) (lf 3506477)) (node (node (lf 30239724216359) (lf 9150666024534118629430) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 8559928836122088685576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 201219084517422) (lf 3244397)) (node (node (lf 8707709974640019669132) (lf 9298239990318203011150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 115458251046926) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445950812216) (lf 7526983234382605828120)))) (node (node (node (node (lf 1188989886728896521) (lf 7526983236581629083676) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 855780697969049742) (lf 88520082333708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933397) (lf 129752305074196) (lf 5704933397) (lf 5704933397)) (lf 69827243499579)) (node (node (lf 5704491029) (lf 7379535391378320605224) (lf 5704491029) (lf 5704491029)) (node (lf 12416622761) (lf 1157554856539291668) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 115459056353306) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 103914386186389) (lf 8043699246124900122670) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 13557309514) (lf 1548449) (lf 1548449)) (node (lf 2900082) (lf 129755928952906) (lf 2900082) (lf 2900082)) (lf 3293509)) (node (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 129751499767816) (lf 121509793849485) (lf 121509793849485)) (lf 2007157) (lf 3277175))) (node (node (node (lf 1206988891270283277) (lf 9298077833243826683932) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879686289) (lf 1157554855733985288) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 945840589646282774) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658288700)) (node (node (lf 954862087519273109) (lf 9298086847040151207976) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001260044443) (lf 141303753916438) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 9224480007033692536858) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 86441664369572614550798358) (lf 9372080992216517935150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 1157554859894734918) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136355079848104) (lf 135256305746036) (lf 136355079848104) (lf 136355079848104)) (lf 3293523)) (node (node (lf 1400875) (lf 9150566955237920948296) (lf 1400875) (lf 1400875)) (node (lf 6375989263) (lf 8559982881516640485388) (lf 6375989263) (lf 6375989263)) (lf 1135043461982617780) (lf 3473789))) (node (node (node (lf 43432789811215) (lf 8043591150937750011934) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424645268) (lf 1157533965281181708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101254) (lf 16375513110) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 115457138711704186634616894)) (node (node (lf 972878685320454280) (lf 7527091331768779194412) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 1157536165915082788) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 8707809048879858073636) (lf 8523603999) (lf 8523603999)) (lf 3408169)) (node (node (lf 1351717) (lf 8855337975369133785142) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1157559260223012968) (lf 57729796874249) (lf 57729796874249)) (lf 1639371844329504812) (lf 3539297)) (node (node (lf 59926403915789) (lf 9150666036628746534988) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 8707809035685718540300) (lf 5436448841) (lf 5436448841)) (lf 140204444672215) (lf 7527082309176361648144))) (node (node (node (lf 82209907429036952849072136) (lf 8855419026968287068190) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135252682399910) (lf 1157536164438687758) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711885001) (lf 6272640667264605274138) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 120409073901723) (lf 8855419034664868462636) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 1157554857747251238) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 135251339690026) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506485)) (node (node (lf 161631833538599) (lf 8043681238323460374586) (lf 161631833538599) (lf 161631833538599)) (node (lf 181424653697099) (lf 9224038644374604775432) (lf 181424653697099) (lf 181424653697099)) (lf 7584194665) (lf 3244399)) (node (node (lf 3288719403) (lf 9372026969911710318676) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 135249460641806) (lf 1728595) (lf 1728595)) (lf 136905775554777) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 1351817) (lf 9371765728147973521432) (lf 1351817) (lf 1351817)) (node (lf 3154436111) (lf 9372081014206750490710) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 945837291111366676) (lf 6107619411) (lf 6107619411)) (lf 9445854497302006923448)) (node (node (lf 7674638256168252850312) (lf 9372026940224896368670) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 1157560353694859278) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195851) (lf 9224119719063502241818) (lf 67626341195851) (lf 67626341195851)) (lf 3449251)) (node (node (lf 119859250970779) (lf 9372026947921477763116) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819226783) (lf 1157533967294447658) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 9224281857446180896810) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 1384489) (lf 8855355991966666555450) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 7748326140072920563720) (lf 119860593524939) (lf 119860593524939)) (lf 132507057856689) (lf 3408241))) (node (node (node (lf 13490135177) (lf 8855211860285916020764) (lf 13490135177) (lf 13490135177)) (node (lf 3288703017) (lf 1157502079175065608) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 8560181044298291658772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13946306040905085960250)) (node (node (lf 46732801187861) (lf 9297996775047603634216) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 141298653020182) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 137449289236506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408145)) (node (node (lf 8117414157133615939724) (lf 8855364992568851546158) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 14093918290) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 129756465823826) (lf 66527500509225) (lf 66527500509225)) (lf 3293511)) (node (node (lf 128104447402121) (lf 9372062984415078187066) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097464460) (lf 81373255860236) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727597867093) (lf 3473785))) (node (node (node (lf 13758505101) (lf 9298140883638609985564) (lf 13758505101) (lf 13758505101)) (node (lf 64325255864357) (lf 1157562552315494408) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 945846087204503574) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513900345131196)) (node (node (lf 47830836387863) (lf 9298239969427482083368) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 17248239642) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 108862657576996) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 8191210140627843104910) (lf 8043618184630142189620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661570236615) (lf 1157552661139882058) (lf 117661570236615) (lf 117661570236615)) (lf 2056395) (lf 3490135)) (node (node (lf 163831125229611) (lf 9372062992111659581512) (lf 163831125229611) (lf 163831125229611)) (node (lf 113813078204559) (lf 91268860657676) (lf 113813078204559) (lf 113813078204559)) (lf 69827109511255) (lf 3506559))) (node (node (node (lf 96217938927759) (lf 9297996769550045495326) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161703) (lf 1157554856002420748) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 1044946171204288534) (lf 8120901717) (lf 8120901717)) (lf 1153061708849987774)) (node (node (lf 50029859676187) (lf 7527172396562072010796) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 1125990077601628196) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 127554489745446) (lf 14967038159) (lf 14967038159)) (lf 3162411)) (node (node (lf 160532187676709) (lf 9298077847537477845046) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125705) (lf 1157562559026380908) (lf 119310502125705) (lf 119310502125705)) (lf 132507057627309) (lf 3309923)) (node (node (lf 130303739125925) (lf 9372081008709192351820) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965201) (lf 90169483231246) (lf 7583965201) (lf 7583965201)) (lf 1144050661371592886) (lf 9298077826646756917264)))) (node (node (node (node (lf 90169886736520) (lf 9298077831044803428376) (lf 90169886736520) (lf 90169886736520)) (node (lf 105015105904807) (lf 9298276025712291807322) (lf 105015105904807) (lf 105015105904807)) (node (lf 120410953392339) (lf 91269397528596) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979483)) (node (node (lf 679957) (lf 7379481348182792060968) (lf 679957) (lf 679957)) (node (lf 3825541145) (lf 9932382228) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 8560054946807259938842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761)) (node (node (lf 51129237069845) (lf 7896026214343152943150) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 1157554858015686698) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 127556637229126) (lf 1810593) (lf 1810593)) (lf 3473729)) (node (node (lf 57727112241189) (lf 9150512904345811009594) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315497035) (lf 91268592222216) (lf 7315497035) (lf 7315497035)) (lf 7986913395) (lf 3506545))) (node (node (node (lf 110512261243017) (lf 9371765730346996776988) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 1157518571849728008) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319253) (lf 9224263830953043476500) (lf 134704470319253) (lf 134704470319253)) (lf 16846119099)) (node (node (lf 12147957909) (lf 8043681228427855724584) (lf 12147957909) (lf 12147957909)) (node (lf 67624193450011) (lf 2105366) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 9224263834251578359834) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 34636696870935) (lf 9150548926545760272430) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704884297) (lf 17248911468) (lf 5704884297) (lf 5704884297)) (node (lf 136905372803273) (lf 129757942218856) (lf 136905372803273) (lf 136905372803273)) (lf 3162443)) (node (node (lf 128105521160329) (lf 8855365006862502707272) (lf 128105521160329) (lf 128105521160329)) (node (lf 52232104534087) (lf 909804095509020684) (lf 52232104534087) (lf 52232104534087)) (lf 13724918087124272185396) (lf 3219847))) (node (node (node (lf 11611119757) (lf 9372080982320913285148) (lf 11611119757) (lf 11611119757)) (node (lf 11363716799950966136852) (lf 725164211797442572) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804653068499) (lf 909820588183601174) (lf 135804653068499) (lf 135804653068499)) (lf 2089087)) (node (node (lf 5838921751) (lf 9372080988917983051816) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 1107970178647597082) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 129753378816036) (lf 6376087631) (lf 6376087631)) (lf 3326245)) (node (node (lf 270365) (lf 9371864822732938641460) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1157562556744679498) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3318163)) (node (node (lf 102266259734699) (lf 8855392030659290234956) (lf 102266259734699) (lf 102266259734699)) (node (lf 8191291231262545068174) (lf 111060070252556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826975260727) (lf 5829873768000938803216))) (node (node (node (lf 95668115996815) (lf 7896125284738862252062) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802102669479) (lf 1157506477624295438) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 90170288537626) (lf 8120901657) (lf 8120901657)) (lf 1056889)) (node (node (lf 3959676955) (lf 8855355984270085161004) (lf 3959676955) (lf 3959676955)) (node (lf 4228309039) (lf 11140382753) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 137450094542886) (lf 14966972575) (lf 14966972575)) (lf 3326251)) (node (node (lf 12148121765) (lf 9371873831031705026614) (lf 12148121765) (lf 12148121765)) (node (lf 972891882211819656) (lf 1157562559697469558) (lf 972891882211819656) (lf 972891882211819656)) (lf 8523751471) (lf 3309929)) (node (node (lf 8707709976289488486564) (lf 9371909873022863589454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448465) (lf 93468018163726) (lf 14027448465) (lf 14027448465)) (lf 66528440393833) (lf 9372080975723843518480)))) (node (node (node (node (lf 40134926016521) (lf 9372080980121890029592) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780697969082534) (lf 9372081028500401651824) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14631485651) (lf 111060607123476) (lf 14631485651) (lf 14631485651)) (lf 68727731871803)) (node (node (lf 1220629) (lf 8855256902879259574312) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 1157536164841340948) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 9224137733462011756570) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 8855337970971087274030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 13288128545) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 137452242026566) (lf 2105553) (lf 2105553)) (lf 3178821)) (node (node (lf 89464347826477860678582280) (lf 8855401027962940342330) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7315496973) (lf 111059801817096) (lf 7315496973) (lf 7315496973)) (lf 7986896979) (lf 3277173))) (node (node (node (lf 42333143965709) (lf 7822338307344378200092) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 1157536164036034568) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 747682203089190934) (lf 1761367) (lf 1761367)) (lf 68727732019293)) (node (node (lf 14295474325) (lf 9371864816135868874792) (lf 14295474325) (lf 14295474325)) (node (lf 138001394393243) (lf 141301337702422) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369941) (lf 9076861018447473901594) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 52231030431771) (lf 9298239972726016966702) (lf 52231030431771) (lf 52231030431771)) (node (lf 21743960140) (lf 1157536168196784198) (lf 21743960140) (lf 21743960140)) (node (lf 136355549880520) (lf 134156257230956) (lf 136355549880520) (lf 136355549880520)) (lf 3342667)) (node (node (lf 8560118005452542083208) (lf 8855392028460266979400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 52232104534031) (lf 84671790792716) (lf 52232104534031) (lf 52232104534031)) (lf 136905641074869) (lf 3391869))) (node (node (node (lf 918828892453732493) (lf 8043555122140730982430) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846777897163456660) (lf 9395511308) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 999917878962176198) (lf 14093533206) (lf 999917878962176198) (lf 999917878962176198)) (lf 8523833407)) (node (node (lf 84628054252200188107194376) (lf 9371729710346070769708) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 1157516374705487908) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 7453376408669798318116) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 1319069) (lf 9372026952319524274228) (lf 1319069) (lf 1319069)) (node (lf 4899528713) (lf 1157560358258262098) (lf 4899528713) (lf 4899528713)) (lf 68726792233005) (lf 3473761)) (node (node (lf 24741897609229) (lf 9298122895628379537484) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 134149814779916) (lf 5436465229) (lf 5436465229)) (lf 13798732086666477846582) (lf 8855193839290336739344))) (node (node (node (lf 1187857) (lf 8043708244528061857822) (lf 1187857) (lf 1187857)) (node (lf 135252682408119) (lf 1157518572252381198) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384921) (lf 8707601877799440515098) (lf 14564384921) (lf 14564384921)) (lf 2105593)) (node (node (lf 102815008792731) (lf 8855364991469339918380) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 1157536166049300518) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 127554758180906) (lf 761945) (lf 761945)) (lf 3375413)) (node (node (lf 1324087980348211239) (lf 9372026953419035902006) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874766045320) (lf 666607513118081032) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 201218144714798) (lf 3309933)) (node (node (lf 8707709976289488437388) (lf 9372062995410194464846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948553) (lf 127552879132686) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445145505848) (lf 8043492068447412797464)))) (node (node (node (node (lf 1188989886728962057) (lf 8043492070646436053020) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 855780147877691534) (lf 141298653020193) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852466261) (lf 134150351650836) (lf 7852466261) (lf 7852466261)) (lf 67627683373115)) (node (node (lf 5704687637) (lf 7600896320263237877800) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 1157559254585868308) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 127553684439066) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 121506572230805) (lf 8855355985369596788782) (lf 121506572230805) (lf 121506572230805)) (node (lf 2105533) (lf 13557047370) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 134153975529546) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 92919941079177) (lf 9371927876426256826426) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298815690) (lf 134149546344456) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 68727597867123) (lf 3375481))) (node (node (node (lf 1207006484530069517) (lf 9371864809538799108124) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686381) (lf 1157559253780561928) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003799) (lf 1044919782924828694) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672121417788)) (node (node (lf 2080579607) (lf 8855419032465845207080) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065261226) (lf 141304022384662) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853205) (lf 91270471270436) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 86441664369572614550798350) (lf 7527091336166825705524) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179225630408775) (lf 1157559257941311558) (lf 179225630408775) (lf 179225630408775)) (node (lf 1117024664621220008) (lf 137455329034356) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391829)) (node (node (lf 32438747504683) (lf 9298140907827865796680) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300615) (lf 8707556834106585333772) (lf 114912858300615) (lf 114912858300615)) (lf 136355885252788) (lf 3506557))) (node (node (node (lf 43433863553039) (lf 7527091324072197799966) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 1157536164304470028) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 16509747222) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153061709118619870)) (node (node (lf 7969822190145161560200) (lf 8855256905078282829868) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 1157552658589745188) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 93469628776486) (lf 14967070935) (lf 14967070935)) (lf 3424553)) (node (node (lf 29140078370853) (lf 9150485880549023481910) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 1157560359734657128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639378441399271468) (lf 3162467)) (node (node (lf 90673421238059478307651596) (lf 9298239989218691383372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965261) (lf 81373390077966) (lf 7583965261) (lf 7583965261)) (lf 140204444672183) (lf 9371765723749927010320))) (node (node (node (lf 82209907429036952849055752) (lf 9150566932148176764958) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 1157540562485264398) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 91269800181786) (lf 16711884953) (lf 16711884953)) (lf 3252619)) (node (node (lf 102265185861787) (lf 9298140892434703007788) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325179) (lf 1157560355305472038) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 137450362978346) (lf 1827037) (lf 1827037)) (lf 3522871)) (node (node (lf 100617059377319) (lf 8855337977568157040698) (lf 100617059377319) (lf 100617059377319)) (node (lf 181425459003467) (lf 9126985736) (lf 181425459003467) (lf 181425459003467)) (lf 7584194641) (lf 3260783)) (node (node (lf 34637770743847) (lf 9372081013107238862932) (lf 34637770743847) (lf 34637770743847)) (node (lf 5839167571) (lf 137448483930126) (lf 5839167571) (lf 5839167571)) (lf 136905775456473) (lf 8855211858086892765208))))) (node (node (node (node (node (lf 1220749) (lf 8043618169236979400728) (lf 1220749) (lf 1220749)) (node (lf 4228243471) (lf 9150666044325327929434) (lf 4228243471) (lf 4228243471)) (node (lf 7718232147) (lf 84672327663636) (lf 7718232147) (lf 7718232147)) (lf 9445854496202495295672)) (node (node (lf 7674638256168252833928) (lf 9372080983420424912926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 141297176461332) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694859) (lf 93468823470106) (lf 67626072694859) (lf 67626072694859)) (lf 3482023)) (node (node (lf 1286173) (lf 9298276000423524368428) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1157536166317735978) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 8707809052178392956970) (lf 1810649) (lf 1810649)) (lf 3375425)) (node (node (lf 26940786663461) (lf 9298077849736501100602) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 8559982879317617229832) (lf 1679437) (lf 1679437)) (lf 1153054011597586608) (lf 3441009))) (node (node (node (lf 13490266249) (lf 7527082315773431414812) (lf 13490266249) (lf 13490266249)) (node (lf 3288702993) (lf 1157503178686709768) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771155) (lf 8707754996888236507156) (lf 134704738771155) (lf 134704738771155)) (lf 17114833147)) (node (node (lf 10537345173) (lf 9371783751342576058408) (lf 10537345173) (lf 10537345173)) (node (lf 33539064422427) (lf 270358) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191345281055680184474) (lf 7748524308352129875994) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440913)) (node (node (lf 8117414157133615890572) (lf 9150512897748741242926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105521) (lf 17248698450) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098088) (lf 134154512400466) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342663)) (node (node (lf 128104984289445) (lf 8855355999663247949896) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472298815628) (lf 7305577262904345001996) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 68727597867061) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 9371927859933582409756) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299813) (lf 1157503178955145228) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 11140382742) (lf 135804250415315) (lf 135804250415315)) (lf 9445872513900345000124)) (node (node (lf 47832447000599) (lf 9372026945722454507560) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 1157536165243994138) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 111061680865316) (lf 14832803997) (lf 14832803997)) (lf 3195173)) (node (node (lf 999903581619609742) (lf 7822338320538517733428) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13826064583) (lf 1157554860163170378) (lf 13826064583) (lf 13826064583)) (lf 2056363) (lf 3539287)) (node (node (lf 102816082665643) (lf 9372081006510169096264) (lf 102816082665643) (lf 102816082665643)) (node (lf 122609439694991) (lf 93467883945996) (lf 122609439694991) (lf 122609439694991)) (lf 69827109511223) (lf 3539327))) (node (node (node (lf 113810124972175) (lf 9371783745845017919518) (lf 113810124972175) (lf 113810124972175)) (node (lf 65425170161687) (lf 1157559254048997388) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973385241) (lf 1062960569982205974) (lf 5973385241) (lf 5973385241)) (lf 2105473)) (node (node (lf 3959660571) (lf 7600977387255553949740) (lf 3959660571) (lf 3959660571)) (node (lf 4228341815) (lf 1157562554194542628) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 129753513033766) (lf 17114587351) (lf 17114587351)) (lf 3195179)) (node (node (lf 99517413531813) (lf 9371864823832450269238) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 1157560360539963508) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965) (lf 3342691)) (node (node (lf 103915460059277) (lf 8043744299713359953998) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448525) (lf 9076536752677232869390) (lf 14027448525) (lf 14027448525)) (lf 136356019486902) (lf 9371864802941729341456)))) (node (node (node (node (lf 1122313) (lf 9371864807339775852568) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 9372063002007264231514) (lf 96218744414351) (lf 96218744414351)) (node (lf 119861130461395) (lf 9224119715764967358484) (lf 119861130461395) (lf 119861130461395)) (lf 69827377979451)) (node (node (lf 221207) (lf 8855220874082240544808) (lf 221207) (lf 221207)) (node (lf 8120639529) (lf 10805739540) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 8707628899397204787226) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 33537051025421) (lf 9150404811357684154414) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 1157559256062263338) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 129755660517446) (lf 1777873) (lf 1777873)) (lf 3506497)) (node (node (lf 31338833174537) (lf 9371873833230728282170) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 93467615510536) (lf 5167996941) (lf 5167996941)) (lf 8255348851) (lf 3539313))) (node (node (node (lf 900812294652559497) (lf 8043618171436002656284) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 9127075848) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854716114) (lf 7748542319452104507412) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144052860663316666)) (node (node (lf 14295441557) (lf 9371846801737359360040) (lf 14295441557) (lf 14295441557)) (node (lf 67623924883483) (lf 141300532297750) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369947) (lf 9076743924857162055706) (lf 8389369947) (lf 8389369947)) (lf 3408153)) (node (node (lf 52228882915351) (lf 9371909855430677545006) (lf 52228882915351) (lf 52228882915351)) (node (lf 178126521466952) (lf 17248977012) (lf 178126521466952) (lf 178126521466952)) (node (lf 136905372803241) (lf 134155988795496) (lf 136905372803241) (lf 136905372803241)) (lf 3195211)) (node (node (lf 6789194545579406164104) (lf 9150512912042392404040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302214727) (lf 1062926485121318924) (lf 5302214727) (lf 5302214727)) (lf 13724936101522781667380) (lf 3244411))) (node (node (node (lf 13758603405) (lf 8043537107742221467678) (lf 13758603405) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 1157515273583230988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164807) (lf 945849385739436054) (lf 135804116164807) (lf 135804116164807)) (lf 8523833463)) (node (node (lf 13745439023113) (lf 7600842279266732589100) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 1107970179386490906) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 134151425392676) (lf 8523604059) (lf 8523604059)) (lf 3162407)) (node (node (lf 270361) (lf 7822347327737772490804) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 1157552661676752978) (lf 5436416071) (lf 5436416071)) (lf 68727060930637) (lf 3375457)) (node (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 999913480378728590) (lf 115458116829196) (lf 999913480378728590) (lf 999913480378728590)) (lf 65428660084791) (lf 6346391609265000529936))) (node (node (node (lf 113260302041231) (lf 8043699237328807100446) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322663) (lf 141296773808142) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 7305649328194964455450) (lf 14564384981) (lf 14564384981)) (lf 1056881)) (node (node (lf 6107160603) (lf 9150503889449974857772) (lf 6107160603) (lf 6107160603)) (node (lf 4228309023) (lf 11141128230) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 108863060230186) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 98967590600869) (lf 9371900852629469298742) (lf 98967590600869) (lf 98967590600869)) (node (lf 1044949476249747592) (lf 76974940848136) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7583948847) (lf 3178861)) (node (node (lf 8707655931444491223180) (lf 8855419053356566134862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 108861181181966) (lf 14027432137) (lf 14027432137)) (lf 66528440393817) (lf 7526974227183351070744)))) (node (node (node (node (lf 40134926082057) (lf 6346391615862070296604) (lf 40134926082057) (lf 40134926082057)) (node (lf 792729753094504590) (lf 9372081032898448162936) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1744981) (lf 115458653700116) (lf 1744981) (lf 1744981)) (lf 69827243696219)) (node (node (lf 1946361877) (lf 9150404808059149271080) (lf 1946361877) (lf 1946361877)) (node (lf 12416639129) (lf 1157540562887917588) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 108861986488346) (lf 122610245066955) (lf 122610245066955)) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 9150485876150976970798) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 13288611910) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 115462277578826) (lf 1712289) (lf 1712289)) (lf 3195205)) (node (node (lf 89464347826477860678565896) (lf 8855419042361449857082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114947084) (lf 115457848393736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8255332435) (lf 3211639))) (node (node (node (lf 42334217707533) (lf 8043699236229295472668) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 1157540562082611208) (lf 16174686383) (lf 16174686383)) (node (lf 65426915254295) (lf 765696601867108374) (lf 65426915254295) (lf 65426915254295)) (lf 68727732019261)) (node (node (lf 117110136348821) (lf 8855364989270316662824) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 141302814277654) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 9224434971037418749978) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 52228882882575) (lf 9372026949020989390894) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 1157540566243360838) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 135255768875116) (lf 136355549880488) (lf 136355549880488)) (lf 3490125)) (node (node (lf 8560118009301034123400) (lf 9150539933640156676168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302214671) (lf 7305604284502109274124) (lf 5302214671) (lf 5302214671)) (lf 138555110105300) (lf 3416479))) (node (node (node (lf 1171471) (lf 7527055295275178770462) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 10805673996) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568621101266) (lf 15570108438) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 8523800671)) (node (node (lf 972865490711117960) (lf 7527082324569524437036) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8389107741) (lf 1157518573728776228) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 7748524313849688014884) (lf 6376054815) (lf 6376054815)) (lf 3309863)) (node (node (lf 1319065) (lf 9372080995515052818484) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 1157562557281550418) (lf 57729259986953) (lf 57729259986953)) (lf 1639378441600868428) (lf 3490145)) (node (node (lf 59926403964965) (lf 8855419052257054507084) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 135249326424076) (lf 5436465225) (lf 5436465225)) (lf 13798705064518622036022) (lf 7527046280379342618640))) (node (node (node (lf 9346855575561) (lf 8043735266125826129950) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252279746726) (lf 10805690382) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564368585) (lf 9076536759274302636058) (lf 14564368585) (lf 14564368585)) (lf 2105585)) (node (node (lf 120407194837147) (lf 9371873825534146887724) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 1157540564095877158) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 129753781469226) (lf 761937) (lf 761937)) (lf 3391797)) (node (node (lf 161631296618535) (lf 9372062982216054931510) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663051) (lf 81372987424776) (lf 1663051) (lf 1663051)) (lf 201219084238894) (lf 3342701)) (node (node (lf 1433647) (lf 9372081009808703979598) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 129751902421006) (lf 14027399313) (lf 14027399313)) (lf 113643749955257345633878072) (lf 7379454317788934766616)))) (node (node (node (node (lf 11342585993) (lf 9371657643955939688476) (lf 11342585993) (lf 11342585993)) (node (lf 3288719405) (lf 141300800765985) (lf 3288719405) (lf 3288719405)) (node (lf 7852499029) (lf 135249863294996) (lf 7852499029) (lf 7852499029)) (lf 13946306041455445950554)) (node (node (lf 29139004497941) (lf 8043618178033072422952) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 1157560354097512468) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855819) (lf 129752707727386) (lf 138003407855819) (lf 138003407855819)) (lf 3244303)) (node (node (lf 103914386186381) (lf 9150503890549486485550) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 17248632906) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 135253487173706) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 128104447402149) (lf 9150666026733141884986) (lf 128104447402149) (lf 128104447402149)) (node (lf 990906280989769868) (lf 135249057988616) (lf 990906280989769868) (lf 990906280989769868)) (lf 66528306159669) (lf 3408249))) (node (node (node (lf 1207006484530167821) (lf 9371900838335818137628) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879653521) (lf 1107974028146950152) (lf 11879653521) (lf 11879653521)) (node (lf 65427317907479) (lf 1098962979258581014) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792886373586534460)) (node (node (lf 3691192343) (lf 9150566937645734903848) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 10335035418) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 93469494558756) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 105014032031887) (lf 8855256909476329340980) (lf 105014032031887) (lf 105014032031887)) (node (lf 179226167279687) (lf 1157560357452955718) (lf 179226167279687) (lf 179226167279687)) (node (lf 2056429) (lf 137455463252086) (lf 2056429) (lf 2056429)) (lf 3424597)) (node (node (lf 1342104577880981547) (lf 9371927884122838220872) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912858300559) (lf 90169349013516) (lf 114912858300559) (lf 114912858300559)) (lf 138554908508340) (lf 3539325))) (node (node (node (lf 1215997190170869775) (lf 8043600158137004769310) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 31339772698647) (lf 945844441829752844) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 16778215446) (lf 5973401685) (lf 5973401685)) (lf 1153061709118619838)) (node (node (lf 1269787) (lf 9371765739143089799212) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1157554857613033508) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 108862791794726) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 1315079681447624741) (lf 9371846809433940754486) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107132035271) (lf 1157562558757945448) (lf 128107132035271) (lf 128107132035271)) (lf 16175177901) (lf 3195235)) (node (node (lf 90673421238059478307602444) (lf 9372026965513663807564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 9529638926) (lf 5436448785) (lf 5436448785)) (lf 136905775308983) (lf 8043618164838932889616))) (node (node (node (lf 79724190736521) (lf 9298140884738121613342) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 1157552657113350158) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 7748380193164053757978) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 119857371906203) (lf 9371927868729675431980) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819292335) (lf 1157562554328760358) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 8560199070791429079082) (lf 1827033) (lf 1827033)) (lf 3359035)) (node (node (lf 11678318759) (lf 9298059835337991585850) (lf 11678318759) (lf 11678318759)) (node (lf 181425459019851) (lf 6272586614173472079880) (lf 181425459019851) (lf 181425459019851)) (lf 7584194609) (lf 3285391)) (node (node (lf 25841409253391) (lf 8855419057754612645974) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026200147) (lf 693635708220522516) (lf 63228026200147) (lf 63228026200147)) (lf 136905641238713) (lf 7527055291976643887128))))))
set_option maxRecDepth 524288 in
private def p27817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c02987dd105a054411784bb05ae25c435286830d6e045408b80951c3e38ba511c6710cea25dc28883230522288c6e888049c5b19c433a897712de19cc4bc85a51c5a16dc51e4e2d8ce219d44bb896f08ca19cc4bc85a50cce17dc3d086850d4e19dc4ba896d0a9e259c2a888df012e14542858e33074e25c6018804b0fba0544716496d812e19c433a89770cee25d433989790cce28ec5ac83671c6625b43c386850f42288c4b8896f0b4a11942fb49718ce219d44bb80971476288c5ac836716760d3420b897108c238e619f8e37866638d66b7871e94470a3c1488899005a20124b8c09714762d641b386710cee25d4719896d0f0e1a143d086b1144619d44bb867312f2199c288850b0bee17d42cd85a712e210cc4a180d3016220124b6c0970ce219dc4ba86670a2a142c281858307ba0f641f2896712da1f741d3807f07a138ce116822f113200ac3ee4e318a220c8c6e849718b82025c33885110a062d641b38b3b08b611044b84e2f81be025c338867512ee19dc4ba867312f2199c28a85110a160ca418e80950866048c2cd882d0bee389408487a10aa2153c34288df12ce1a9c1d3804b0fba08bc716c3e500f938ae2458b429c5308bc1f285829c4f0b4431f4e2585ae12ec2fb863f1c471e7c710c7b70f69387e23680d9100938766a981c29c37145419483270096021a70cc3350e3a385e6d281649c2b059c12a4e139b7a05e2707c6cb1b731d3438d415f95ba057c366c6cd1b720cd2706c5150a22009c1ba4097863a025c1918e130cea19cc70682550b71025e7098323063a383c04b8df98b36096204bc09702b61534338867712ea19cc4bc86670a2a144401881e911be385411482d503be1bbc37886830d0e1e143dd863f09ee160c28e8df8812f383c70985410a9a19c433a89770cee25d433989790cce14542858329063a049c41684bb05ae18fc3da86830f0a025c2db8ded0ad2259c0b383dd113208b429085829c1f384c338867512ee19cc4bc89430b72169c70780969c27002c7094e158ce219d44bb867712ea257c29a851f1655384e00385410a86384633b86730a2a142c193831d03d60e7c2b44e0f800e00c42a686710cea25dc33b89750ce625e433385110a1638340ad81e911be08a416a81df0de210cc343896f0f76169425a863e9c1b19c433a89770ce625e4191831d04b6250c705c5a7165d382628d87151c0f1eac3ae4adf961a29940ea8ade9c0b19dc33985150a1615a42a0839e812f2a74338831d0a160ca4093882d1c06025c4024e038a220ca419180d89c03002c0fa4dff961a080457d4dfd96a2024455c4d83871e360a6fdc5150a2237e600083749bef0e3c0ea80770fad36b6367868d8f561a3236cc6d91b5a0cfa6fac24902c9051618a8503028937ce27d865b0f821d3a6f8c6f7049d37be0aa82db05ee0caa6f6c4c3073d162e33b858a8e131c241854d518a3635440e04deb8af615d26f4c183035d379e35e82b10d121c0a6f2c68b0eb5378e0be82709bc313ec35b87b70ea1377e3db86ee8e7b1edc39e47578d121d5c27d47378eb21cda3e0c7c30f8137763db86f69bb70c2c37b87b70e11376628383748a6714cc303423984720b740b381ea95cb2b94573832a9baf055c6e88511065537563d186f8960311dc1f7837495d32c0c580832a95172ba4575832a95132a24545832a9ba70dec6bfcd7f038537460ab80da8d3b1a743d6872e8da3146c36881769b9f018c391869f8f321a7a37fc7c30dfd37363db86b69b970c2c3c4878b0e193726335866f0ab1371e3db87849b8b1e643d74dc389f61d243e1874e9b831b943b7c7ab0edd24de6bf837c91a719dc339867113ee15b44f948a38ce6234c49048a18402081453a489b8cee19cc338893b126e153c49147258cee19d4451889b0a3e2282374c74d0e4919f633e86e89b7f07fc0e24dbd9b261b3a376c6750a22142c2cd8433084626da340c6810dd936ee37683311b731a0438e4db7800a07aa6dac37f1afe07126d9cd77067936c634086d89b5f1b641a08dad8d021c9a6d5c7ad0d3936a633b86750a6a14dc1a68185067a05dc6d3c7250e9a1b5a4b9c6770cea148c29289729b0f361c28d47318f321cc26d2c6810d99368e6c986e48e771d3439d4da1806e299239cc77f0e71367e10081c09b3b146c368c6d10f5a1d7a6cdc20502f536661d78b3e9b2f2b140478aac928319d43388323062a24fe13885e2927b19dc339893d127e153c4a04d958a22142c00584329b271eac3624d8b8cea19cc191831d0b72362c12a4d918f561a526c7cd7d06f936366a787309b1719d4339842d0b6d24e62e889389b1317244fa4d878eca35a6399837e91a719dc3398d6911a536161c68d8386fa36066b883309aff1bac399c74d0e6535f6399851b0cfe1d926bdc37f1af30d046bbcd5f0e5d35d61c68d7386fa0cd46b8c72d1adf1eac38a4d6d8cea19c422785e09ad701fc0384d698cee19cc2a985551269234e469854f11a119ee373867b0da205da6b3c26902f135961c683349ac7146c1a08d618ebe357e3d687208dd31ba40e14d5d8a3635440e24d5b8f321ba26acc67d1aaf1d8428d4d558aa615545044d538a3635463748d4f8f321d826a6c6e71a971eb43684d49964e16445974d47840207126a2c20102f5350e1008b0a9a830c9c191817d0361) (q (ReplayFast.packedGroup 6 0x1e840e481cb0d0a248c4c4870b05d20c2a0efc6670aa2077c2c1878706621a1438d87a10cfe17dc36585a702c504960078323064e081c33886df116a06bc3ee867313ca19dc4ef85150a160ca418e81f5010e23cc3f3855115be29940198077107a2a04092820f039a03d403646df8cea061412586770a6d1b6e0088a38849719d433889e30cee277c12582070fba1b6c18e832703ea0c8c00081b88db7081c3ee86710cea278c33989e50cee277c193832311e615445ac851f0a4226ac45a80270371081e004820684a7358428d424b916a148459541df8452154416a81df0b06371c37742078cea19c44f1867713be081c29088b502d219c433a89e30cee277c103851f1356148445a824b0fce1f7433989e50a160ca418e88f30aa22994019883d0016049a125c51506520c9c0158086840f081c338867513c619cc4f2824b0b4a25ba125cb2f040f2cac1688671049625340ad867513c619dc2cd82530dee22d429e828f0ce219cc4f2831d0a160ca4093883d05ae12ec0a6851106461b7c3f38207001e004406e880e840f19dc33889df07ca08b433989e50cce0c9c18a81970db61b7434186850f6a1a9c385863f00f60c2c02b82070436226a36fc6770ce2277c116867513c6199c28a8329064e021c0078029032e203c36f846d0d0e1e942fb46f78ce2092c0b5894c85a319dc33a819f0a6d092e33a8673048616e4338867313ca19d44f1828b05a2169c0ad866704961bdc341879f0bee11944b7cd9513a525b628d8d8d06f5257e19889439c1e058246fc6750ce616e2430c6750ce2278c33989e506460c742cd85a70b4a25344e9825b012a02dc058883d101e053425d82d7022e11b414880d50f6f1adc3db86ae905b1a1c3c447dd8ce619dc2b4854d0cea19c44f189e50cce14441948323063a1f740268007107a218400080dd105a203c4a6846d052238942cd800904b5218633a867113c619dc4ef851d0a3e37ec4d5482d8cea19c44f1828b0ce627942d3854d0cce144419483230fba0134003883d01ba3894236880e8fbb153433a867113c619cc4f2867713be199c288850b06520c8c18e87dd000a05b40b4800b129a22d406e81270b4e0a2c290880f107a11b471247dd864e0c74352c54303d5057e193831d02da00040fa41398cee19d45ad8ae1035614f2055ca3306a628e204bc327064606c4029c005036d011e33b86750ce619c433385110a1625e44ba897710c2257c1f084690a3e25b40af80ab100a053c148804711be08a42a885830f0e1a143588053028a0352029c053006219c4055880510c2257c28a8329064e003c00980870fb9014e338867712ea21844af83e10cea25dc28f867312f2011c46f85510cce08a42c187890d0e1d5438687870d0a1ac43c286830dde1adc0af809716c2169c4a182d501562014148814f12da11a4191831d03be056c12d8095016e034409c882c808f19c40af896d0cee25d433a897710c2257c28f80970ce625e4191831d008e169c4a1805312ce153c5ac86a50172096a352c6770cea059c29e4145812a10ca029c6710cea25dc05588050522053c430895f08d219dc4ba83e1028a25bc0188053009620b43ee822f12e21a9435386a90d061a1434386b70d621c343aa813901a525be04b85150a160e9a44cc68b0dc5011e33880ab100a057c33b8975012e19cc4bc85150a162d842a78967028a011c1d341458ce202ac402886112be003c0098e1b0fb902ae4b686710cee25d433a897710c2257c28f8469012e19cc4bc8667064e0c744b788991c06025405880ab128620b4168828b0bee05143cf81f50d06056c6f8489992da19c433a89770ce625e42d38899128525be0af896d0ce219dc4ba867512ee025c33989790a22142c46f855116c2169c4a180b10865057e0af86750cee218429a48998162380a023c0310ce219dc4ba867512ee21844af851f08d20f8433382910bee1e843428145029e1a9c41680470fba08bc03e4145806219c433b89750cea25dc430895f0a3e11a433989790cce38940a2854f0fba012c4b3415f8b3625b420b86710cee25d433a897710c2257c28f8469012e19cc4bc85150a162d642a8854f11be259c1d380310096014c3ee882d028a0a3c14588991286059c0af496d8ce619c44bc867512ee25bc2d2867712ea21844af80970a2a142c1968967074e387c5b0855100a2237a430c0970ce219d44bb867712ea19cc4bc886112ce153c4b6896f0b4a16dc5b0496d8ce219dc4ba867312f221844b3854f12da003c04b851506520c9c5118e2d010e29943ee8035016a20b2716c007144725b400785110ce219dc4ba867312f221844b3854f012e0ca41918a2290c3025c28a850b10c20e9a70fc6750ce616da430c09710c225b400786710a220ca4191800714472a6c06e8805019e2ae2430c0970ce219dc4ba867312f21454285855111be01441d341458ce619c44bc82d7097619dc4ba83e5045e054433a89770cce0ca42fb879f0f421a0c34286b70d4e1d4c08a807909f6037c0998057028a21824b6c5150a2225b428e83750ce219dc4ba867512ee25b42908027113104e6339867112f2199c2818329062a12ec16b84fb022a0c2c09c80df028621824b6c0970ce219d44bb867712ea19cc4bc85150a22142c194832312da15442a788df12ce288c71683a70062) (ReplayFast.packedGroup 6 0x255408986b90d7a1a1434486f90f7a051431f815b0a9a07d412746ad8d6e288c33b86710a2a1444285850306520c8c18a80df028622140728a0b129a204c06c89df1246299c5a4839f071e0492253c6b70ce619c433b8a1505ae12ec33a8a130cce1444285850306520c8c18a85a508ca270c06f8143110a039450584ab094e18241fd863b0f721a1439f86ad0849270e33886750cee284c3398a150b4a1adc16b84bb029a288c33385150a22142c19483231b8e204c06c809502261af434487bd0c7e0e7c0928923072a299a35bc6730ce219dc50a82d7097619d4509851106520c8c35b80df1386003c50189fb1b8e204c6c680d89b8f11940a6829101421ede06a87b70225363600189c29573248c21749c38cee19c44e18a0313f5270e33886750cee284c1938315063a0c8c6eb8813052211b428a83291446021c3f58673142a053433385110b4a02846e386830d5e1e7c06a85f7002614741ba89c2940719c433b86b71406282c2508ab88e2b1c5419a4d438a22140c1a38454957319d433985110a1610c42178a4b817216e2501c47f0d6e041c0818545063a0c542a482bc8d6f19c433b851106520c8c35b8a03102603644ef89231595280e08b86710cee0c542818329028602f4442494d8ce219dc18a8503022e0ca40a188850ce6285433a8a130cce1444285846d05220314501840d08ae12a42e08609129a166c217494d85ae12ec31d8e230be51ade04781178ce619c433b8a1505ae12ec33a8a130cce0c8c18e8d430d061ed408b894d0a9a226c31f89550b361ada4a6ca2314962ae4338867714460c74193811703ea24140ed8aa28d6f169412d80b913f5045e00281168d5b025405080d91025093e1d1824b024905162d3828b049d045e6a186830d6e19cc3388677142a12ec0a68a230cea284c28a8329064e021c3f58dc713f6045c2cd85a712aa05144a68033120a059c6c689c30d5a02c46f84d8d8a2a14446c641458cee19c46e389fb0a22142c0a241178cee19c46a186830a2a1ed435b8673142a0b5c25d86670a2218fc2a68de1022e36366c68374822f19c433b83290646144404a80dd1026027c4aa8515064e288c04387eb13861ab408b8167006624126f0c6710cee145419383291446021c3f58673142a12ec0a6850b1bc137c633886770a2a0c9c1948a23010e1fac288832301ba28a400988129b8f19c433b8515064e0ca451180870fd61ed435b8673142a0b5c25d814d0cea284c333850b0b4a18fc2a68dc71bc3253401a83a70249371e33b86710a220ca419180950142371a08bc6710cee145419383291446021c3f58673142a0b5c25d814d0a220c8c08b8a25012a004c6e3c0dd1025363633886770a2a0c9c1948a23010e1fac6a186830f6a19cc50a84bb0cea284c333850b0a6e292c0198035120a04940b383a712aa153444d4d438ce219dc0a68a230cea284c33385150a22142c19483270d5e1e7c6a1881308da0a4406980d1001e0254050808713f61fac00989c306ea10cc2cd851d0bed350e701832706460c7418a8b3d8006375a3cbc14f0f2d1ac63d186b095031454194832700d20212519c25511bd288e33b86710ce6285433a8a1306460c74004800704aa25542d388df165d25c64b88b3c94331c2c18549e3829e035403e86b10f461a9a3a0c6890e81277e33986710cee285433a8a130b4a169c4fd80b112a91bf634586fc93a70c9c191831d062a00046eb49ab9bc204524c4c7590d6925de4ba83531a862be24bacaf304022c124b8c3551479203e291880e92df2ce41d78b44929b0b5c08b489b8b4e389a41ec28b0bed1d5633b86710eaa147c44d47558cee19c441e89c28db7148436d474b89f601e434387548d531ac43d187528d0f1a1c35446c18d161d2a34ac7c30d8119e639686790d2a00fa3d4c00106d91e5e06a87b7022d1b7e3d68796815702ac1ac86de849719dc339867104961ea450a49238cea19cc2dc80b90b6d1bde193831d03ea092c37b48b582c622be12185b8913714944634861871a2d2a41ec521115d203e00a8a388fcf19cc3388675142e19dc50a85150a220dd44e3851f002628e23eec6750ce619c450b85c914091ea62a989088def19cc3388677142a14541948327063a021c0fa87ed121200dc2a98a648ddf19dc3398327063a1a942b4424b8cee19c412546df86aa2ce2356c6770cea14f43388a131026231c4e18525002e28e2125c54f0aaa2412103c6770cea1454288836d0a69077e33b8675034a14da092c24b040e1f74338867313ca19dc4ef86750a160ca4193831d024a077c0fa88f30aa2299451d8003024e20f401987e7003e008429e41df824a092c28e82070fba19d433889e30ce6279433b89df0cce144419483230062000400388611476286406e8551101e23cc2368291008617dc3f387a9045e0f9403e81c98d161ab2092c24b0a3a081c3ee86750ce2278c33989e50cee277c333851106520c8c18e800f024a001c06e880f08da0a440e487e700860104479883d0aa22a6c712809f0b36096c4a641c98cea19c44f183290646003c2888125000e0374407829108da053c018824b0dbe147433989e50cee277c11783e50026077c479804d107a0b5c0e4894d11be19fe2d3809f1539072618e87dd064e081c0f6824b0a3a19c433a89e30cce0c8c12d859b0bee))) (q (q (ReplayFast.packedGroup 6 0x19cc28a83270652012404287ed0a160c74093808310990a3e5248a2900ee29b2025c007009504de1d78a788097012402540838ce219cc19483230a22037440a80250a2a142c1b68433138e27f400980a11451012e01286730ce21454288800906da10844b889c6809319cc3388675142e02c440986730ce219d450b81370f6e04dc1168847005219c433980490fda0544007804b0eb21aac03e828f0f1e1c4c37187890f161e9435a8675142e199c04188cd005a06ac40a846d01aa17dc04a8420851f00c405886730ce2199c28a850b0fd5020e0ca817107a1012e3388673026e211c116800f0cea285c37083d102e20694466828f0329012601081368053003c01286730ce219d450b80b106521454288850b064e13e427b83e507ba1fb44f28083005600a402580490062233440a8909109a0a3c1698797014220fa423c5150a220dac09b453d9532096c1248956845b02c43398671045a08bc466802b0fd90f4628a8503064e0c541e84421804a19cc3388675142e14442858323063a096c219813992ae16a44fe41378ce619c44e3800f004a0ca42818315028e221c423881502722d6c53f8137156d04e63388673108e20544e3800f0cee19d429e81ab0272000c3398671004a14442858323063a096c4ab8421153a028c40f41398ce219cc42388150a060c541948147110e271c007802502722a8c09b8a70884319cc3388503062a0ca40a3888704922a1c5368137826e1082423c3290a220c8c00180d88843052c33986710cea285c23480b10a3e0f8401286670a22142c2818291018a281422d85c10bea1e843d387a30eb21d4c35a84fb01aa108441fc095103f10cc4fe43d187a2086c3da480f843624ea3dac6730ce227dc40780b08d731d64355415f845e0f9403c4025903e003c3da851d0d72166c33986710cea285c05886770cce0ca4285831d0002237c093884d029a00944e3853d07c211a4011801f102a1fb4148822f0bee1e843d186a70f0e01f471480330a9a057c48440258ce619c418e86b90a160ca40008127109a0534002800f0f6a14742cd8675142e02c43338327004a008440a87ed052211b411783e50bee1e843d186a70f0e01f471480330a9a07d4484481f903e1454288836d06461ae418e824b001228ca419c6750ce2178240fc6750f6a19dc29a47dd8fda1b6c46647b58ce219cc3da89570d7219d450b80b106521454288832706461f7406e8375102a271c28f8a39002e23340b581b88fbb19c43398675142e02c43ee88138a3e14844e380271199203e2b7893a8fbb1f7433986710d721ed44ab8323063a025c0ce82548fbb19cc3388675142e166c3ee829108da199c2fb87a10f461e1c05885150a22142c466822d0002092c531836b1672271c1a787eb8b0615341ca83a713c91f7633986710d720ca4288832301b220523dbc28f0522233401688148f6b19d433988ae8d73000c35c86730ce2145428887b506e602ac4e347b58d72081a2f2c9790bca1ab23cfc0b10ce619c428a8511064e0c8c0dc8373119a203c4e346b9800e092a352c1d715b9092e491824a894f19dc33984a70249092e28586b9063a0ca409386a504720ca418e850b024e19dc33981250ad2092c532824b16a22a6c33885110a1610c420d883f007223e2352c6b91b2e19dc339850306520c5411c81250ad2092c532838f168e128407f86a5028d08e628a82388d5b19cc33887dd0d5a281239fc4170b6d1ae649186b88df31ef435ec7590d791bbe33b86750a6d1ae62dd86b782da237a356c0c7157516ee191831d146503c62dd8847106603c440f45bb8b76219c072899c8d4b145428583c50d1705141c24689958a2ccc1578b028d0b1a2c36146839b96160a31fc0b10cea19c44d28521114d16ee07580e31101045e15781c2816319dc338850b06520c7451180b11096049c0018116816719d433980b3016a16ea08bc1170a2a288c11cc50b073e05162a083a6822f19c433b8515064e0ca451180870fd6045c18e850b0162212c093814500161a920a2c50b14460c7419486710cee02c44258127064e380208bc125144619dc3398671120a15a41258da08163288c33986710cee285433a8a130a2a0ca41938323063a0c5408b80b1010e375c3f58813028a049401a8a25019e004452488c71246299c2d389550472129e2b4824b14c908e6193831d02ce08e4127c54303e9051628a8a230d6e142c1cf40b18d6e288c28a850b01620e7c09240b1829a19cc3388677142a12ec16b800f094e27ec3568685022a288c193831d007224141278a230ce219dc0a68673142a12ec16b800f094e27ec3568685022a00e448283870162204c33a8a1308da0a440a2809f12aa1a242cd81170cce0c8c18a854d0dde18fc0b387b50d061e7c2f985c104ea011c0c0826915e11a2633986710cee285425d82d7001e129c4fd86ad0162204c33a8a1308da0a440a28095013e2554191831d04b11a163388677001e129c4fd80b1102619cc50a84bb05ae1ab433a8a1308da0a440a2809f12aa0254191831d1bf21af434487bd0ce219dc3398a1509760b5c333863f14461adc28585150a9a0e8c092831d064e092c127c00503e905160a687b681631ab435b86730ce219dc50a82d70976053451186751426199c28a85110a160ca41938323063a03644ef80b1012a) (ReplayFast.packedGroup 6 0x2d2a40ac81515e11c963aa86770cea1ca43078725133e14944be47298cee19d43398728908f2d5421d8aba8f431ba41a047558cea19c405887550f42148c4e2483f8a42148c48b483d9266223c2928914824f128420a40a7814e049a419c64f1661207e27c86770ce2262c2b6898e8ec71d8c28d48138cee19d4409897312b614844ae4815966209a455648138cee19d444a88970a3e224a407cd9d02f11fb61d7864f016227d428f836b13651fae193831506460c7457447e796962cd433885110a062ac422d8441125d1f763398671125624a43dbc60f0c1a36d23dac3af16311e9645b88b90a3e22a23d0c6750ce21d54465479f8c9e15da11cc6750ce208e22e4c6770cea249c492851f122508e611c85c90b8e171448645c98ce219d411c80470b9224ba3cbc72f0aee1de63d687788f1336bc0bd47678ece146a3afc75f0a351e1e21a83408e5719dc33a86730aaa154c394ca11118a14944e046f78a2a14441b546e38b262cc2370c439164d1b6630d861500491b0e30c861300491b061d78b3a8d6b0e1c1be46b38ce604944c3860d13051ab6468856b119d1aa633886a911ed1aae0de860f12511aa633b88f50ada233a353c203038117d610181c48be30d4c19845e58ada272229eca6b07262d9227cc5710ade02c2210c393084113de4ec89d70aa223aa253c51b1ac20cf2210c1250cee19cc4e483e18ad6239c2a889ca87bb244c4d9856d13590f462f68b0e86e30534050828d01a90dbe05a82e301b50d762ba837b051f1ccc3c04239921e24e4496422d8ae614842ea420786de143c1b8413b85ca192209cc673053a16cc30140db82aa049a057c2d70c7900a614b8028810704ec24686c10d85016e1248c12809310b4209402d852211b427d86a901a100a623a80d8804b19c43398025102a380c0018028804b00a401680030052009454e8005084100b601286730ce20ca4288850b063a0254219802d024e0122014c6710ce60ca4191851101b6205428a8327005a021c3f687e70cea19dc29b86710ce614541938329005a021c3f683230a22036c40a87e7005219d450b866708da0a4428e80830f461e842fa85c10bee016c057832706460c540d780c5841e030e13a8182815f009433986710cea285c0b58d950271020e33886730a2a0c9c194802d010e1fb43f3851d01620f9411781510052015c333850b0d4e1e1c03d8e290022153446683a713ca020c0b486f680b7016c016c0010012001c016405b804a19cc3388327063a016c002800303d610844848ae114ce0754587408584022be202dc6730ce219d450b80b1065214542888327063a021c3f6823913ca020c0f8805b06ea271c2a0851f168a0e3c53140838ce219cc4f28909006e129a02dc51d0ce219cc11c89e50a2a0c9c19480870fda05440148057016219dc333831d062a15342b48e2903d61e3416885410eb20854355893b02be0e3c583820115e9012e36c8178809327f4050884c805300a402480250ce619c433a8a1706521454193805b1ada0f4402587ed010a003c1b3828e8097020c20b804b005229c40128a83084219cc3388003000e02bc05a8a27148e20544268013002200cc056c9430665020e01280291506012c210805b009219cc3388675142e0ca4281832706460c544fe85a912ae10440a38a6f110e000c0568a27102a004c00880c3138e23344bc8343035e05f43da405b8052009454186730ce21444285820714f900a602483290a220c8c1ee802906ce036c3398671102a19c43398515064e0ca402483dd00520d9c04287ed0a060c8c18a8147110e016402d893b13ee0d0c5028833018a1ab45158979002209e40be88cc805b00943398671065214442858323063a096c06e84210866255c40a8083153900a61ee804b004a19cc3388675142e02c4288850b064e0c8c18e802904b60d744ab8521119a06e40168a9308662054041c0a313f900a61ee804b009219cc3388675142e02c41948503064e0c8c18a80290a4223340dc802b005a1fb440a8147110e016402d893b13ee35041a185e4805302541ee86730ce20ca428883230052205400180da805319cc3388675142e11b4116800f0052020a116c04b0ce619c433a8a1701620ca428a8327064602140dc87dc810719cc3388675142e0a440128b5b00962b74510834d0162199c51c80d5045a1ad43ac87a70dc21e342fa85830b1a020c28d81710eca1d740ca874d0f561c6c36283310aa605821eec3dd051d0d760128b5b15ba19cc3388323063a14f2147c0b10ce619c44e383e10cea285c2348049066e147c1ae872b0eb21e9c02580250cce0c8c18e828f04b6108441e8956851f19d402486730ce20d2405889c707c2285c23483370a3e0d74394878b0d66009419485110a060c8c18a8095028e221c0a5828f089e000c51e80db148220542f880d4851f000c14743dd8ce619c44e383290a2a14441938323001e02143f6801301b620521e8ca8314fe17b4542428f804a28f433986710a22142c51b8207885e10644fe408394fe19cc3388327062a020a025c00b0095020e57c8205101d012e339867106521454193804b0fda0014042404b800a0024338867306520c8c28880dd102a0094285831d024e0a3c42680a1103d012633886730a2a0c9c1948049010a1fb4025800b040e1e7a025c04b0ce2)) (q (ReplayFast.packedGroup 6 0x75c28d8d570e66356c3b481c1071a2852519c69b0e3928ae34081c094530a443884a279aae356c6cf4a2383160582510c253142f0ebc1a04a1586f615bc2ad4a1383fe283e134817a941702446234a079a9a0702501c1ff02f527f60468ba493f7094c19f49f7871a25b24face09047127ce29c8535054227b6239860293d735c41bd49e9823a00324f3cd5703fe356c0e049e583161b42200c33508020df24efc1ff0381274e1ab833e93930e341bd83a9068e0d3411c49c784ba06140c049c386b22e0a4d7c3b11af20dea4d6c29504e90ae615a82b906550b9626582e501b526960488c3c933b0e4c4c7c077007926360eb898a8f231e441a3498b832605824bcc25d030525de21a83a9069525d66ad8d93127525ce1a3834d066125a60c1818103ee06144b44971869a25ae1d4834692d307044aecda302c1256e36586eb1275255e1c689559b020dea4a6c7190ed215724a1c6811277058444dc1c10f8706140fb817e8f5b17b43d5c75f0dbe175a3ccc09118691e5631885790aad1e4e15281c48f230ea41bd478b8232040a3bfc39306f51dce1d883408107052c041402d829e00b23acc0c512ed1bb604a86ec8ba303142e8437188ce0dc2057c66b015d1d36336889a8e8b03144ba4713852a378a299c6750a6517de33685f6822b053408a4113829a044a32dc6690cb517ce33685f280fb054403e407982a201e22c1c66f0b0503560a780d481a3053c06840d3829e034a31dc66b0c7518f6335863c8d7f1c4c35f47058eb21d1234dc7050d351a4e38286928d331d3434c46918e9a1a42378c78b0de11d263e187488ed71dfc3ca47698f321dca34bc7990d2d1d963d6876a8d1f1eb4347475b8f561e4a3a9c7ab0ed116663c885988a371d9428d44fb8eb613ea3a8c75309f51d3e3a884fa8e1f1d3c27d430b8e1e0c2a386c70d061504f60a5813c80f7054403d436f809a0dba09dc6730275057e0a8815e927319bc714493380123812469c3ef1bd922ee27c88d2810f0564043408182b20202091c1550245051e0a981468287054c0a145898cee16222c3c6770b0d03760ab80dc81af055c06b40d982ae0362325c6730c95181e33a86068ccb19c433246058cea1812301c6750c05180633a86008cc719c433146618ce2198232fc6710cbd1976338865c8c9319cc32446478ce6191a322c6730c8900a60ab80288f470314582470b832a0c2c38586dd8f461b72388c30b09f63794388488583ae1c82383c30b05621bfc383484d8122310a419c30b0e261c423bdc18d02f101fe03f806c8dc31b8469f85971a511b862ca85931a55087628d8d4f0ef5085e10b8311043908e61c68330818b03140ef89410a8e03140ef86e0808f011c27c82388ebb357c36341df8cee19d428a85110a6a077c1b640c5818a2c62390c6c502c10ca63ae851a818b19d433885150a0603142f084350a8e150c2a483cb12820ca445b83410e421eb43978b2b16662cb4419857b11750ca61948515064e0c8c107817f00e2007c0dc8009010d20ce1bf8b1e8fdb083c03947e7964e024455640c5818a151c59944539afa0dfc23f88850829011e02386750ce22132062c5491066145428183cb0fda031445b8453086a1b8c6b144539066114c28a850307961fb406288b70fce1b8c191831504ea011c5a58d7d06fe24be23f84148fcf19c44f6864f0fce2d2a45bc8cd075e29ea3f6c6750ce214542888af915fa1fb457a4885886a358a3f3c8b7068211fc49644538c1220cc28a85110a16140c22985490fcd0316191831501891f9e1e584a5110a10f43f3492d9aee0dfa3f3c5150a060f2c45b88cd09f20ebc53d8b4b041e193c3f348858a16140c30484a50a22114c4428af5075e22da495c20f0305248e288850308a9245e2cb8b268e2b1c7c3d58714922738dc19e490f9c6a0cc2419c1711282151c5998543106602c459588f98af62cb245fc64f016122e620c83328f1319d433885e30bc2097421a87888d471c1435146a18e9a1a8238dc74d0e360cd244ec4410681174658283531615011e33a86710ba2362402345d18b8a17444b547a589f21e92448c5ed0bad1e9633b87a51122149429089ac912319dc33a89f10a4626ba446c19102f11e6e3bf879a8f631dfc3d847258e4a1d542b5888c909b21344f6483d8cea20f23d2c6770cea1e92446c7250cea19cc45c860f113a14844c6488591f22bf241fc675110920f641e883f1122147c4464885910a22b645f851f1159243633b8673124a15444944905840a080c57548f995e610e457b48e78682233e6af86e6919b0edc1dc8b3491970e346c74043808607d2463c1650d8b146c70386c4918b20540234489891238ac56444898912121c56348c38cea19c40588a0f0a42230a45ec6770ce602c4504860f132d22ee33b8673016218344f948b99176148c4d8476191521c8a311c58f0c66146c3118dc50ec10f7633b867107b922de339867113d627b430689e691531e643bd48a78f561b140b046258b26193c31248979a961c5a449c54f0249221e70483348f5f122c1bf46258c4a35643d740a793a60ca4285831d014d221633b86751372281c29288bc907b19dc33a883c908f001405546e1862a0c8c1398b31102a011c3278b32887b1b8421e8b3e8dc31b84423484d92d2171c4f4443d966e10f4557484b9b32) (ReplayFast.packedGroup 6 0x1bb63618541169617b43768a95000e002c70846c3965e182418e83150a861b0c15e897e8d871b0c53d8543069219d433985b7081a182433889bf137a182c41e88cc94f71b0c1a485110a06115a4bfc6d90ce619c44bf49818ce619c44bd89bf0c1e26f24bfc9810c1a25fa425c51b0ece1ccc34086b48d8703146cc86c30b2620f458786750ce62b642db483d8a8206740fb83290a361d9c6b787330d021ad45a4883d0cee19cc2b48e1f070e105c19746b5833a07dc33b8673038207140e786d90d6a15a2361c0c50a8206740fb8b4b1622212c53d86c311aa36d2425c5411095366606285410b1e39145a58b111b3229ea722c6750ce217b432789c49c870c9c18a82149c8317b42e94e3f8a3636e419a8419164d38f64af8ae29c771ba419e4e37839e0582719c275030138be3278a689c5b05fc57e48918b1a2242715c20502ed384e2c88419081537a66b682749b6735a45b44d6b811a2a626b4c58d0b222db46b68b569ac708040bb419d833a1f9a5a9cd5b0e6207145a0c4f906fd25764ae81c2967307043d2c1cf0f491bbe33b86730a2a1444285839f1c221bbc2b44b359c421d3a589c0fd008201b256ec53516152b6620b88c59c120cca0cec8c503392a7e6b486ea918b1704191831504ea1704327818311891f9e29f8b32833b2cc40ce8d6d0fcd2a5e2b5893494f7146c39987670d0219dc339896d06fe0e1c36c8d630ad129e62ea8a738f361d8a493c91d16a6106c54e491d8832108c54b4905830619dc33a8327064606c46f483670a692336589864f16211bbe0b480050dde0dd245bcaa10c9e2a7a450cb5f0c9e2d723eece1302c11ea63af87650a5507ae06288cd0f5106ae6d9837a833b06742a081eb035504de1db81368f5324146d446cf8406080453941ab8cea19dc29b8535018a1454288836d035638420f5c1eb0cea19dc0ce8537030a14d41a685410a2a140c1e580c50ce624740d58d6b0f5222840bb88b70dae1b3c3d18a7915b236e46c988cd066622d429f87dd1252249c2d28b688f53067433b86750a6a1ea448e85150a0615041e58d6b03d603141938323063a0c545798a8b075e29cc10187dd0a7e2bfa48ec5150a220db23d4c1df033907ae33a8677033a14dc0c28535069a1454281854107960314193831d166a2c1c48c87a903d6247427c820314f635ac0388a3500ea006c52dc33d0d261c9a48ec31d018a15040ce8919064e1ea40f58b350a2a140c1e588b703be2bd245bc6750cee14dc193832302e236a40d78d6b116d1ea62a0819d12322b6c0628b070cea19dc29a85150a060f2c28886ad03aa1ea452e46ad8cee19c435649198cea19dc29b88f78a6a145428881ab06d920f60e781c087bb355c15783dc8f4b0e1c2b4475988fe0a9431743dd9ab607120cec5150a0615041e5851106d60f740ce85c9968a0d4c59a419d923a23dc1d7819d107a14fc5af419d8a2214541b585030a820f2c1ee80ab018a1e942e48759033a2b7247bc5110a2a0dac281854107960f740558b39123217241c783b711ee35ac53c491d8a2214541b585030a820f2c1ee891d0a7e296a56ec5110a2a0dac281854107960f742e8820312320d4c53f4a5b96820d4c5af491d8a2214541b585030a820f2c1ee85d1015619dc285883d12321f741db8a791ad60e7c092856b12392466288851506d6140c2a083cb16721e941ee85d101560314101875914f206760ce8918907b144428a836b0a0615041e583dd0ba202ac06283af06a61f74042883d0406067453f89199ad6384247ac7310c16355a46ac6110c2e009239fc73f066522d633a867311691ab647a86ad11a9245656e835315b123de531835314b523d627c86770ce223d42b688f6907b05fc3ac47a58f4a20f21eec6770ce20f7427c89150ad62462714c1d50e41389e5038176921f0d4c4874e259c6a0cf2487c90f0679386e56a8add15ae080441e4e0f800202aa703c4bd0955381611b85889c0721cc071883a9bf315ec2ad8df18ed2355a6f6c34d0a7108d6039806f046a021a4bcc1f712f137961d7837a9bc70bfc13a4de1827e08440394dcb8e660dea6e3c69b0e69370e5da8093179d368e710870895f3105c57c4da1886a365e20b84109b1b105c2074ac589461052530c38d1589297e5308a5f065536262f6852a847b08f42c44d7d8f361b526bcc35516e135de1ac85289ae3370c2464d63839e070a6b0c3b106f52e1e1aa8b869ab310e419f4d4f87d60d1a6a0c19f02fd335e1ac8238988b1cb46b78d649457076401e4a1594561cd23c3c787082110065758a15080225cc6198cd6986b1a043c14c33875e27da5aac4171ac925ce1c68972966f0bfc10c497583ae25d2582c2990c052c0e1bf8af988fe104a57bc42908250c3e0478c4484f719f4364427784f60c3c13b4aeb871a2b266ab851b0e6236e4562c37d156311fc5584abb886a0cfa558c413155f105c19a449986be0d8c24c84150826112c214851881071344041497393ee146c1d48db912e52a8e2518412885710ac2094791869a1e4254dc435082924be21a892e8933124424c8518950b09a43bd44018a360e346dc8d570e621002541cd570a361cc46dc840094fb02446194a7187d61622537c47308ad29b62bd8528948306840bf4a3d8d421baa4bacd5712ea0ca251cc09118a128de1a6832e942b)))) (q (q (q (ReplayFast.packedGroup 6 0x171605885c3033a19dc33a86730a2a142c2db839d10c22d9c2ce89dc891303e433a86731ada12242db8d48891335b4288850b157212222acc6750ce6292a244c5110a1635b4218414d833a2d8c3db814c81f3067407c8b47069a053428d873312d60dfa0a6c19d109503e628f814d0ec60ca439c876f0aae0e3428e834d0cee19cc50485c9065a27e41a48435081a03e45a1414d829a15540e5848906b20e5451a800114b912263b3851b0d021ccc5a081c0839702a40e5824b871a2d320e5c38d0a8e2c1a0a6cd8f033a1454285839d0a3e0d3428e86770cea19cc4eb87630e7217241a4843501f22d0c6b6840d0b6e1b0c5a540f98cea19cc2058e13082e072a054c6750ce61e9405887e7029a18343058633015203e46c781cb8b6e2d2207cc3291ade2aba054c7e7029a1e94058860f0c1219dc33a85550152267c480831d062a072c15e40a9829a1f9c2aa87a50162183430486770a16140c18e83150152037c25588bd11f6072c15f40a9829a1f9c31986750ce60e3405488af169102a63f3851d0f4a05342aa80b10152194443086330c1619d433985110a160e342e48b49118e35b456d85b7001610c2054c7e7029a092c244846907b618d4333874f0152373407c4489871a287a125c38d158d03e6304834d0f4a1f9c058814d0c1a18d431b80f90c66147433a8673071a17245a485b713460d2207cc67710820e5408a40a98fce053431a84690cce0f6c3ab85250aaa18cc3d280b10c1a18241a686770a22142c28180a901f2129443085c508ae27fa07cc14d0fce15543d280b10c1a19dc285824b01f223ec1b7841284971f9c0a687a50162183430786090cee22f443085c5132a268c196899281531e9c304819d0a16140c2e085f305220a2c054824b094902a633b8323063a20fc47d881112a602a470a414d8fce1e940588609069a19dc33a86730ce2199c2858503142211a439484a51412235436c84cf09120ca44d080df0ede155c2ac83db095a1cfc0a6884901ea220c34a85e0829b0534169803913551a5633385150a06052c17a870f0d2a04f402b83cf1a851cfe33b86730a0602c433a8a110a2221842e2845714011a1634284fa8e531e9428e834d0e521cfc33986770162067428a850b064e0c8c45a81b9001205a41d18e2f010e1fa245ac6730cee02c40ce85150a160c9c18e8001003e00140fa83a31c5e1fa63f48903006e27723f3c7a50c12067433b8673168e1f9c45a8a09090e2d4445f824b16c522d633986750cee1e943f38a11016218240ce88b516c617b42e28b611402268c2db48b58a16140c252819d1ada212e1a98b3a8fcf06745a387a50162212c58680c50c9e1f9a425c60b0c1a183c5a98d568f4b0d3428f87a5033a18242a547a58af603140ce8349086a1e943af86df0ba61f9e5b187b79ada37f22e9c64f0ba51e960ce85970b262d446b68b628e7f18240ce824b9ada03142a5419d8a822c7c2a1819c83d306340bb419d8a821cfc193832303d2384400081b91656067412583590a7e29120f4c7a510960ea439f8005126605a43f3819d03d22c2a0cec7a510960ea4125834d033a07dc3aa88a50f6e22ae1ac8a2c914b0d3433a86730e52148c28f88c89097092c1a683468f4b0c9c062873f04960c743d280ab000236da3d2c5410cee19cc28a850b0ad20e7c39f8e0f04951cfe125834d0cee19d429a472185a20852377c24902c51ad60ea8df48497150c35a872104960ea4377834684971cfc2a0824b0d6a2d142a18b0b0e422d6c42588c08e7f150412586b5168a150c58587a50e3219d4339873e8f4b06740fb86770ce6356c39881c10f4a0dea425c58d0b222d746b68b4e8e43092c35a87210a8225ba390c5110a2a1ad41b5824b0a862c2c2a08b45033a07dc33986710a0614fc1e58b5f13661edc4d841e98a822d140ce81f7039e07a40e08a630dd60e3c6e546b58a86067419383150d6a077c10a46b58e420e1c2a186750cee14dc0ce88a502fa0b440c285410ce214fc2f1884b06621c6438e8db91ab61cc46d288b5115626d435a8b0f136f163c28d49b596962d242c6851a91572da46b4851a909715041938323063a0c5456b8adb15ca2b8c2c9884a8e4319d433b8537033a150c452817d05a2061433986710ad2073c29f85e311561c944da8b110e422b5a4dac541136a2d2c56d87218b1a1c824dac19d03ee0c9c191831d062a07043728d9302c22b94571858d109522ae2a186730cea229416888df0b6e02e42dd4725961e25a4570424b8a86092a31fc6770cea26dc45585211369092e125851d0a82067433a86710a2a142c2818327063a0c5429f85e3042a05f415e8b330c7e12946b683cb0dee1c924d1c50b0a061034252497f9c120cba461cdbd02ed23060ce81f70cee19cc3b3896d0d022ce2125c24b0fcd1bb650a837a8d8717b45a4424b84962304361463f8dda18fa460c1bb0a3a1bba452ce4303391bbe2a08dfb0ddd092e2a1824a907b0e3c1be463f8c7e1b6446146ed8cee19d433986ed0db218344d089a30a422292376c673117a1bb429088c10c1e227a376c6750ce62834307899884971b0c304851d16221bb458788cd0dee37ec12546ed8b26193c2f6819d0ec61d7c3cd87650baa14ac12e8185064e0c540c082148d87182433a86710d86163c2a186ed10962c4446685ed1389) (ReplayFast.packedGroup 6 0x2d645858327062a29fc10c82030fc517960ce809716b203145858b1f0cee1454285839d071a04942f286ec8fcf025c4b74373833a025c5ac80c5161617240ec800914c505a628a851106e6067404b8b59163e142c1ce80ab02d11f660ef8b1f0cea19dc29b831506460c7419380c5151623dc0ce8afb0cee19d429a834d0a6e06143958ad480971104134804a8e8b352c6cd46c18fb22c7c04b86c10cee19d433986710a2a140c1e587e3010a1d1429a834d04020cf43918d5b0e62070c1bf82a508fe1b643178afe8fc719dc33987d512511f6604b8b1f0cee19d44b78537030a0ebc57987451c4d1b060ce8b5916761b040ce8afb037637fc6d447d58dda153c49245c7833a171a3e2c19d16c6076453447b78b26146a3dac6770ce602c449a860d1261013e0ce85150a16013c1d147a79336038c4224755864e0c8c0008dfb03721d523d2c48b055e36d2125c19d04962d923cec6c313b51d66191831d064e0c54544819d161a19dc33985110a162c24218841b11d21d3e4e8855113991ace339812513b2183c35944f78cee19cc27b473f871a06741c78a648e57075c1c6895e86b714542818327062a0f3c1ad47298e661b2a2cec59d0b4e1c5636281628e27049433b86750ce623c447788ed0b3a15ac4b646c38cea19cc4f0855111dd1aa61c7896c8d4b19dc33a867313ba276c2d389488d2b0e345a246518ad6224a31bc79f0b2608722f9c59314e6174a2e8c6770cea19cc4ee88b30a4227822e6c0a911c9148e29181608b9306743528b588b8f2d8c0eb8ae28ab3009433b8673152e24a229ec7690ab5147e058854f0049133e6ce8d9a895f1c541a044698316012a210c1d712bd0f6e306886686b7086435642f18aa615444c342798eca29b20e5c19d0a2a142c193831d03e20e8c354890d0842080c52941b1876206aa0b9c1ed001207c204bc09701f105a61c680a98cee19cc4d385511351025e28e85150a220dac0298b1f0af6067433b85150a160e741c689a680a7014c01185150a060f2c28e85c90f6a067433b867511f227c2029c0a916660d3407c8053163e025c33a86731a9216dc2ac8a9301122ab204bc96b13ed014e07c8023069a014c04b857b12d6355c3af88a90eca1b7c1a48deb0a4e10d40fb81850bae05fc0b989f715e9025e07c857b01f2151c6b68b1100a61d7c3b28d571152008c1a68527030a25ac6f581f7040238b2029c547064e0c8c18e831515d235b4598858d01f20d340b481b1069a03e40b4851d012e014c0c141b19ada0c8c18a87550b9a204c0bf827882d319d4339867103ee0d241a383a9029a07140e082a503b2075c317840d0b6e2b840048a66829b1b9c3bc8dea81f3067459640c38ce619c43b3851b0d021ccc0e2875906fd014e19183151bd1008e06180230a3e149433a867106460c5449f851d0cee0c9c191831504e620540298894818702a406180f9033a151c5b240f9818606ec011851d064e0c8c0d885250a3e067433b85150a160e740e588b08187147c011851d064e0c8c0d885250cee0c740ce81ed1116229416a80b1069a14542858315042a223c70d8dff05e6087c0eb872b1162053450e80c3114a12bc28f80b1099e149423486770cce28b41ad87111c620a443fc402381f2147c05880c3099e11a4292834d0a3a067433b86670a2a140c1938323063a0d1c011816905e206e40f688a502fe222c2578a810c6a1f54018815107c6089c27d81c900f2015c1e742f181522ccc33980c308fe19c431782a505e203e41a68347004607dc0b483a90a3e22ac0e286e70ef215d2178c169004603e41a683470752067428a8503064e0c540bf83cf05e205ac004808711be01b46ca81431546352458f835912da28ec1c98a2485e306742a54169804603e41a683470a3e14740548327064617cc0bf81b9033a19dc28a850b064e0c74004816900160e8c04380db0a8e2d3429e8a6b107223b401987e2804703e41a68347015206741918315000a008c2f981830002000c2a382750b762d3429e8d6d16d236cc71f40238046147c00280c305e205fc18e8327033a07b405884cf08d219dc33986670a160004001801f01b618d43ec890311a21ff4412815107c6088c25782f305220b5c38842f18a3e1494002831d064e06740f680230162030c2678469015219dc33986670a2a142c00083a30c6a240c44587fd11da12bc0be814f07b61d5c46e87c505e2171c32d40238ba2008c0c0463595be18d456b81d9149d18d60eb81db14a517ce28a8503041e0f3a2e8c34d01f20d24001802887a30f4424445c58b86100226cc515033a142c1ce414d80020e8a07cc3531631030e28f80b101f2170c061814d06a62cfa0a6c6710cea17842f1832706460c7418a814d167a00a20a6c5150186140c28e851f0a4a03e42e283cb0ce219d42f085e30162170c0a6846901520d3433b8673062a174441f8a09102227bc389859d0522136449885f305e61e743e0865a8ba303140ce86770cea19cc193831d081a16dc2e880ab000a07b448a81d71206167459745c58ce219d42f0892301872c7c05480c316660c9c191831d062a151c574448996da151c58840c381f2147c05885c3029a02a41a6848916da17141a383a906fe1cd434086730ce20c8c18a86350c5e0a940e281f70402030c57e46358a22140c1a4840d08ad)) (q (ReplayFast.packedGroup 6 0x90c04f88df153a10cc2d489d08427084c549421b86460c7412a42138ce60c8c18e809f04aa252a029c0f9071a2c7a028c04d01f22c7c0ce86730a2a142c1ce838d1075013602882d505ae014c02684d9163e19d43398323063a16e42db80b904aa002435b873f1045014618a802b163e19d433985110a160c8c18e805109b2014c02685b90b6e02e42188d6d04ea0954004816b0e7e060440a882a81670674193831d000e3802026c503062a050c26c80f900d619dc33986710a160c7405380b301ea03dc06d862f00020134550824b148a033c40585510ff5014e2818315028619cc3388053042603d407b862e8427136410985a50436022454e421b81f22c7c0ce8327063a001c005873f03ea299c57081db1045084e07c8b1f033a19dc193831d0426086c003873f03ea20e42a888228437382c07c8b1f0cee0c8c18e821304b620a42a78826842700246ca873f1069014e035802b0cee19d45b48db30b4a014c6b68b6d0bda2d7c29a8067869a2312029c06b01222d5a028c3150a220c9c191831d00a2375c00180d880a312ec28183150286037c07c806b163e067433b85150a160c9c18e80510746014c2d2863b0f7a1af40898115014202941c9880b100215443fd816d03e9014e28183150286051c02b805100ce067428a850b07462c7c288805311be1cfc21989470cfe20220f5c5a7128d014e0f58503062a050c0a3805700a2019c0ce85150a160e8c029816d0425014e25d80df00d619dc33a85150a22142c08a86bd0f7a05ac002863b0a6e166c1ba8a630866014c31f421381f22c7c33b86750a2a14441c9816b000a022429b8a9906ea014c2e641eb8a060c540a1814700ae0144033819d0a2a142c1d184bb01be03e40358327063a07d40f5863b0f7a1af4044811283d719dc191831d0b36169c12d81eb11b215544a441eb8a9e154446b4067833a145428583a30976037c0358b1f064e0c7404a800b022607d435d86bd0d0e1ef431d859b0b4e019c00180870e7e1f6c35288d70066057a033c323063a095a028c4bb020e140c18a814301be052c0358031022a1af43de863b0b3616942d380070a060c540a3819d0a2a142c028839d0cee14442858323063a015400480670866096c4a7856b12a1014607c86770a22142c191831d00a20024219825b128e153c4a8414b8a2a142c0ce80f9073a049209ec6870d7502ae3b286df0a56271c2eb4085890e363a035c19d165a00ac04286770cea14d41b38327064614dc58f80ab035e01ac004873e80d702ac28a850b033a00ac042839d024a193c33b86750a6a0d3429b8185163e1824281806b03d612946b68afd06621c5c38c8d4b0e6205dc27c837880d702ac28a850b033a00ac042839d024a195432986770cea14d458f86730cce0c9c18a8483091618344ee89e10ada15f42b589211396086c035834300ae21cc4ea814b027a118434241eb824a19dc193831513ae0cbc2b68215123502ae28a850b033a00ac042839d024a193c33b86750a6a0d3458f82d101562b8c6b68239122e3822092c51f024902ae04282d10a2a142c0ce802b073a19dc33a8535069a14dc0c286090a060c9c18e821303d607b405584a51ada21842108b10815719dc33980ab11d623f42a788fa83d7084c04282d10a2a142c0ce839d163e07ac1c6832f8cee049427b86b313ae071c2b6891a83d70cbc33b8675010a14d41a68537030a00ac3048b1f0a16140c25281eb1ada0e4c71e432f84261454285819d073a076c0f580aa8427021433b86750a6a0d3458f88d513e907ae28a850b033a00ac042839d0cee19d429a834d0a6e06143048503094a35b44308a69000e049419888b70e3a36940b186ef0486237c5b340ab839e19dc3398d5509ed025e39f896312ca154446d4085805602146b6819d01562d8c04b8b1f0a2a142c32781eb07461cfc09241eb80121d52055c02b010a35b404b819d00a62c7c33b86750ce6145428580ab03d62d9c1c685b7073a049420b832f1b7215ec4ee860b0a3507ae04b81698af622fa09bc19102ed02ae31980250b1e00ac0428d6d012e014c58f86770ce615ec4e08d570ed2155c1c98dfb1c5d025e01580851ada2d740ce8b59163e1454285839d071a193c0924085810a2d3c04b80071ad5021602980970a16182428184a5163e067428a83270646000400480850eaa0e740dc84870c1a02ac2e840978a16182428184a5163e067428a83a3026e025c2cb8b1f0e7e363a04bc19d0ce60c9c191831d062a2d4452f8393012d04de0ce85150a160e8c58f86770ce60c9c191831d062a121c5a78b5114be0e4c092860d0af62772055c19d071a2d4204bc37d024a23d44ec40858cee19d419383231bf6000400489bb137206e429088ac80570214055837302e2025c06285150a060c9c18a83cb042a01c40158b0b0b921b02015c6770cea0c9c19185370a6a00ac0d7408586e605c40628b1f0a2a140c1e68085026e05a43d181eb14e905a60628171064e0c54109819d0cee19cc3678da9124a24a459d85510fa904de09b8b1e810b03141b98171064e0c5410985150a060f3404b8b1f033a2c2c5ac896f010a24343f140ab9232025c2f280c5033a14542858327063a1bdc0048005074607c4055816911c90dce28a850307960dca2f2c19d0d2a2d621b9c7d906e61f9c2f247e3833a) (ReplayFast.packedGroup 6 0x9402386d90cee19cc18e831500d715b415e89a0809b22ec2ac4047864e0c8c18e831515d22ccc0238633004a193c18e8315057a19d433886230d122cc42f085e3086a01342bd856d0ad62cac33b86750a6a0d3429b818516660c7412e84350056067433983270ece146c6d886e902ea0ce45788b1905a205f41a181ed0d561ab2026cb330056008c45e84a10a362c9c39d8e12808f2ccc33a8671009a17840238b3080a70d3420b838712fd011e33886750bc2008c1938323062a05a432780b1004a04942a8805304e608541c0804680a7008c0ce8671064e0c741c188ff03da0b44595404d8cea19cc0268b2f0b6e105c599802b0cee19d428d8db9166205a43278b2b0a3e28dc29a404d965e19d433885e3062a0c8c13886750ce616dc2dc831d062a0af459985110a1601346b6809680a3354c0df404d8a2a144428184551b1610340ef836b108e2602015cb33033a19d43398671063a0c5446a858f0dc617845968917165e35b44a085b7018a077c20682bd165615ec45e4023809a01ac55e8b1f01f20e340118009000e16ec07c84d90056014c2a3831d064e0674011800903da05b46b68125009a2c7c02885c308022a92011c02b09b2014c2a38d6d01f2049458f819d0a060c9c18e831503e21cfc0b680b3004605ac46f8d9500a22a8c2e18143013d008e19385150166001404385110646002c06e80f909b2151c18e819d03e22c7c39f816d009a19dc33a853706ea02940548023156d02ce26c80530a8e067431a8d8b005613640298547064e0c740ce81f1163e1cfc33988f101f219dc476816d1ada049402886510b8625b2029c0530a22142c0038431001203e458f821b11be249c1c686750ce627444e78e0b128d014e0ce8327063a02cc0fa800b00a502ce09180f90166030c0ec8547029505b633b86750f39052e0ce863500161d62061c54701f219dc4768125009a2c7c0618aa48167048c07c8125163e19dc2a38a5301660c541938323063a297c0ce86770ce61444285863500162924218841b0e9d048e39f8b1e8167030c4764053809a2a1c0468ab4809b03e40ce86770cea19cc193831d009a02cc02981231422151c2a98173120d048e0298675009a19dc05980f90a9e151c193831d033a15540b9890081eb00240f640b989b60bd46f940b38a2a142c0ce839d01f2049458f804d0cee19d44ed867313c2154405980530a8e02e4061c56b0ada1bb205cc6770cea276c0928327062a15ec2b68b0b0e42247a059c5150a1606741ce804d01f201ac0ce86770cea19cc193831d13b62784361855103da151c57380b30a6e14d40c2834d12bd02ce035831d064e067407c804d0cee19d44ed86c303da151c2bd8b5e814b19dc3fd87d711da1b6c444409f80d62c7c28a8327062a00240028087013e01b403781f7042a0ea41688b2b01860f42028cb1f00d60674193831d09122d9c028800903e21f143894051963e0674193831d03da171c389404d809a014433a86730a22142c2db85b9012f02e4218405181f22c7c1c6804d165e142c288842f0a2a06741ce80510a8e19cc191831d012e096448e81eb13a1025e0ce867306460c7400580070166095c31a88f10b4e235a028c0f900d6067433b86730a2a14442858323063a2da45ab839d085e092c20c89d1139a169c2a8894711d202cc12c404d862a0c8c0158d6d04ea03e458f819d0cee19cc28a850b009a20540288d8b073a002435b809680a300ac6b6804d102a0c54191827501f22c7c0ce85150a160c74028825901ea00246ca83a301b61cfc4b0893d105616a40528a9c81eb00ac6b6804d102a0c541918275029601ac5998b1f01f200ac33b8675064e0c542a38215120a14dc07a8b0b0b8a2d7207ac6750cee14dc18e8327033a07b4409857b1bf618d446e4051862a0c8c13a8b1f033a14542858327063a002c003839d03ea1cfc029816d11b5013618a8323005635b413a8b1f033a19cc28a850b064e0c740c0839d00a20134005800704ae07d439f80530a8e18d447888d70b4e1c92029c06b1665014633a86730b7205ac6c5404d80560c541918d6d04ea01ac33b86750a22142c18e825901ea10cc209847f039614d41688343166614442858433082614540ce839d009a052c07c8673064e0c742a38aa30c5a07b4091805307c201443528aca839700ac0c0818303ee2c7c07c8e0d068e0ea41bf872f0ef237ac59540f58a22142c219841081d709e43af40d9906e21bc0718982814f128c07f409f864e0c740ce81f101f214542818315079e086404f8a4706b6076453a409f81f22c7c1db81ca80a319dc3398051013e0bc44c2409f8cee19cc701855110e2038c41c405191c2208c0718852809f205c42a80eb10a1013633986710a060c540a1804d00a203d407b862f00d619cc285831d009e029c1258213101a036c55080cf00022912028c0510a2a142c0ce839d009a03e403586730a220c8c04f824b04260364550880d0142033c19a8a450e320004002876914d62b9c0ed855c842703e40358673000e002c0598a6b15ce076c478409f8a2a142c0ce839d009a2c7c339809f000e002c059873f11e205b62a38634813f144419180d90a2a142c0ce839d009a19dc33a8673064e014c40682130012001404387e5013e252c0b6816b11e214dc2e8803314c5027e33985110a16))) (q (q (ReplayFast.packedGroup 6 0x14bc296802f026604c400880170fc104ce0a981551042038c42741319486193c51f412f820204bc4cc40518202054c0aa8050825f054c0aa858a815717b4055412d889e1052095cc350aed043e2368a288217193c2ec410182a605540808ac0805b054c0aa8101005a2b02072c5f90a6902e62fc853681430edc10186ec809b198c02686150c1e2202026c3db10c500b602680f300590136016815302aa01340748818809b03bc016c5c30a2e0c940cb81570b86201c026899908da0a440fa8155105e05643ef815310c6052418d850d064a08bc1f2802d0f4e192405c80a1059e0b4c085810f128a238c4f18011113e059c2a381ec8173054c431815505ea189c07840a181420f9411787110616043408886b91312057c09580d0814308bc050402d845e11b414882d7005a028609a8133025e0c2c35c89890b4900b616b84bb07ca08bc23682910e2213ec098812d0392057c084802c809b07d42e18157100e055441781590fbe054c431804d0a260c840a4831b0a1a1724050828d05060a2444f8959128a15ac2e3899701e20f9426d822b0c96180c07287a70b8225ec25d846b017108ae0ab880702aa20bc0a988630292166c2da85b313221e9c25b8467054107d62e18517064a19bc0cbc589132d02862e185e50b9208ac0ab880702aa20bc0ac87df02a6218c02685130642052418d850d064a0c2c3848a190d7226240098e210dba25ec050889f00220dc44c885dd0c96181c3d3851d0a5a12ec0578197132e056c1f2855100fa238c01881f48143170c2f285c9045605643ef804d0ad602841f289968bcb054c431815505ea0bbc07885c712b117260aa85c3105e054c431831b0a1a0b3c16b89450b921e9a050c157100e055441781590fbe054c431851302920c2c38489891c42004c4bd80e50bba264425b846701421c4409780d08027262435c846b002517762cd85b10f4e12ec31d422b82b21f7c115822f113e15ac4cb45d78a26054c1468289109e216c2da80e48b8b144c19081530f8e1efc32d85c10c06166c2d885c48ba3141418985db0cc917360a9815505ce0bac42f85c701e117262d9864a8273054c0aa80e30b8e03c40ac87d307ca0b24289814902722c142be887f0c5e166c5b5863b0f7a195c3ab45c78a0a0c4c2ee86648b8b18ec43f401380260f8c06a810900f9170e073815302aa16ee076881c809b141418986090cc601322d2c15f021203422c5c84301c621f22bec0e3097621fa2b6c15302aa055c3fa80e30fe115ae28b83250a5e162a026c15302aa03c4286831b0c1219242ac804d02a6218c0aa80e1105d15660a981550c36183c028404d82a60554306804d10c9153e0ea81608a672c840488aa68a3f0d4c4fd4519841e05fa28ac2030ae91446274814282eb0edc10281748a170d241f4834a8a070d640c9898b0a5213fe3b286c689f3355c4548dea89ef067c29c40f582b2055418d85170a1a0c941ce80f500a913660ed816089330f1403744898316230c511445d9b7a058222cc3550316257a21ec5f90b7110be319858f084337c42ae43e79afe0df21f0ca57000e2a3a1e8c2d70c750e962fc853a874735bc6c983330146058a1d0c29703010dce14d829303010dae1ac85ed06660c8c295435b86aa012a0f9c367068d07be0f7831903e50ce622e84ff08b10cbe1c4838b0ea106de14a823302fa06da195c47708de0d22193c21100da0c040c143239b721db218ec347069611c41ba431587e23812168c2d105f70edc1dc8d0885e31304324416b82d605fa16ac3ef1bb20e9a168cbef075e2fc2161c19f05320602160c57b0ab50ae61c7833085432cd431d4279871e09ce4f5833481b7131c06d425b86b20cc212bc07700350956109801a8497067c0c0423b87ce0f3a10ec3a50a120e8210dc4eb0cc5084e349871c83d70d5419841df819e00720e5c1a502fd06761db837e82eb0dfc34e8062828f0bec0a3417388460cca0b6c19f0a7505a60ac81530297083c0364125857a03f2091c38d06f5010e11d8042822b177c58240f988e61812072c2a10a65037625d8e211b9a377c31e8115055e0772062c55f0b11030e001800101b502ce25f84c3082502c60d1826d0301008e01184988153008c15c40a5804637ba04fc0230a31025e011832a80d70abc603402585820c341614023804615140124053919e0cf2028c7a710fd01360728830804b008c2a4819d004a2cb2023c21d0aed00ae13d8164804b2ccc02386d90056008c18e8315004a183405881250aa20e043f582bd103e0142012cb33008e1b6433b8673063a0c54012806b004a014c46686770cea19cc1938315013e08540268935075215ec04b8adc813f009402980a91199025e33886750bc20c9c191831d062a0854545804d0f120d0c3d140539666011c36c802b00460c9c18a809700a6085402683811146073c0284053812e2ccc02386d908fe00ac01186770ce614442818327062a027c05480a50f6a280410c845b08ae0f141a3841300a60e12054cb33008e1b6433b86750ce619c418e83150bc60af448889a102fa15ec29b8b2a813f025c59980470db211fc33a8671086a17840528435082a19c433a85e1013e0d2c21e40a596660094327802b0af6228416885c700a1027e3388675086a17845998023064e0c543da8219078a105421e40979666) (ReplayFast.packedGroup 6 0x192e2fc80e50a76090453846478ebe352c31fc201141d18f63b1879b009d12a6284850107de12a41c246358bf216f2316cbe3194609a46cd462786b2064403e821303bd188e38286fa8c2b17e42f0460f86be1622306c10f013e12541c246078566079c0e6460599f6164c67e429d97fa163c5fc40f98b7e16dc14e80f88bcb090c2df45dd995e164c65845d799a2164c66945d38b26317a2e8cbfb0b262ff22e6cced0b2633aa2e4cca30b8f164c65245c5864629b21efc39503b60f7a2e1c269183d156e6e0855a8b7716b427945b583ae07022d9cc45024516c65e7851f83aa0e3c2be86cb0dd6147a2d7c35903bd13fe27f8a6c8b5b0e342be43c98d7e1d0a1e0c3c90782027a2d2c45107920d2a2c5c6cb0afb36e43998791066115b61db8d868ad7075c49d44cb8646132a2b3c5971a29159623583348ac70edc1ae445d831a080422e436588920d941a4421b8bce0c0c10d436386c611241a44561876224b43b9402d8af600b22afc66f0cda149a2acc47f081d15560488c668aa71cd46f245518d321b2a29ec1d9038506d621181b48a63076c70b44ed89da050a296c39503b600fa292c18d0a9d148e0c6845d88ba07a2290c1db1be9147e44d854e8a27065444c878e8a230e542f844fb882e10ea098c423049204c227ac4230492163c09844bf86aa12fa1b8c63106e113ce0eb895a89e317ac29544db83060a540bf44d584da060a265c18d14d912fe71281ea837305fc0c18295037104d60c9813489730d5419e446d86b2064c4af43df8a36355c1948db90ed2364c1ef833086df0dbc2ad417386aa05ca1edc35714b60f6a1e5c4fd0a120f2a235c53d0e3110ee1aa8912805b15d401681e88867064c067835900fa084c00e43df8a46156a1edc3570326077a1e8c43b06810c161828142879f0d4c6c98d6f0ea605842f885530a510eee2378430876b137c703439d869a10d41a4439b831a062c5b9439988ea37421cbce0900f90de623784328343068404b437182ca15741b7c7690d910c2e188831f034238ca184c50f08b5043e1cc810e85eb0f0c225834a85a70d5419f42ad830626b40bf429185ee0a42150c30d06320c5c13a81b903010a4617c8182851b064c1b542318916363a115c5090a1e10ca113c50b073a130c25f840e842b104420a84bd086507d62228363069107b638e833483932f7c0478be2836f0d341a441b59b2635bc3ad8163066614942d641b3811a2f720cbc20103d105f61578d4682cf0d54199415f871a0de20a7c18d04d205e46be889082930d4c19f413b86aa38e209cc367069104d60b185a90a5504ce20b8411086a147a098c7630ece221c3b58da50b5e15540b2412f871a221a08ac353118904460488bde821f0e6c04f410d8ed21c62055c58d0155042e0a7810e82030bdc13a40f18b26174a074c4bb07a1038e0da831f0365031611880c481bb07640e040d98602144206ac4730229034e263836e815f132c09d407d86b20cca028c311063e09c2027c59302150136220833e805b22a4369401389c2198a008c101002203cc008810101d2004a00bc73d0d5d004e080801102a60554077881880230554008882f0202054c2dd4011820200b42a68153026a15b4071804d01aa005c18482ad0b9a04bc236804f00a215f405787b90d62004404780d28023040409a80e302a605643e9856d009a035400b8309005a1534156804f0afa014405787bd002621a43dd882d05d22164173885f001e004442781b70a3a14c449c8130809f040409a856d01c6013406a80170b9a04bc236815302aa0bac07882e910b20b9c42f82a902b21f4c164802d0a9a14140a4851701b204c41f2807d009e159c4378035097203743c686b90e6e1d5c03c8397076a015c1bb83cf10e903760ac81530fa60f9428283250626160c290884f0cc605f42a3821480fb0f9401981dd0de6377c35c878500fa160c00780110a3a06dc42740d982a605643e9850502aa0c4c2b0856310de015433180350a8e294206ac15902a6040409a80e30fa600b40aa866f0cd604c443f85610ac621bc02a8035143501360ac8153020204d407187d3005a0554113822f009e157c098401782a6040409a80e3059215b40a481550636143400b84f309ea118c233846d08d621e443b812f10d217442eb80f11066171430485590b62191a00bc153020204d4071856d005a15340aa804d05060a44144885f025e216c2e380f101aa01442be862f0ab202bc3de87b30f82036426a88790bbe005c09c813081b305640a98101026a038c3e981490eae0f9432d81310b82005a06ac02d063614342d9853f0c8d01360ac8153020204d407187d3059215b4016854d0a2605240aa85170e120c2c4c4801310d2037402681110e2215f425c810d01b203542b0800f02620dd428e81328223015c0a98101026a038c01685050a2e0eec43a8541079d01360a4813505921c2406e88330f7e1c34343815902a6040407187d3005a153428281550626044403c84f1006600d402780d90ace014431e8609009903760ac8153020204d407187d3059200b42a6815507be0f9406c81310ac21594028804f00660372088c70d0e221a1c0888078826b04040a980e110c504ce11783e50d0504c60a981551082038c43d401782a605540808505062619840788513064218142b6815902ae)) (q (ReplayFast.packedGroup 6 0x25a3ddc38d0141096613a830d04b11ee60478c4e8f6b02440468bfe8f5f024c045808f18091e5e3cb819c8a17113c195c41508220d2c28584df097a0cac04f47a988f6180a307c53b0c1e14da3d3c58d08011e8e1ca81d90ab91e761d8833c8f23104c208848f088e027a093c4e9024d014e35383b900a51e361ca81ea8f1316342f687a88f0f07540e04177876e0e3c1bd405d80ba05da253c357094d1e161c7876b875e243a3a6c67b1b7d1d0e1aa8b888e7f1cfc1a98b868e7f270c654473b872a221a382c415082211fc20b8d748cb70e3432d470181fe051c08146f9871e2b22361c6c30a351bce1d884528d871ba46dc833f0d7b10d46cb83328637104423f831a83630e340d84663875e0e3448744a7875e129a32ac493085518466af8a168c1b00045ba460b800e2eb22d4c3530b5217c22eec42d154514461a985110b5338d419f405d80ba006a1c9c393085d144e28989388b4f11c404f45518b2e329223ec42d08210b6e16d8bb118d6076463a42a3854611f46e8451789860fbc04f42f9889a105216cc2d905f2025a042c597010914362cb84871b0d14160ed839306df15ec1b744ff832613fc4c644c5875e08046da449b8b2a094c6ac417b940e05ea218c3ed0db90f861018d5c87a311441a543cd96ee02345cb43c186a62e4a1dac18d17310e7e0eb86ec864b1be4089428b85161d342d385a88643282c6714313871e346a183cbd9055e2ed216dc2db03b6075464742db977a075c5d942bf86320c7c12c42bd81fe0b6c15e420989de0c1c2a3866283c3078410481cc857710441da841484f719542cb85dc846b36bc0bb41c783220daa008c0110989056600886c282af0044306415580220f02087c011021d008e008802281530044054409f8022027a04bc011012d054e20b87868297050411a40fd802212f4218844f0a161af41a540bd8936105202cc551131d00e62278ac4806f094c1e84035875e1eba019c7331bc90046008860b0e7e0afa008c011064a2aa2008c50d0a2e0044003839e802301642a287050066004407e8a4c802300cc02c815902aa00d4008805514ad00d60a98155006900ce02c815302aa00cc3058035814e0aea019caa9002200d401b80bd006500de1c78b1a806b00dc01a403382aa055c3f7815902ae1fec01987c8806f05640a98155006e206c01987d0806f05640a98155007200dc3e640fd800e1bca01ac15902a605544298817006a1f3a05fc1d504f6153a02cc60b00b20afc39f8b1a80b30164554808907c1016630580fd0e760c840ac815302aa0c4c0ab838f0c2202fc13a814b0fde1fcc3e480330ff6071c38080590ffd052e55480bd02b2054c1c7861102960ddc39d8aa90a0a055428b87d1103600cc42981c710ae1c043a183cd01820aec227886c8e0305640a9814b14ed02fe1c780be8c230c841898271017f2aa40a98157017e217405e8802817f2aa40a98157019202fc3f9431b882e35ca07ec31b06260af40a9815501fa182e3808aa88707184430588ff070623ca3b0c6eb0eea070c2ae86130a351d6e39a837a8e7f128439f4759894203fa3aac6cb14451d4610286368e9f062c0b1474380b20174435473f82a6055407f473d831605da07ac58d1aad004607a801083e3080c31b4125876e080c3cf401183e20494008473b82a6055407e41f18a0a0c6c286831303e10c960448a8e857f2c8c0488aa88023141418d850d06260af42528010824b054c0aa831b0626029c09241f1857e12ac00840f586360c9429f80f503e11cde2c68a268e4b2a7c0e0472183fe148a15dc50502a6055428680ff01fa0aec25246cd9bea108c366471387720d02382c08f15511c060478ac08def07fc0bb46f3951e022c56046e384020ebc376464586a638e223cc38f1ae508ce0c0823303050bc632282f115ee192223ac47508f2104236ec23f010d131623784c5013d17de29f8a708b53388c2fb439982fe09c2171c2e30399078e0f181cc852f0a5c1cc4285831a0d4c487833d12261c7c3938d5f0966364c3a98db102c614ac0bc82cd050a11942d4809d049a1bec3a0842508061d7a36dc2290de208040ee455b8ab6070236cc88d032236b42d746cf87d63812364c82d0e010ce619c845708e20d1a276c06d09da01c21d1c68d03160e8c00e40c5833e05bc0628d408d8712f423784dd013d1b06243861e8d7f0a4c14c85b88d7b137c04f46bb86be353c29a446986aa11a2254c3e909510a6e2c68e40835f090414d81ae8d6f018c23f82a502520412359c89700f91ac61ac819304ad1abe0c687dc8d5b0d9c29d41a187ea08f20b4c51902d219fc0d181a08d570fd4238836c8d4b07cc09c8367034a1394537853a8d3b06940c0469583e60d9c3254661878a0d2a2bac5750cc11a266f58761067919866af8d4b067a19840bb4685834a14ea341c5490a8233da33fc26f0422060a33bc5f9070a039429d867387e219ca33ac53b0ce709042c446718bf216da333c64f0c3d1996332853f0a823482332cd390a8a346a273c4e70cb905f60be8ba086eb0fdc1ba4661830a37b22f2c3070cc916f620b85e48aeb15e42ba43e7871e07541f344f1848613c42de465b871e2eba32accbb0b2a17721b7c36f02c1194e27386628ca338dc0e645e18e3a1cd44e443438c9617e41a1821b843617821b8c24306e1) (ReplayFast.packedGroup 6 0x218c1a447b590da283a10bc2170f6a31f2439c419025d21be2a38c868f6b326463683ff8a7e0ffa22aca61193d0ffe2a38c87192e1ed464f421790a2328c10b853f18da31f464c8c9d1936327c61c826910da1dea16dcb8100022ed210bcca3042e326429f8c9f12e609be2c68ca0842f182464c859b0a7e151c10b826f159a2b3c63b8c93190632d40eb8455071a289c6cf83ff126d09be2ca8547190e100464f42178a8e14fc64c886f03e604e464c821703e60ea464f81230e6a1a0463e8d9f00020b6a10bc4e51932322c6478c9318f609bc222838d10be055410b8be10476081448548718316203a437c5470a7e327c63e8c6d1936321c5c0818b1ac621b66d884c284df31ec1348c36834f067c12580b110da09bc0d3486d82fe02e42fc82370c1d13c63b38329118a36943a9841709e2058a435c767118a369420b886982c6090c31a46c582fe06040fb825d0c6e25dc240422d830a05fc0c081f704ba08b2315c3b9040a08d22c2c6c50fe1094645c83231b11069e12881a7012e161405c44e189c218ac70341739c1205ca433c8110c561852432c005033e1eb2355c19f0a6e1aac0b644c181f2104c29f84c08e2b06040c287148d6710a41b4809e8b3f11dc20841378d66223203ec07d112e04da295c59f0a55218e32e834689831304255486182fe381405c485f89222bda42ec3530361216e1db89f686370e3418d43bb881a0eea2d3c4dd0b4d21661d786a8857b0af408245c38b86300232ec44502a913ae275865c90af023c62548559946023c62e485383ae07545e9484f811e314a28bc517068d01ae157884f00d521460488c38909f0924650484b81163082424cca5108f023c62f479199ee34e41578c9e892f0d8404f44758f3e25dc02743f388ea035a1e3c791092e104a1dfc3bf078d0f0e25083c30709011669086331a35007e11f83f3008a007c043484599de325c1578d148fc31f845ed81d519b51f860ec8837178102ce3f0809f01660e121e1c3c50785210e14483f7068d1f9e02484c10b6d19ee0eb867a88a311443f34641813e10a432085b687930f2408944e389c63792261c73509850c6e227831b0259210628d83b91c7520fe0488c409077023c62a482f872a20ba41cc39508d520de0ed81d7179111ae2358330906b225c12d47e1892e1f82418c2690db120be6dd80dc905b0644294482b972e0c460488b7c861b311c17bc08f18f9093e17f82f706220c3412781cc905307546d28942904f061428c4825811e31a23c4c1d5071e208c3c347078f120e7438343718c6a0dc433848238dd61b9434c8db91b2600f4198801502c1057e1c68d8102bd20860c6880e86d7000c5d241358ea6364c1ac8193026a0daa40fc18d03fe1b4240ec2690901206e3ae89d281b7030400e40b7816e036a40ccbab011e2ed240bc58f065120566d8877a902735941c6894c9023004c20a480d886a1202405c3b911ce17d2404c3551171201e0fb87868b170e3c2c5854e89871c7453041458986051446948018b261d9a02cc39503b6016426c425786b2095a3ffc1d90ab51ff62f6858d14f11fee1d7889c868b0d341d48344878f0f1c04f47f9884e111c20747f58322358a27cc181030606140fb84f8874328f4030429f853e0e823f9c5910b2e34f227cc4f912e203aa3f2c18309b606e41888274829b075c0a646738a7619cc29a47e1891e027a2b1c38d1aca0cc420b834d0f29004e2fc86150bce0c0c00941a9840a158a0d3c2510352069c04b47df860e2f1a119c20b0fc208ca3d6c5f9017214ec1fa836c8f2f064c0b147078b1a1eb2360c59b0fc909561aa8254802f119c00b42598526096231ec3b70f2d0f061ac83c0829714040a5432585ae0c922f2c5970d81145e23b851689df13bc2f244818b2618f2170c5f90b6e0b8431a425184a2190c21e42478fbe1d9a110c1d70d961bac0b08165038607041438221048e0ba43834455871a075c6b98d6509021c6438e8d5b0ed236940e181c10aba05840b282e904420b2c31d82871b45056622a81588fe3076c51147ef811e31623f5c08f188d19d633a85348fd3023c5ef43f788e20fdc04f47e78892027a3f2c4230f91016e688805b19891f6e0458c1e8f6b075c1c686e28b0706342c147af8316160e0ea87da89771d740b0432581d212ec19243d987b2160a1f1c3e3011e1ed464d43e38f5e30e203cc3e300f11e56338879501c91f8e22783448a0f137422d850709551f86137826d012d199e2c986668fbf1a0435345c586b2171212ac25503d51f761a98a6c8cf707fc33d89de878712841c283c3077a104c20a870108de131c04f47db9ac635346cf447b88f60db23ecc6170aed1f5e30d85768fab2f3c3e9c09117551f465d287cf81162ed2182cba501122eaa144c06f060a01c20a6c203029a1a9a068c1db1339005e0518289084a005c06847cd8492316a334c47308b50bce33482f314310afe0b7800b057d1f2660b841918391156280850f08a91f1e31485b689c7184439744df89be138c03947c58b2e0ca2345c4970a0213f4345465386a6013217ec5e70bc60bf4329431f872a076c4a6833484830c7c4f689f3048214ea1f4c3e907ee01ba3d0c51b07721e823e0c3af1af51af635e81488f7f0d5419d837f086a11fc6c68332828f13a40a347bd94660cd2119c67f0466))))) (q (q (q (ReplayFast.packedGroup 6 0x32741a98133875e0f5a08ac133022906f60de806b08560c5c65085f9060610b4024847d0fce1134255442b99320fcc1d783290d521d7c28d8d6f05b6357c39987be837b01ac0de83f30a7e327464c8c9f071a243c1d78c9887e7142c64b41bd98da151c64c853f0c12327c64384cd15862afc0918ca080d7326c0358ca282ab1d9c340875f0ef2080c2fa856d076e1f5a035c155037a01ac1f98c990a0e105c21584610b2604bc08a8caa87e7055424681bd80d605541f985c70a361ba40de8c9c87e7150c64c83f302aa01ac63684830b8e1d7c3bc852f190d120e1958c990b8e156422584c1082e10a4462834d10c511866208cad08821912215cc3d195232cc2208e390b261cfc37c8001177505560aa8ca284f7064c365876d0a561e5a130c491085505562a3853f00d60fcc64c8c6d02aa327c1c68c9d1872325c22085a8837b325c3298c3880d732642fd806b037a32bc13d8890837b01ac2fd8c6d07e6328c0de8c990a8609842c98507082e118409786f9118a21fc3a144618b2604bc655426190ea32da0decc99037a329413088011b4a1a042b58c9e85173694340856a84c3164c64487b70ebe1ba43bc85b8837b32642b8854d04c2164c28e864f10021d7c3b18da50dbe1ec42ec81f7030605fc12e8185090217540b1816108c206f4312862109060a2a2ecc637075e325a130cc890f6e1ba413045b9875e1e7c25c81f703962dfa2b8ccad188211043fd8d5f0f8202243af847f18120124441406b993601ac6514569834a1ab2035c5fb00d6123664c85c70c22146a0aacc9f0b76321a035c54318da0fcc2fd8c9902aa01ac441851b0ece3694643857d07161d8c3d8875f0dbe3294650848d0c9e1b1421a85d5030a0d2c2ce8161075218840de86368ab301ac441851b0afa0e2c2b4848c80d7220c3b38da5190e20a412e8181030606140fb81631aba1f7c652800700d5123644184810ebe146c3b387ab19722b445698c950dbe1a042f785d90afa196432b83890eae1c3c3818749091a361c2b88d5d0382074c158415599320c2c2e3875f0ef2321c0aa852f994a04945f141558a3615f41c381f50a5e09742dc834b075205546c384290ab116e621a844b0f5617ac3204569886a0caa297c18103061c544b481a30422090c0e780970c8616e429785688c831aec32045fb8bf631b464c853f0a8e0fcc6438c9f192e18561c683af06f61ccc27946118b5a327a2fdcc6d07e614fc64c886f0b76327a2f3c25d0901138604f835f10c5114e1d7845287e7019c63e43d7867a244c39184170e622c0a191c57b193d0c6e3fc85fb0f8d0c0e6038221811230e2033c85100cd085e06783f30fed019e64d82211932019c10b8303193e142c18d828519390c6e654818d0af6141443d835919ae0c8c4164303993231d41c68c730a160f5a110cc9b00ce088410b8c990636138464b8c9f0606126e65083178b1e3292181c5f90936184421a86150026179c181840f04e210a418b86490d7d13864458c9e897736e4530431b8636327a15dc3550745019e2a18066850b063414240678442085c63680670576326427084bb083a325a25dc18d19120a161a983af067a0a1425d44e1996632340958ca88577142c64d4067842e08840338c99190e325c0958ca480cf019c64d844f025a1ce415d84110ee21f8c20b84e1069a0ccc2f4871704ba21da033c06719351dc664a858f1921019e22784110576105c03387e28e73113c009812c8aeb100c199422190a20882266c1d706e1117620c8591025d10761d78201050a148a1ffc1d708b90f5e3b58c6e84430ffc64d4123871a08846dc87331aca0cc4091837d083a107c1eb84cd1ae10ffe64c8c6d0aea0ffa30bc3af097d15d6285821686370c6c64c44c58a760fd42c4449b8e2e1dc42b14371871a0dc420b88131c3218c4121843c88ab10b402486290ce1102e3bc8574865b104c208828f88fe10d43e042618ff630da10bc2171945094624388ca842f0a3c3cc8217051e09441fd827b1932098464b87630e72121c21c849b08160cb40424261993232b41fd827b08722882128c455042e0a3c1fd827b1932098441f88011b6213141a689a5031a359c2788250898b185c1a3425184a230fa132c38f0af909861fd827b193220fc24387c51b2602344408265098a327c4398260898b232c5c4426587f609ec2a18881098909860c588710e9e288c368826104ca0b34126821f15862afc6ed44c5898a2e02440c1f30c2f0ea428644c583161b441008c8688ab29f4147c455194504ae10083af008e04ac30c861d0aee0a3c1bf412b875e080426281c50c2e04aa023c2011aba361c30d804688ab115463f8881042e2222445c3290a3635bc3998a61193122262a18c81190a222464c487590ea32b243fc0011779141e20985070821115610b845518da171c43f88211939115644082171932222c22a827b111e2246653875f1abe1fec61d488f987609a44388b8503e60ea400086a9177111562e38c990652146c6b787330a861152445cc71193231e42a18c751113164c57545f1871e17c2440c217110231f2441c58d0b2632e2440c87f0b8e1d7c6a58d45190d21fe1348c3890fb3694261487b970600045db48798b5a1b2a43bcd4b1a89085e13b82168b7b18c42de4875871a3794271872d086a35bc5aa841090c7) (q (ReplayFast.packedGroup 6 0x151c6258c5707fe222e29f8c5891132f2c0008b929107001c5d548818a8e312a43fcbd100022e6243dc24d15222a346ed460b812221ec43a82850c1515d638b85750ebd21ee0778c5690eb1514629460b8a8e0234305483f80022df2305c60b1802312c0778c51000e315c0c6858b17551e2e1c7878a905b001c40dc00316dd12462488b8e8ff7000c5c7460b81de1514601860b189a160c63247c98ff6307a371c3af08091b063e486c10836349a077c54701dd08d651c8d0a81df1514016881b01de2b14551841708de1b8c00185dd107e0984270843501be21d4416823507f618245188a2f173a048c29f8b9a90eb0fec3048cef1a222c5458b812310e714fc687483f84c2138421a883f1729138622584e0846b062c10083af04691b8e22e8545005a03bc40d883b0dc621cc56284351546105c43a813b10ef02245be487582762dda439c02d01de151441d887307f6037c304886b0a7e008c0448aab154e31640918c5a90e7304c01c853f0046307c60d87a718391b8e5628001048221bc43980890dc521ce1778ba490df304c435c08918a120fe09d8d08907702e4629482d82762e3a120c1f306ce090240dc7bf0fc6151440d882d172e33cc68b861183161842416cb970316345c6798d0b000e162c5e7481b902614fc048878b071a3162409c5450f8d1f8e00187be8faf192467947bf8ca2305c0448c54880b1d7c6c38d5f080a0d023c5ca83080610246b9477380022f3a390c001174912460008bc6828f1efc6318089185d03be2a380ef092215140358147011e215c39081328e4b0e3460d413382660d545be4721811e0004371c2ef17551ad65e686b51a3919163748db90f320b4a308c3af0c22358a320c1f71ab912462a2806b005a051c24880ef0a7e008c195844f011e316c62c86e318b9008e42f802310c503be07785450aa320ec03544918a8a1544035424190c6113c2488af7048227ca1cfcbcf04020e3c0ea86ec828f1514427806a81df1514049806a814f2e540008bcc810704642518ac5014e051c3c5402d805a020c2a38bec8107020c29f802d17ee0ffc5fa402d8a7e15140778547073e00b439085d510a6316400385b58112306a22ecc110112312a016c54719ee08141db802c873f346c2ea8cf081df020c29f854501de01ac68c839f1a462a8c22e85958a8e33d222ec4171a5a19146dc8d648803023460c439f81060e460488c5685d7314c0d9c0070173022460a40838a7e1f8c2a280ef00d602e419b82d10a8e020a0bdc1b317e5020e0418bed17ee08042ca40838a3a1824102840108ba0bac2ec81d7073e1b9c0bd87250722357c6d5877300c6033404142eb8c123494562843505d61dca22eccf719e62b1421a838d135d100622e8cf718660e3420384e28173151c29f87e301722fbc5f68bf704021f5c2da40b98fc614fc2a280ef00d6081405c84010c8200e4692881319e5190668782d119de16561c6839e8803081420085950c82204e2ec87d78b5a1baa3dac53900460d9c5cb46419a4a34dc62c86470112163460d85dd1a6916566798cf719f61ed462544019a1e33bc68987d718a102e620080b90af2117467b838d035102e605c845d9026176432086eb08121dc205cccf70172117467c40b999ee0edc07280b9069a06140af840910d510062ca84011a6e1eee0eb87ba88031004409c09118b1165667b8cfb0b2a216a088c11117e51fde046800318211f8e2a280ef00d61f7c2518ac5086a1f8c3f3c54719e11f8e5f8860903fe1f8c68487e71a3617643738d5f05f60d023f3cd0917e214742a682d105d60d023f1c53f025a346c6298d1f0faf1f5c50947df8a8a1b263e38d1685d71c8c34f8d5b11520ee42fa86a70a2a01842bb82eb03a624e436482b08faf35342ec47c78122314a3dfc08d18291e6621a8d9702cd1e5e1aa81328eaf36840a440ef81de1fa2308cda7097103be04787570a8a18440c58c53040a0edc71586d70d421ccc03180ef03391dc6399819c8e0b11fc0964365871a26bc21a870483db0e3c0f640fd825a113c1b280fd08211d5e001856c8e93063410286d08e871c8c6ad86a688031654200440b87720814205464583fe1b5c37586448e7f09746cd4715840a2792387c58d10b51b8e2c689728d9f1ac4109825a8d7f0e544af46ad811e310a32cc0070ca1195e0c285790171194e25f8b8e8ca302340488c008c930244625464583d216d469646438772239c6cf464183ae279a308c08f16f901760c584b906aa01722fdc093107517de20b84128bb307fc2da45d5831a19ea2e3c2010da116e61008d5c86df0e540ed836e8ae308044f2456d8116023c600456b83b60b022acc08f18c115460478c508a5f0ebc6c3452b871e221a265c3590996335a196c3af06590e8e1aa84b907461c7a147c049051e11f2177c38f03aa1b8a041c2ef01050cb613c8417065914360ea8a268a0f163437c43d786aa0f5a14ac551193501fe28c892b041e0a543f28275060201fc12743578d221ba41ab819301b6274a266c089180d130640d898a88e7116c23985b684df09bc6514241848217da255c735107912361058a40885706142154483890e15b2230c3b70a1910ae3128329054a364c32843f3834a072c1b381f30d9e14e218bc829100101ae428806b193506f62c786f280d701ac0de8c9907e6) (ReplayFast.packedGroup 6 0x2f92033c3eb00aa019c05ec26919a22fec38a8b9e80cf0fac02a83ed03ea01540b88377011e019c05e832b0d7610d42f587aa87db133c5fd4273876e1cd43c187d90339034e0c985ae80ab034c02a827304421824139822106ee14fc005862500d61784047869b1886000c1f6468990aa1634137866d811e316a312c7ef193d09ce139854708ba2a8c20b853f0c4a0c14004860b0b761382312c2790c2202241db8bde8c230edc5ee460b9816022462144e19836022462c41358a16141c09a851300120c12139caa3082e142c00385dd04e613842c68bfb02422f5a270cbf902422f52139c00712e6144c4554121871e0edc139405581a6015427081208c1315b46034601811e328a294c08f1949138628584e1001214a428384a7060a164c28945ff98b6022460e45298016138628585290a0e129c2c98135865213841c78305000204d42ff8089188614ac5be45ff98162ddc295c19306b213c209ac1350112310c0da8c5a826b302c5bb8135183914a62858529000e14ac2c98cd117f62f5c1c786cf00062e7a295c00717fa334c5ec838f0d9e000c5d04529800e142c294851317ad14a6003850b09c20ca46ab875f071e37145ec852917aa11f421680f9009218c423f86668a531b7c3a981b6824301540908c570112002c60c4513871e13861948d6f061b25b44b8833082ab060c0bf825d030a1c1a069c0d302aa33ac01c830c82ab034c13d8c47011e31f455185dd0106105c6748bc50b1a14aa069c50b17d633b42e6815501a511662be838f178908b637c8ba2836f03d445485ed0b26193c2f9822d086a06dc6c4441d9a72200469b43eb87d6163c2c68d3e87d734ec2c98d3c86af34e42c78d34810311fc3b84055810201521a2c7350e3a0dec1a28330810302040f2c00b04f50206285824b033e05fc17f830b04ea0a4c14c816f0c1e079410c40558a3a01541f5835718860d5c04085bb11010fb65ef8b7d1802034444143578102142c29f83f306ee0224047806b0a8e0d5c6688c0b197e1e9c2ee8cce86af151c2dd84c318222fb45c7869b010603445e340818a1614fc1f9841d18b20ddc044808f00d60fb41858b9b1836020c0408356883b14fc66643ed8a8e33da1f5c51d00aa14fc3f581238c120ddc1fd806b0a8e337465e827b15da339c57781230bba33a2128c59704a10eee00286aa845f08bc289410b8cda042a1bfc8670829069e0d38864849306ec3f0414587de05120dac24903690c6e304860485bf116430042a3884e0c6a110c08b0441024e0498850847712f41dd4159881a056205bc2df016d012e0ad804a841b07c41958125888a1382090c055024a34cc2858bf519ea34c42c9885b0a8634b208fc9790c6d0156092805501a6113c20a841108fe105c66e85431aea339a069cbeb19ba173442d854319cd01561bb805500d6215c3f485430a16211c0478c5d01a6316202ac1f50a1614a41958543086a112c1f981210d7617ac02a811f17d217cc5f3411f8a16334c6668cd101a7164c42d405580aa14a205ec121089602f202ac50b061607d41bb832b0a86112c1f9812106be1aec1a3845905460ea41f5823b07da17fc29c818501a611fc206837f0e5a364c0b181610486073c2df80af0176015400640d388260124380800d01a6047c04b8291041a0732090c41d013e0484006459981123042294cbed19fa0cac28583b70a52060c0fb863719f514a621a825d090233ea249c48b055e189220ec007013e124c20e44598c062c140d18180883b27a438041f189262bda092c12517ca310c669850b19a20edc101879f0f021df4350879b00c60324065804e824b142c0dd845903e2000420e8bd11a6234cc5fa81d5024a30d435341f183e214a42cc8bfd17460c5c5fd4599876e080c3c48bd90c6e2f5a294c0070a5107c65b88ba103e22e7a294c5290b2b2f7c0448bdc8a530edc10184a70c6e141e62e8089183d129e62f8089184111666758beb19da07c61db81f0883b0c2c34e8b3703950ffe414876686af06ec1bb821d03de2f4c6fb8bf684f7311c0448c0c824313f409084930e01085e1a98688840f10d423e414f80022de2077c0cf0031038e0448b76815b022460c404b815a141c0a7833707fe182c07785450c1205c42ca8459031a0d4c02586110002038c103841d042e1cac253835704f61b2c36b876d0b3205840f4852903a61b6a10bc007042e305220ec41d1729184620e8bcc88b321fc3088d18815b141c0a7859503aa1164292875d015911662ca81d5029e0ffc07785451a320e3c22c8b990112000c60c4595829e15142ca8547050a33c22cac0ef0b29141e30583ff01de2254691414f829e225c28383ff0a8a227c45188310e42001c4528b6f031a0d6439588ab8a7e2f4a452c8a307fe141c44b814f113e151441880030e4302240c6872116ee0d64395853f183520c60538bcd000e305428588311a3d228e44f83ff1796228600380891825227e0a785830a0d053e44d88970a0e0ffc2a28547011230443ab8ac50072177421a8cfb029e33e244dc54719dd225e28383ff0c1622562a38cf30b06224e5e78891800e022460b450787fe182c07785451a46343468c88911832001c5e8808f00d600e42ee8d310a0e34ba448c08907fd1d5e047806a815b06341a987570159223e0008b948d7b36e435e43ff81de))) (q (q (ReplayFast.packedGroup 6 0xd241a384350752047c24041c98002334c5ec8155871e20a4289834506460faa097c081009e0c5c0168cfd19ea33ec67886050ec6146c362875f0f361a446dc81850eca06dc67c81f10656218c146834d171e0cc42d7838f1822001c5e340eb841a00b2064c35909fd02ce146832a809f020403485c9009e15040358c990a2600245da404f80d202042e480b3194a328c64e8c9f0d8a1d8c27c81850f360974075839d009d02ce040802d03ea152c055c3c502aa0bd40594081810201a40e4854518a6312c62b8c391546105c445857b0b760e34621856500120322040c069039215140978081194634c4551841704de334429f8009001602aa137c5451a3e16ec29f8d3683931514016853f03ea0c2c0e482df00d507260fa853f081e00b2040c54504de2a8c20b80810a7e0024005829d015702e42da857b071a15940ec8304810314fc2a280811a3234b42dd8cca81032a8c20b85450102331c68d857b03ae15942818395014d02060168aa3082e2b142258445086a128c2a280810cba218c04f83f7051a0d341f48071066613bc0fb87170e321a3c0558d5b0ed207240e285dd054a18bc31884330af60e342ab4433999a306c0698b9a81032a8c251885f098e0724081858d054a0202191c1f1051909be2a2802d00d6326464e853f193e0c8c1c68009176a0764289846b04de0d3442f886285bf2b142518aa30046049416f84c7020602a40d1860e851b112c222802d092e218a097c54500d200b46788c8719f62a8c20b828d19ea14fc0118cf7007204ba146c28d06c332fc005845c851b2a8c20b8361007233e437c828d09210d865518417158a112c222802d0bba07c46088863013e10cc1b08b8e881f067c307802305bd01a6034840f011e312c6298c5d0926317a207c069011e215c2078c52899b20fc5d5440f8a7e31642dd8c43001615b2034c0df005a0f1433084450896210c28480b280ab0154663402f80d200ba1f0cd1b179a34641ef8cc68393333c68e85bb1a6900e62c68cf8805b00e4016840f17c500e63f4802d8072152401681c9081e30e20e4c3e10a1600b46258c5d0392317a016c02d081e113e04784cc881f0c5c01c43ed853e37421f0c545007100b6005802c87bb164c6904039805a00e41decc53001602e2102c08f193107a62c68d1c83930abc2c983e082ab0ef41af834681071ad460a40818c820552016c02d00722fc418b81c8805b020418b8081005a020c2858c5d1872164c2a482051895020e2a28c5e810300b401c8c52805b00b4040831703d1020601685450a16020c18b852901021802041c3170a8a142c17b83dd0376023c041800709990f760478549190d00b628580391a3e331c1ee8ce1005a020469043dd8072331c285808f00d60f741f681b300a90fb601c8cc70a16347c047806b07ba34842c983291b261b140c281610172001c5e681db0a86346a1eec039158a128c551844b0e0202d405c4381875218da18bc3c309420cac209844b0702145a102c20307b906a63d48536825b317418b8baa8107019c04785c907fe2ed2033c08f190d01565e68d211a3e0c5c678403980aa2f7c02a80390112002c5ee40618b26232c194848108fe35bc21a8b55081d015609680670a7e018403380550a0e34dc42a8083040a130c2a38bd70d02037467d406180ce01541f6844f07f631641db820509860e343518db112aa06a40308e2b0af215ec00a81850f6a315a227c06700aa023c044844f099e21b431644cf9546177420b86110b65113e31285dd18350fb61f68c5b0e1e31621f6c055040a283c139cd4b1b621d7c2c684c31a69019e033812d889e0154102812d08fe067431e872f0c9a352c39f85e880cf019c1f68054819307645d5406780aa019c096847f0191019e01c805500ce022410282731b36002c2e14273876e1b5c3698733115206742bb847f0092141c07ec64f094d019e02a83eb0d5500e602a806700962f9402a8067009603f4621837700721d5a07ec05500ce03f40258c4281fb015407e806683d3023c63640fd8096334429f8547197e33344368a12810309a42c984ce80cf01540338081089e11f439c81e917be2fd45ee844f082203f420b862716e107a6227847d053a182c227847d031a08140f486d11b6209cc25344bb8112302a14ec0ad18ad02060408bfb17fa2f9402a88011b622f7c2c98269090221c43bd843516e204e45fa408180ce01541f686ab076e08140408d3f04e61a8c6d885e0810308142c98a0f094e1b5c040804882eb164c62f8d3910da359a033c50b00ce01541f587671b6205d45fd8bf517ca2a145ef41758d56315c3a48c4280cf019c02a84bb089e150c09c817517ca2dc45f6829d0ae105d625d844f027201540ba8c4318be316c5be858f0e2905d6096847f00aa03260ce81750e5e03243a244bb80aa12ec1f580550d762fec5fe8be504d21204438843502722dc235dc0550d571d9c3518db1076e08142f0cd9b0192018a033c0670bc22f7c62f8c5b0b1e0edc3828d868bc3019c02a84bb97be0fb662f8c5d076e1d421cdcd330b1e34ba05eccf90b1e33f2033c50b07d60154033826912e634da033c0bd00ce01541f5839b0112000c605439b901e146c0c68733097634b205ec06707d607cc1d4800312da0e342da406787d6015403380bd101e1d9c6d88d9b0736) (ReplayFast.packedGroup 6 0x1fc4388593094d01fe1bb8b9b17420e3432780c0808f008c00080471886316462b84cb16f9011e0038269008e332c5c586d91815011e134804b008e164c69c8d3309962e82023c80f10e20ed2011c02d0032008c62380438a86010a011c0190a8600b400c802300fa011c67389730b9a023c0914023804600b400c8043008f15246704023805a0064003807f0156163402380430b9a008c6744047808e339465e8ce7181a2e3466b821301a502ae055802d0086006203fc02d003201fc000807d197a339c5e28ce1072a076c2a2805519ca17346fc407f805a0064000807f00fa151c2e6407f80fe0fcc055c97319cd01fe0238ce5197a339c1ef8bc48087083c495807d09b60404107892b09b6073413a81e700860c9a03ec20f1256136c1278274808f01fc013c20f0a3224ac00284db04ea0a4418081e300e610c4036401980fa02ac67d802700aa347c62e801919d6011c5cf808f194603ac1f5857119a2002c2834047840234fc0f983a90f4a328c02380f581d60faa055c07d004e00b4195812504c2141a03ec07d1896009c02a8c530032311c5538aab0a3a08040558c5f0b26193c07a8b7d12e608040238d570b72289c2e388a9058e0aac112818f0ae620cc3c783d881eb0e040f940ab805a14fc0258c59188600240118bab18b6076439b407d823e02ac1348201141e1b4c36a88a90f3611d4055811f004e006403e884901d603d208fc027015609a400c807d19fa042c5c7860510e20d82085c80d027103064b38481086a089a055c019004e0154670807d0b9a146c13d800708b101f602a802d00fa02ac060802303d2191a060c53f018203ac139863e818300b4195812504c2113a059c02d048204e2055c02d06560494130859880fb00b4195812504c209ea033c64f019e201202ac02d03ea02aa01cc4e709d60d2a013c0190072311c62e8c4b18ae0804013806718be2a8c0258055082e310c62d81c700d300145be40678b2620046d887f516fa00040028bab0a1a310a02acc571546015420b807d16f9009e62b8c5d1872009c62d858d0ece16e46d882af0fea317c0348b7c804f30e462b8c5d004e314c2498c5f01662df403387f4816731742498c5f00d3012c0028c4280cf1b5c6dc873314c2222a01cc067018200e41008069021634c408f86d31a96356c3af80b307d5042e1008a0f0da6356c05980f587d6191a059c793016501a6100806901ea34c468f810b1a7e047c36b86d31a961ccc6ad875f0a0e071430e8007107a2f5a08fc7f5032e2e7c0028cd0821734c45518055082e01f45cf40f5840201a41348a0f0dae36c4085812d01ea200469940f59002129c0018049000e2e8423f80f517b1042e0348aa30bba015429f84170216346409b8b9482171ccc6dc8a610b6900e667a8cfb04d2047c0bc8db1021600e43b3410b821618143b3411f832206345c78005197d042e67a8aa300aa105c09b8b8e8183019c00c8ceb19ca042c674858d0bda0ca40608ced0c9e17cc06687fc821733940348ce104f6000c0248007171a11fc5e280f586b2360a033c0f500ce042c42a8201141e36c434487668217019c07a810b023e1802096c3dd0ecd047e1008a0f1b62023c4008ca48217080442a8027141e36c4102853f011e130c64f40f580320bda060c58d01ea1cc42a28ce1018230340da8423197a221c1c780f980122f12060c54519c2001c5e2838f107a2be444340b3958a128c5518103016a131c1bc408188fe20f2034c1f1005a12841e180b310c62c04209405583e202ca013c02d078a19842258843091e10a41c284c901f1006604080690032009c62e8c4b18be30e40758c5b102e1b146c98185033e310c09686ef000e3002027c10104ea04fc082402780320204034802d18ba317c62b8c390b261d8c18b875f0d8a1e6c6298765030a06dc62d851303e22eac4318009069a13c462140198102013c18b802701d60fac08580190016067c1258d4104b207dc0b781cf1aa10066040804f062e009c075810b07d600646688089183e001c1ff8bd68033013c01380eb005a020418b810b07d61d9c6d2811f0d8a06140d2801900aa331c68e80070dde305200cc6c5030a146c6dc8767018204bc00c838f0619006628d864f0ec61ec43b38da50d26015c52c8bbf14aa00645ea412f971620a45b740c18c9e1d8c3d887671b4a1a4c28d80570062001c0978089181630745468a91003315f40b1816107120e2c166824503a200642f984810bde1674133861f090a1c4200cc43f086e03043a58018825f2e2c5bb86ef1739047e6698829023d042e67e8cfb19e233e436287b7100206140cf8da5197e1bbc608800704ca2f1a013c081009e009c0058507062e02e42538593011204d460c40278102013c18b812f004e347c668810b0fca2e7c0fb878917ae0556003850682170c5c68f800102aa2f5a013c081009e0c5c097802d004e1f9415081f70416084432f809704fa0a7c0e485930c9e1b1440087b70c6e1d8c3af81850d2636943408db907521e6c3b2877906960d1c18e8573086a11141a6837507a617cc24083330662099c23284b30216015468c8b95198e001c0db85810b5e262c0b181d310f5042e33783b303820714163822902161c440a887ca83930c5c5d08d2119a61e2408fcbd9000e129a013c317000201540e486c5004e)) (q (ReplayFast.packedGroup 6 0x348a039c549004301043df814b000e00846648cf300c316c468b40218f7e052c0018007008215041e2866100420d1c1e88449069a0fb403984950b4e0fdc1af807103ee06d40308cf2836b33045e0882f19b5052e3df8003029505d61c78552829701040a587bf1a16345c5cb8cc906aa001c0b4cbcf038a1c7415c414b80821efc003800301ae342c08fcb97179e071438e878d01f7150469240f7849225a2020c7bf036e001c02085430a9214640a5818500da213407b8091036903de690859707c101b62d28003000e083c036854902ea05a41b184a501f603dc1f684bd039a0b7405d40418f7e001c0f387bf036e000c00383770a820f143308021068e0f44224834d07da01cc24a845107ee0d7c03881f703e6165c0208cbf023e2efa0f9ccfd17b220bc33240739bc20e140a282d5003e0c5424680b100e602ec16c8102836f1efc00181b683cf21340f2c09118be2eac62981c9090e12aa0e4cc4b10522eaa0dbc7bf03ca083c00381e70a92150c28c8065030a06dc1d48a39019e072401b81b507c1079e0f287bf000e083c0c141e58f7e001c51c80cf0392068e3b3864910521f4a020c0910082312a0c1c183055a0c04036404f8306136c027411d846605fa039c11d02360e9c04b83ef034614e2036c07300da10c40bf41e38cfe123405882e1012d06d662c8c570a0a2eaa0a5c20f09b6060c03e813f84ea0adc09f40658a32083c0b4848d034a05d430384df036a1292030cd2503c6348a020cb7d1756079462b40218cc20f141a3847100c23784010814b055a115c0208065093a03fa0f2c1931c5106a60d4853883c713fc5cb41e18476004a0e4c597038f024462f41c5979e20a467941c39a56163c69341b9834a0e941b48860836f19fc26a8183073206e411f8070836b14241e5808700e1007e038801f02fd029608280a501fd052e1a5814b0671050e2808142827f083c3038b1303c204fc26d8096833b0d1c254831c832f122c297419188721e820c7c441103905d6107816905660b8c081415988fa10d4169413986aa1b0a067c0cf01ae04e43cb8b8a819f033c66341558ce60e1209ac33501a70d041c380d2819f033c09a81398006182a09bc4a108261054237845b09ca1a2a09ac0d709422e2c097c355025b10542098125886a105c71c412385f2043a08fc82f1999042e2cb8cd28213094c25c410182b2116c27480fe81fb0c3c03540f59ab61cc405940eb8bf20bf2071c3b90a29035e4268cc881a70ea41c240cf8d5a31b2060c2e509de18ba059c19d076e080c35b85f4815715e46f6406780460064364402f80ce00ba011c0050045028620484031ae900b61c78a828047008c0168001003233245e780a119e6160c69181f307520e7a050c0191992012c0008bcf071e000c0508d2303e60ea41bd872d1ade0cd436080ab0dc21aa2050c01919922f3c1c7818d0afa1b2c26c80438a86349201cc38f0141008e011802d80061942011c01919c6001400c8773003233240168bf30046348c021803919e500b61c78019199200b467980a183aa0282016c38f003233241db857d0eea00b469480670a86348c2b58d24805b1704017802c8157150c34a4085871e021203fc1d50385019e09c869d0bbe15a2030c019069601bc0a08338805b00b435440478af61ffa021c0190a86146469281850a0a1dca01cc019000216c2011c13906ce07cc011869c805b006401686e0805f0064352402d8032332400c853f1a4a0e342d687751a460b0400081db179d006628580188053042429640278d261d9a011c1a50396000c014802e8033008c0058507005a0064011802704ee1524005800903ca001402181f50a8e035c01c804718a62e5460a8d2104d2019a023c005001607d406b85470a92011c62f859312e601562a18c58808f002c1348543043a01fc023838f1006259c067864f1841011e5ec80671749010e00c8023005a009c0f280050a92002c0218c5304d202aa021c02d0032008c00580270012079400285430086316462b8b7d0cb6096c0c885c4808702b41348043071a011c071404398361b645cd4023804633440308bd7008633ac02580b31a62015468f838f0afa146c07a88548167008c668804319d600640598b9f0a92347c26585431a6d02ce01180030a0d01860118154808700b40218018804700642a18022808f20d44464023804600640238061016615246638d1b179a2e5402583dd0b0902ce2a48cc718a6012c13480b302163482059c3dd07c101860598047004601846218c5916fa2eac43c87f080c3006401180b304d2030466680610a8e334a060c17104ee012c01c807f031605d443840b3808e008c06981f3075202cc6218bab0096174c35440b381a604e421a80470006008c13480eb01660302075c269027210d41bb821d02e209dc025803901d60e3407e896681d7120469c40d3808e000c01180eb1886316462b80d3175503ae25d8269009603ac08080611a65040602582690ef61abc6d881db10022f62075c04b1a5a205420e40d3831a1412023c007008e034c02a883a81a70064023800101a6152462940d38046006400382690a9202ae60a8b950db23462023c0070046000402380ab18863164600804b071a317c2c98231026230e40758c5a8157008c05584ba8183120466940ab84d205c413b804b0072) (ReplayFast.packedGroup 6 0x327c0ba849b0606001c216847d176a078c21a85111939007e2a084a1082a104c223841701e2001c32a80b510a60efc0818385054a0e1c00f81f7037e1c6c37540f18942104c20b84150a8216d421a81d712d2177c04484f30dd236e40a4833f02ce30641a6868516ed030e2a08c5f18b230e42508413082e02c438e8db9039226dc0158c5a81630cd40b383950999029e4b4895d04da061408e404f90fa1362022c1e3082e078454d8e38805712840f887f905f20efc0878384805300ac2a38045004200646778cc5005600a4439828b09850116010804f0002029c5e38029071e32fc0158377008a01ac6f28735011e0722053c021009e00ac0148377019e01140358001014e021c45540a7871a075c0078171075e37946e986ed0e5a0aa415381f703f6364c3b781cb02c205941608dc9050e2ca4385404f809e2e3c01087970051013e01480210056033c053804e80e701cc3cb87851731029e30a802880e71e5c5b7404f8a7e01363cb8b9a808b000400c8ac51546128c001807308de116c08082b509fa030a015c0210032011468a8d130b2601346628029009e00ac00780f0809f164c107837700d6122c2158518808b01341078029008a013c00081cb027d013e08d8045809a00a410780450002072c00180a6808b0114026802906ee00ac027404d8042006402680b1028334542c98d12827f04fc2c98d310f0a2f5a09fcd330f0a2f6208dc02901e60082058c04d0bae1814014811b00020ebc09f859301622f5a09fc0b117b1046e010804d005203ce07985930f2e2e7a079c797174103c637c8888814f146c6dc80a718ae17c45d540a78dd202243e4404d804200640268cc5003233bc3b38681014e003c4148888814f006467780a7015f001c43740a78306201c5e5404d80520ddc022804d009f065c035404d808a00a46ab88a9075e14bc23f804f03ee1e7c2bb8cfb0c363572022c021003200a469f83af0a361ba40264029805214fc01080290a82331c022854319e101166908d1f017620043408045003234240008139172901165e681d50089013668a889d18bd00d60008bd48053008401a8029009a166c00c813f1a3e07a41948d930fce346c6ab8d5b03ae37d460a8007179a01160e087c31c5100d6014859b07d601340108019027e355c3b38dc51b4a348468f80450c9e18841528035041e07340e7882702c100d6014804d0b360fac0108019027e347c690864f1aae37140228621054a199c23f8d1b0ece369467881d7055e37d464c8c15006a040c00380af03de2422026c545004215242cd83eb0032046c6ab851b0ebe029c6ad86e90dbe34e46878cf71a6e01343c8807f17a600040038b9b02e6306a026c64f0032343c2508c590882013444e829b01e20d341d48d2d0bd60552053c0210a92166c1f58d570a361d7c6e286e90dbe029c67e8cfb0c66193c333862108fe0a940a080f3190d050667d8cfd0c9e006467780350206041462580af028211040268a05053603c41a6845b19ea17ac2878674814f166c1f58021003225d408d40298052347401080191a2200842a2854907d600640538d3d1a6a34ec67c8885030a316c0c084410bcd029e0678cd8805300a42a281431a361f9c01080191a12052c68c835303ae15ec27f8839014d052e0eb802102962e5400081cb034a2f340fb8395105e02ac2ad414b80323424092806b09e6022c3748159182904961aa8ac5024a2a8a0a1c0290a8a008400c813f819e335205dc3dd1a3d00a605d8029004200646848d1f1a320d4c1ee86c2817700a42a5820f0396008400c8d091a3e2e541ee81388057083c26d892b027e060a014c021028615240158019029633f467b8cef0c0a33ec64387b702721a645c78003000230440148bc6805700840a18549029605fc69b8d3f1946075c15789690056090c0ce842d08fa000c2df8297015e02ea0cec7db194505fe00c81750b92164c3328d1509e61ba40458c2108fa000c21a82d3174105d600c8767105225d46878bd3027200045cd414b803212840278413082a084421382bd0282116a0a1c021023f006408dc0cf198903de28f806d91263152010c0210a7e03dc692806d0042151407b8cc90a8e33cc2dd8d1681ef03dc010854719ee01b4010854501ee035c2aa851f0ca203f60038bd281ef035c03680210a8e204c2dd864880db01b42a380208183075c2ae40b190520e3c3ad40a9905207b2043c82902e901b6010853f010e035c0368cf31a16345c30a8d24812f0ebc3bf40879472021c049c07d0dc5021e03687c680fb101c20487c0808319fc24680b1012e02a4020407382060304082406d8a8a0082032c007179d010608d8102806b13ac6f0865e804300840208551006a1efc0038041004215242a083c50cc2000c1a3819d069a12a42468087093201c406c81f7030206d40c280f71792341c41b86be806b00843df8035000e24ac28c8003049e019201ac021008201b403580730f7e001c41287b90ab22f3c157807f0dd61ccc01a8d1680e7008402080fd00db010401087bf01ae152400180071936047c2ac4065841e13b421886dd02861fb2020c09300431efc0208021041e001c032854302fe152403e8185199201b468b8bcf1a461414692406580e6010401080d70f7e000c003820f0a8614640c18d25030a019468b8bcf0a0a)))) (q (q (q (ReplayFast.packedGroup 6 0xde019803700c2013201bcb9d17360e3461989af0b1e10d45628ba080670ec407d806101ee349200ac02700860cdc01b8015020601cc04880b505f602ec1aa807712261db420b8087006502d62508415086a1c4c38f8d6f00bd02460228073972a2e6c25083b90a9210545c7843503ae1d0c1a04015806e009c00a8073012203841dc80b481c3345c2cb8d20816b0d5425c8d5f0aea1524076409187720424039c337172a0384078851b10820ee437483c100e62e6200ac0ff004e151468d80150fcd00de0218027012200dc0868045016a152408dcd1d0b1e3482086cb9d172a2e84250858f15361e8201bc037020f1fcc0e14037877204245cb80f1077200dc5be40918122040e2a281251729024604880ff8a8a2e52048c355012103ee5cb80f780fa1012078cb970b2e2e82076cd25002a33ca070c6e1172e06445cf40d98112315a068c4a70b1e17fa061c87716ed02d61ab8015017902a60ea8bcc8123151468e8d170b222102043c5f90b6e0b84178407786aa1ba46dc8799067501ce2fc854106820cf421a834d0026086c0aa405f894217dc0b34043804e010c02f8be3170201ac00a8541193d019e3c6810d0f45017e3f48043004e17ec0478b7d0772017c21a84fb082101861d8835512ad017e10183b910160d040768dce802b075c353805300b21b9400a88a680b30ee410183a10d4d010e0218c870a9201aa021c043004e17ec04780478266314a022c2530071010e2a488568077163c4244039877212e2013c039004e331201cc01901ae009e0238007004e010c6778bcb17de00ec01c8d088077009c0218cef179607545f786a70dd61a643738dab0406011c022803b00ee000c5c9403b8076017c083812901c21d6464b4043804e2fbc2a4886b1826001c5e580031726342417d80430a86343a023c02710dd0116013823480871dfc6e380d08083111c3d6402f81fe049c38040278082006401380c30cb2009e0178027003201140238060805f010c0138019005e01645cb80c30032080c5e781d50382208c1ca80fa80b3009c021802f0cb20c440488bab010e0e542a08c588087006402180c30cb2010e01381bb003201140218067008e348c68b816906b22e5a023c1bb03c9010e01380190086348c5e7804701f5010e01380a90b2e06ec0d14027808200643eb80730032009c061806700322e5c5e78d1702ee1cb46c880d10085009e03980270152196402280b50122016462e8c531756121c0908d8308320d3462d83470a860d0a02cc6c5030a150c2308bcd00b2346a05ac067062101ce00c80730a921922013c0a90032009c03380b519e6348c68b8b97076e0d644aa838d008502d6054802701b2019c00380b50802165c23083970836305206cc067016a0e4423081930f8a2f343468256816b165c2418b94804f006401380738a9233ca013c0270002165c2a48cf5171e0e5c20d8072804f009c2a487f6804f165c2a48bc719ea2e3c01386b08153011400c81c71a55011602280a71989011602280a917de1514684853f0f76343a023c395008d02a60548045003202d407b40c39122315205ac0a9008a194400385bb0a3e22aa054c0190fbd011e1018046814f006406b408783aa208c35340459136151c0224073800e3042022c0190fad010600c81108067346468d8b950af6064c6bb40258a62130a006c021001a15142a3802519e211743cb87fa804b00cc0108029001a0094022800700822062012c025004200a4019800d0a8a00c402287570083128c001804100e5011606780a7006500960108033019e00945d58001026500960188024806700342a28c53006606cc5e6403380520084006854518a6033c0ea80330eae151456284a30006010421a8b9509823462019c00d0a8a20ea00fcbcd0a822f4a006c01f019e008401480870066003406c80450a862f4c00380c2808b33f45e383af0002001c5c78c1106aa04e41ed858f19ea011467c400d815200340038003071a185c5b7400d871a02d4006802101870004058400d841e00343b5800f039621fa05ac38d17560ebc00084bf16f902a65e383af00020e343294033810e007c0678021015200cc05a85430006013205accfd051e21642c78cf880670e34019854d06ee152a054c0f1019e008422e8519030a013a043c01f0152021c00380c28153007c08d80b5019e00a40ed80a90006040c2a48519172a06141ca835512bd040e0ed8cfd171e0e541aa846d085e20e44af8cf50cae33e2054c031003e046c05a80cf005202a4081800c8237150c087c54119e1040e081820f0a9214640e5818506de3462081c1db0a9a0e543668cf9037233d4080c57b06a611aa078c0d908ba150c2da40d980aa312a019c519030a136401986ca81872f342a48bc6816b346c2a48cf6810f007c0548089010d02a660a85491821021e62985491895007e067801f0042029c00380870f2e206a040c0a91052105c39a80810825029e01080a7000204cc058c0890f2e2dda053c087060900960438baa803f007c42780cf004200a404785410376037c0128c5f18b20abc0eb84f312ea029c4b48db90b1e0c640588c5b082e0f1c20881e301b2315c2c383e90af60d4c4be401f819e008400f8d211076001c0018bcd172a20a41ff83550e4e163c19f82071a39007e0dd80cf005200842a080c3003e) (ReplayFast.packedGroup 6 0x164c5eb80110f9e15040f884a101e61fe41a68353077e19dc5e8401180720044024847f012a166c03081d50106000c5ca809d8c8a1d52041c1d507f6360c05583e708f20d4425b82c901ce018e1e484248023004401c4061809603fa01cc04b01c20bbc08140118072012c00880c303160aec18280bf0e5a20ec253861d107900e60258c1502563082008c30500221b2c6dc873301120184629401183aa012c2a7852502ca06141218011071e026404e87bc802302ec68c83a506fe10f431a8369089a004201bc0f5006e00e40038062805f0464250802e80c703d401b80630072146c6dc80830d82059c00083cc810700e40258001027215045d08b9d16ee13d45cd407f8a1a1d7c5d1881f08162f4201cc0390652364c28d8db900fe000c04181d50117288c415408397aa2f3c4048b6e80ff00e400181390a1a2dba01cc50d060900de03180f50072012c01b810701e600041aa80b4807303d401c804b000601fc05a403981ea012c04180390935020e425858f0116307201cc0f5009600e40ea810707d6018c0dd8085094203cc2098415069a0d4c2a0841704560e6c1ab81ef094e19d41ca831f0bb60e0a03fc04b0f5e00e2031c0f500fe018c00383291b26020c5e681d51446000c5ca4083812a012c013803d0239018e07a807f00c6020c60a8d1d02e6223a041c7bf00fe03d40318001027203d4025811e80c70ca46c9808301a2009e3af8d4b1aae356c28d87330d421ba40ff89e70762009c3ce8d611b7e280c37b878703a6074403184ad09a20d441a782e70502296452a871081a30ca46c9851b0d32034407dc09900790346025811c80ff03d4025811b00fe012c1778007007101fe07a804b01a101060208810807b0ca46c98d571ab6146c399869903aa38a4354838f007a00fc41e807f144605940c383ab00f6039c25882cf027a044a04cc1d5071e00fc04c816481eb0214067407d81ea01f407040f5825634aa071c4a10ff2048a042c0090109035e60d8ba5182630641ca810081432e7c2c98ba0810b02142a480f4810b035c004800b01f6038c00c80a10a7e2e9460b80851841038e07d800b174a304c1c783af03560d5408840a18142035e00580fb18290286004800b01f602840718c128143002c5d28c1b01ae305c050802c81af002c60d80d7022300145bb40fb801603ec004810d077a04442a180f4822302340448c59071a04441d784bf000a2e5a088c111075e1dfc39782791abe054a090c00b1825008e6858023172d047e5d0812b172504760958bd88223002c18240a586020292033c1d90f1a019c38c86130cf903d600280f480bf017c692410d801621ba081cbd90b2e2f3a071c01901c503d607a800b10de03ee00c87be81eb03b4071800b01ea03ec08181250fa1040e5e380ff97b204ac5e640fb86aa03de5d280f30f9d03d61aa80e3001603d4096847f1b0620ea07ac355001604b4250803281e7128409640ed8016030a071c00b0f7d035e1c681eb0e2e1c646af873105a624bc1be40cb875e042205acb9d0b1e2e82059c12b174102c61fa853681570e3c33c883c812707fc3a640919b721ccc0304077882e01ce5518c8680c30e3c558883c80bf165c69c405980323322006c00d002900a601480148043008400a405382a21d2a026c1d90ec1011608f80d6808703746e087a2804f0ec46c340258032331200ac027002a033a00fc0451aad005600f80150006165200fc027002a009402185410002153419b82d1009a069434e81cb05fe150c10c82370a720d3400f404d800215342a1801f06a634645e8808119e9007e19e89130e4e105c2088413086a11fc2b0801f105233c2022c69f01e9009600a8027004a011467b800f02e2000442986a700b2014c37386e506a61de46c980e302ca0584143822e808b00540008027002a010c012804d00c20fec007817100be0112030c36519e101360128043004e005400083fb001e05c4022804d00bf075c1dc8203029a1a9c02986e70dca0d446af8dab0ef2364c1a0806301c615dc0b281610196135c2bf85cb050e110c0ca88990e8d01360008bc707720e544878cf50a8a02f40dc8604808b01140eb8246808b2f1c3d08da10e7500960218027002a00940008bd30a92346c18984e31b420482012c547008a009c00a80430002152419b82d10006009460a8ba5184221741c684e303b60e4c2c98c19086a30744088c1e804b022402681a5039607dc02f81b918a60c143e6802480bf02ec1c681b101560d72026c04d10ba315a026cbcd1a320e544874045802a010c01385490002000c3798d57179a305434b873b013614b2021c7e3002900ee4fe8bce80732f542c78bd8806f126c01d866c806708843044015806e0ddc013801516e20cdc16883d7006500de00a8bf10086009c00a8b71006612846bc805f0e2e357c55d84148067044400ac02700660ec400a803707ae009c0218015006600dc1aa83b10972244c084872308061a7c6ad87310166150c679403781262e5c5be80b1051e14fc5ce81bd174100ce0218033002a009c19b803706aa150417d803912261c8c374841711522a8c690851b0a86104467884350406202c30c8576806f15045ca4033802a009c415853f0a8203840224015804e010c00a8033006e0134030885d071a30cc5cc89af086a2b1420a801301e5)) (q (ReplayFast.packedGroup 6 0x10ec38f84171b2621a2030c651182e00e6033854900e2018400c8039002a0214305809d184a30a46158c230a86309c1b881db015502760338c1f007201c460c8c1d002a1524042860b182a0ebc02588110a86021c21a84170e4a12ba03ac8c70b7a1082033c0670a92018400c809d00ea02ae0a78ba680eb00542a48067013a063c03a8ba4813b164c37c8c1480cf15240308015010a182c0258b7b18620054025806680eb0184306407180e201840008b7680e30054042860b00e22e9403a8543183501d61948d9303b60e5439d81650b561082038c061002a0214305804b0b1e2dec03385491861019e00c8c2d065a00045d44061802a0214305804b00c2019c2c78c2080cf00642a48c150196304a030c019182604e400a80850c16012c61080191826164c00a80850c1600e40258355025a307460c8c1f03c2011a01cc039002a0214305804b1842165c60b801918260a142a48c1480730054042860b031a0ca441086d11b260bb40fb816302c2073c10f8a8d039a150c01c84d9183500e6166827f002a0214305818d06521d4c2af825d009606ec38686f103ba15ec29385eb05fa170a01bc067007100562a180ab030a005404e800500c2152441d87bf0186138400c886f06ca0f5c1c68255006e0ea403a820f00e102ae00a809d000a01842a4851910761efc061801910de0b441eb4061801600560558061000e0052030c09d00c20082055c09d00420064006804f8a92342200ac09d002a008428c81850032150c0068bcb0032331400c804f1a1d00ee033819f0352068401d823c8153143c301406780ce0b0c0d0816c814f2f14003805e813b0c8400c8cdf0a92338404e8ce9014b0a3c13d409d8a923384229858f0a8e33b2033c19b00cd02660428ce0812b31240448007181d024e623801f1895022e62a80838032314203fc58f19d100460428011197d01f60cc82be80a309c402880a480db13dc23d853680cf0b0c29b406180320034437405f981a00346094057803e33c2023c543010d00f600f8cde8077143c301816c8073066c1b9816e806f002c2ca402f8af607641ca8564804f02146634023885a1154043401f804e008c00f808d006e15c40178001000e2dda01bc01f004e1432017c36b16dd009e0118597003e012c0e34023803e004400c80230ae214343b98b968047007c02580110032041c370802717e6008c68b85411a4a19ec2ea818b1a461a545cb40238022006400f802717e607fc0258d2b066e008c0c580930c32187431e40278096006437085a5005e0f142a08661068e34942248201069a31540eb882f011e148c5e78295004e348a017c019066e345c011818b0b1601b2013c35f02ad007e04280a7002300bc0088027003e15c4444402f804e143400fc011005e007c02585671a1500ce0038bca805f0044013804b1a2a163c688802f18a221bc04780490942325a017c0111a1200bc0578bca805f0044013804b1a2a163c68881d510de0124001847f172620f43948a22804f004400fc0851989004607a8037002200bc01c859b003e1efc00180470652364c045401f8066007c1f18007004d007e0138007028e007c0bd40278076025401e89e7004e02a201ecbf1007a2e8a01dc3291b26146c34c81470076009c07d4033806600e600387be8067015c01983e3012a00e40ea8dc28073021401c806a806700cc0ea87d48067037c1948d931aae37146ad851b0d3205840b281c11c3a06240c381fd058a00cc04a824d0a661bd46ee8dd50dfe1c2417982b10cd62c942f28b1c8067051c01d809910f500be07a8011005e017c03f80330a361ba42508413082a105c21a80d3110d017e01780f50022355c6ad8037009604e402f803100c200040be82da80c300ac0008b7d0c8e2e7a02fc0f5005e004451380478a82214a017c0f5002200bc023805f0de60baa02fc45317e1011e02389e70de602a2023c22d17e100be01b80f50022012c09c802f0002047c5ca40399aae356c0258e1d022e0c1c01e8d20805f012c01781d501fd00be01780030652364c6ab8d5b0b3638740e0816102ca0b140fe81f9031221ec04483050df2314a017c13900ae030c5b78b95012a00f2008c0f5002200bc01c804b008e075c2a0805e808f012c1008489000203c201cc0f5009600bc03e80e0805f004401b80f50072011c0178033800e00ca017c04b094200bc2a08413025a105420b834d06a60d5421a806100ce176427040678dce1bac6af8db90269018625085410062174443f80e30c960e12023c011000200e400880f500c2001c168804707ae02e2030c04b01662e5201cc011006e03d401c804b00c200042a0862503ae0274041406180561284000812d06aa028201cc007009600042538047025602e2008c0f500221efc025810303aa0804001848901e1004607a8037002200e402484a10096000c40c81d500c202745d040618006020c2a080670c4900e601980f5006e004401c830503aa012c25085410826105421a80ab05f21c0403082e5016e022421e80d68157190c2e840618c862f7a01cc06101ea012c6108593183e00dc01c81d5002218242a084a101e6306c209834d072a035c20b80e50af21592041cb7d011e2e02030c0f5006e004411081f1094204dc09687f905f20d341a983bf013e0e141f880e501b100e65d2804b17b2) (ReplayFast.packedGroup 6 0x1341ca80251b1e35d403b80bc809b00f40348066807b104c1ca8417066a1c64398809700260e5420b83350b3636e40128cf10a8a02f428d4013804a013467c839500c6105c19a87190e62025c0398063085a0e5420b83351b720134034802500b61034009849f0942078464a87b71925004e0128c99007a128c3db80131a05016e0398063072a105c19a87171abe0134018805b004a33c202dc415086a10a4213805f004a00643898bed077e0e140a28673074e17e402d4073809a0094039835319e901ce1ca8063082e0cd438c8731012e0134034812d00cf009403384a119e1019e0128c8680c701341ca806900ce104c208847f086a360c03985a900c501ce1ca8067066201346dc87190e6201d4209847f1b0601a40128c870826017c0128aa3007a128404387b71a05019e0268395004a0d54039863100ce2e4403c855d03b60014661406780e60d4c1a6804d0826019c1bb805f004a18a42a54067872a18c403385570af21044209806900c61e54034806309ba0064334853480cf104c23f806900be1dd43b48733107a018c0338629010d019e033841280e70d4c026806900e61dd43b4873300f2104c23f883d00c619c4033c0671aad01e63ba873300eb01a4012807880e70134034802500e61ccc03a80799922104c012847f094220f4680407586a60d341ca80690032104c208847f09ba20f403a806280cf00940338c931932164c24f8c9480cf009455184a100cd01ce1a9804d00d2009428d8413082210d403c807f00e6181203fc47f0ce21f040314079882210d4209847f004a324425087c11a0101d63ca8472807b0094251803c80c7009467f84a1191901361ca806903b201e4031803f0d321dd43d184b50dd6037429e82e90596013403a863a80c701e41ca806907f601fc3d187750eee36e434083310a7a0d44164806280ff01fc04d832480ff0b5c1ca807f06620d44031c09b096e018a03fc3951b72013203cc1d9072a01a419a87191b721a5c6ad8769007e037429e87a305d2013416b80e900eb1ecc37f82b080d301d4034884680eb023c196887480df093421287410df501a6012885700be0094157808f18b2024c29e800d0dd636e43c6806880cf34142c98d0280bf019c0198067003201bc1fd808b02e201d4003808900bd01d60128067003201bc6778cc500721504684406f80ce01ae00c810c80cf019c00c8025002201ac65e854101320cb407c406b801a001403580ed001901ae00687970016150441d40678a7e1534012806b003e019c05e81390d062e3c02b800110b22f1a033c06b003e00940338355171e00045e3832d021d019e012806b003e01bc67a853f0d861814096854108fe015c6c183af178e019c0008b8e80df01ac00f8025050a043a035c15b001a01bc035815b001a015442c804680df056c006853f004a01042a080a519c101ae2a08ce080b714041844055971a04e401940498a8a3382013c02718f9011e0008bc4808302f400f807f19d900f62508d04807300640198081179500d60cf81a7010e11dc1d24033804a006401e8cee804f00940478092804b010401a8033004e009401c800318b62df402483af06aa11fc0af8054804b005401a8033004a009c1d783a3065a1332020c041000e009401980150096009c62f8bab0b1e1be2020c02500660104600813100a901060128033002a012c2c78c5e806b020c019c54300ea00646878015006a0094019825d104234340258d15013e203c0ae818510e2021401380470082344402d8393105900ce2a18025013e005401a806f101e05744108085004e0ddc047806b00ea011c02580191a2a00cc686406f813e0054042802706ee00d4047806b0652364c03a8047004a012c00c8d1500f205840c68d0d0a8600ce0378d0f1a22016c1c9803280f3006403a8015162a2c5c12f8263013e00d43af8d4b0d1e00940ae82cd0da2087c38685430d0e38ac68781db11122f2c0038c1301de01e40ef409f806a0ca46c9802502ca00540b1818b00ea00642a18d0f03b6222203ac03508a6009a037c015004a012c2fc85430046021c07585e303c208240824041802a009402580190081011e01a802701121be400a80250096006401c800717b22f2c0c78bd68083010400a80250096204402383a5089a111c359404f83c2021a01ac015004a012c0138019006a01bc027842d0006011c0a080a1000e0cb40c5835b17ad01be00c806f00ea21bc0128015050a009a03ac0ad00df00d401380190092000c23f806f1a1a2e641aa8d83000e2f42037c035009211fc001802700320f046c185431b0a03f201ac015004a012c013806f0a860d5c1c680191a22009c1d7832d097e00d2037c015004a012c2c7806f002a0094025858f004e02242618c211b4a000c0038ba10fe22f62037c5431a710146011886e809f02240304025802a02140678024804f152401385431a3601443b38da5009e04e45ca800100062f3460a852103b61cec1ca80751a3901462a18d1b002a009c025804f02e2046c05d809d1a32011c01185f91022105c21481e1084e10d4226813b013e2e541b4853b01ca192c0c281ad07f218ac5f8828900de014410485e2813b06341a983cf0fba1c7c35e876c804f009c00a404f8032013a012c015010a009201ac035173901c66938d2509ea34aa033c18b0972))) (q (q (ReplayFast.packedGroup 5 0xd5409680190002009c02f8ced0b9a163c6748023009d00660028029004e0046125800c8003007c0158007004e00a400f80250032004402f8cf7009633f460884f519f200045c78139025e013c18d4001803e0004015400980022e32002c029005e001402f8ce700260024012801901260224053402f80520024067802500be097400f804b19ee00bc67c80bd026221c43fd8c10805f009c00f802500be001413b802308b900260028029010a017c673800900262f12002c029004e017c00c800d006200bc005803302da0eec2cf8004806703542fe8214800b00140b6803f06d900c6014800d004e017c01881a7054600d2018c0270052003402f8037006100ae014805f004a33dc01e8bc6805300ec0158033004e092c014402b8066009c015804104960fec01c808a8083006402f8050807700ac013803300be00641fd803b0116014400c80390112048201cc0191a223314450805f0032343c5e5803910520e546848777018215143198d14807700cc013805f0052006401d80411c0a05ac0624041833e0014036403b804e00cc014803f053200ea01fc19f016205b201dc033004e00a4018cde31a8100be014819f007601f40b78293035200bc0548588805f13140d44027804e017c00c803f005e00c46878d0d00d633140648888805f00fc013805f003200946878bcb1a1a07641ca802f0582105c3ba8777082602443408d090a7a15142508844807f009c015c019004a33ba013c02b004e315c0448007183100ae0218bd1004f009c01f80430056010400f8bc4808300940338bc2805700340138353007e010c3318bcd001603da013c057008200fc031804d00b6151400f8beb000201542e6802b004d019e042809d019d018e01f804d00c6033c012809d19b9018e012808519b9015e02680570cc600fa02bc02500ae3382026c0090019010601f804d0012010202dc3b900b50106067800d004a0104674404d807e00240678663001a018c0268ce080c70094020c04b031a0f3c020832880b7080c10b404d8a8a02542c78114807f010c01f805f00122f4a01fc05f001a00fc673404380860034009806900be34b464f804d094200140978b9a809b0c4c3b58d1a8087004c02f8ce7002600fe02f8025003e33da009c03d03b2004c1ca8069085e016c02183350aca1c6434b8d5b0ed228ac01f80dd0a7a1e8c11183e505ae0ba415887030d721a9c03d856f097d010e0ec83950b42107c21180430f461dd43bb86990d0200fc29e82c90099016e01e81d9072a004c21780690ece387439d84210d361a0420f84230c7200fc06e804d82260ba46f3403d8026166c034803d08fe) (ReplayFast.packedGroup 4 0x364c6d8801d0e9e05840bc84670506168c166806e801b000400a818b0096008c00c8355004e0cc42a4800d0d8e1d7c3a781610b460b3400b82d308d21c7c13f868d0576093400e80e1164a2c846ea8467075a0cba00bc355004e0cc4259875f0d8e1d3c00b818b019a05e436b869101b5005e2d1818b002e0074348868d0dae1c7c39e8179067e0bb413f85cf08be134c012400d86aa005400c8023004e0cc42a484b307aa062c6af868f1a960cfc02e801d00361cf40bc845f09a6031c111802900a60e3c006402980022aca013c18b06aa1c5c38e8db91abe1a3c6a58da50a360cfc00e81790e9e05842d1845f09a6028c06382830b9e0b3422186230499008e00c8355002a008c09d818b118a059c489871709a61a3c6a5801d0e7a05e423180c705060bb42e78025888609ac37e8746804703d400a401986aa0064462801906aa101c71c401988060d541fe89fa802700043eb4011800200841d281af01c900360008d168013282c0008ce2800b08d4000c02900020044002815b001a012400280010052017c0ad800d0012339a002c029019e00440008005004e017c2a2824b19ce3384004c013071a2f1430b8008802300a40138001000a004434e805f19ce004c0234011803200040028027005200445c64019803204e401440198052)) (q (ReplayFast.packedGroup 3 0x12c007854901c1003e00080150a92150c0a38d1b000e16145e6400d802e004a002c549001a022c0008015000a062c0258019001e1c5c38e8db91a96369428d873d02f205842a180e10dc207dc12e81cf1a4a073426580eb1a45003e0008015000a012c00780850032006c2a180e10dc2349466b82391aca348c1a68417002218d200dc001000a0054438832904d21dbc2a18d171a5214ac69285631a4500660008015000a062c02581070652364c2a181611a4a01c403081db00c900160068005002a021402c4017802a0214022400d802a0214067802300320d5400a818b001a0e8c25c8109097e1c7c39384b30d1a) (ReplayFast.packedGroup 2 0x2007c0014001801200140008020800b002c0034003800a00044158003000f00043df400580260014006878b001e02340038060801f0054007804b0a8600145ec825117a5003e0078015010a00143058007005a2efa007c015010a00142a3810a801b00040098015001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27817 : (runProg 6 (evenMask 217) (s27817,get4 s27817 0) p27817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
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
  intro h9 h25 h34 h50 h51 h55 h66 h75 h89 h98 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u53 := (R u117 Z2681 117)
  have good : Claims4 f s27817 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4982,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u55 Z1161 55),Z5858,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u9 Z2090 9),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3099⟩,⟨⟨Z400,Z5306,Z400,Z400⟩,⟨(R u32 Z1418 32),Z6152,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2300,Z7418,Z2300,Z2300⟩,Z3328⟩,⟨⟨(R Z667 u73 73),Z5503,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),(R (R Z6450 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),Z7664,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3594⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5716,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u117 Z1900 117),(R (R Z6782 u25 25) u89 89),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u55 Z2847 55),Z3824⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5083,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u32 Z1206 32),Z5930,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2155,(R (R Z7247 u25 25) u89 89),Z2155,Z2155⟩,(R Z3127 u53 53)⟩,⟨⟨Z472,Z5369,Z472,Z472⟩,⟨(R u96 Z1457 96),Z6232,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2339,(R (R Z7441 u25 25) u89 89),Z2339,Z2339⟩,Z3388⟩,⟨⟨Z706,Z5557,Z706,Z706⟩,⟨(R u96 Z1653 96),(R (R Z6505 u25 25) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R (R Z7711 u25 25) u89 89),Z2646,Z2646⟩,Z3644⟩,⟨⟨Z1022,Z5748,Z1022,Z1022⟩,⟨(R Z1973 u98 98),(R (R Z6838 u25 25) u89 89),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2952,Z3860⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5183,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u96 Z1245 96),Z6024,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,(R Z7306 u75 75),Z2209,Z2209⟩,Z3201⟩,⟨⟨(R u9 Z516 9),Z5410,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R Z1517 u89 89),(R (R Z6306 u25 25) u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2377 112),Z7505,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z765,Z5596,Z765,Z765⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6600,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u117 (R u113 Z2713 113) 117),Z3713⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5784,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2010,Z6952,Z2010,Z2010⟩,Z2999,Z3880⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5257,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1369,Z6076,Z1369,Z1369⟩,⟨(R u48 Z2248 48),(R Z7363 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3260⟩,⟨⟨(R u9 Z619 9),Z5455,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1558 96),Z6392,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),(R (R Z7580 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3514⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5673,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1851,Z6680,Z1851,Z1851⟩,Z2774,Z3769⟩,⟨⟨Z1124,Z5814,Z1124,Z1124⟩,⟨(R u48 Z2047 48),Z7070,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3046 u115 115) u121 121),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5022,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1175,Z5864,Z1175,Z1175⟩,⟨(R u9 Z2102 9),Z7201,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3105⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5318,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1425 32),Z6186,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,Z7425,Z2314,Z2314⟩,Z3337⟩,⟨⟨Z676,Z5508,Z676,Z676⟩,⟨(R u32 Z1628 32),Z6468,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨Z991,Z5724,Z991,Z991⟩,⟨(R u34 Z1925 34),Z6788,(R u34 Z1925 34),(R u34 Z1925 34)⟩,(R Z2890 u119 119),Z3829⟩⟩,⟨⟨⟨Z185,Z5123,Z185,Z185⟩,⟨(R u32 Z1216 32),Z5964,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2168,Z7262,Z2168,Z2168⟩,(R u117 Z3139 117)⟩,⟨⟨Z497,Z5374,Z497,Z497⟩,⟨Z1480,(R (R (R Z6250 u25 25) u75 75) u89 89),Z1480,Z1480⟩,⟨Z2344,Z7455,Z2344,Z2344⟩,Z3395⟩,⟨⟨Z724,Z5564,Z724,Z724⟩,⟨(R u96 Z1657 96),(R (R Z6509 u25 25) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7716 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3656⟩,⟨⟨Z1030,Z5759,Z1030,Z1030⟩,⟨Z1977,Z6916,Z1977,Z1977⟩,Z2962,Z3864⟩⟩,⟨⟨⟨Z288,Z5188,Z288,Z288⟩,⟨Z1327,Z6036,Z1327,Z1327⟩,⟨Z2223,(R Z7331 u75 75),Z2223,Z2223⟩,Z3208⟩,⟨⟨(R u9 Z524 9),Z5415,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1522 32),Z6324,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),(R (R Z7515 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩,⟨⟨Z777,Z5621,Z777,Z777⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6620,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u117 (R u113 Z2726 113) 117),Z3733⟩,⟨⟨(R u117 Z1072 117),Z5792,(R u117 Z1072 117),(R u117 Z1072 117)⟩,⟨Z2021,Z6975,Z2021,Z2021⟩,Z3009,Z4742⟩⟩,⟨⟨⟨Z336,Z5272,Z336,Z336⟩,⟨Z1380,Z6096,Z1380,Z1380⟩,⟨(R u48 Z2259 48),(R Z7382 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u9 Z625 9),Z5474,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1574 32),Z6402,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2434 112),(R (R Z7585 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3521⟩,⟨⟨(R u66 Z921 66),Z5681,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1863,Z6708,Z1863,Z1863⟩,(R Z2786 u114 114),Z3793⟩,⟨⟨Z1140,Z5825,Z1140,Z1140⟩,⟨(R u112 Z2061 112),Z7094,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3051 u115 115) u121 121),Z4899⟩⟩⟩,⟨⟨⟨⟨Z158,Z5047,Z158,Z158⟩,⟨Z1191,Z5869,Z1191,Z1191⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7227 u25 25) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3111⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5337,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1432 32),(R (R Z6191 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2327,Z7431,Z2327,Z2327⟩,Z3357⟩,⟨⟨Z680,Z5540,Z680,Z680⟩,⟨(R u96 Z1645 96),Z6488,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),(R (R Z7702 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3619⟩,⟨⟨Z999,Z5733,Z999,Z999⟩,⟨Z1932,Z6826,Z1932,Z1932⟩,(R u49 Z2901 49),Z3839⟩⟩,⟨⟨⟨Z247,Z5146,Z247,Z247⟩,⟨(R u96 Z1229 96),(R (R Z5987 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2184 u98 98),Z7271,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3158⟩,⟨⟨Z501,Z5386,Z501,Z501⟩,⟨(R Z1489 u25 25),(R Z6264 u75 75),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2352 48),Z7473,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨Z738,Z5577,Z738,Z738⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z6528 u25 25) u89 89),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2673,(R (R Z7721 u25 25) u89 89),Z2673,Z2673⟩,Z3665⟩,⟨⟨Z1037,Z5766,Z1037,Z1037⟩,⟨Z1990,Z6932,Z1990,Z1990⟩,Z2984,Z3870⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5211,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1351,Z6054,Z1351,Z1351⟩,⟨Z2232,(R (R (R Z7344 u25 25) u75 75) u89 89),Z2232,Z2232⟩,Z3223⟩,⟨⟨Z588,Z5427,Z588,Z588⟩,⟨(R u32 Z1532 32),Z6345,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R (R Z7520 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5634,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1820 34),Z6636,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2749,Z3759⟩,⟨⟨Z1096,Z5800,Z1096,Z1096⟩,⟨(R Z2028 u119 119),(R (R Z6986 u25 25) u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3018,Z4775⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5281,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z6116,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),Z7404,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z634,Z5479,Z634,Z634⟩,⟨(R u32 Z1579 32),(R (R Z6408 u25 25) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2456 48),(R (R Z7635 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3531⟩,⟨⟨Z936,Z5697,Z936,Z936⟩,⟨(R Z1868 u98 98),(R (R Z6737 u25 25) u89 89),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u55 Z2807 55),Z3811⟩,⟨⟨Z1145,Z5832,Z1145,Z1145⟩,⟨(R u112 Z2070 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3056,Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5062,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1198 u119 119),Z5874,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u34 Z2144 34),(R (R Z7242 u25 25) u89 89),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3118⟩,⟨⟨(R u9 Z465 9),Z5362,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1446 96),Z6212,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,(R (R Z7436 u25 25) u89 89),Z2333,Z2333⟩,Z3378⟩,⟨⟨Z702,Z5550,Z702,Z702⟩,⟨(R u96 Z1649 96),(R (R Z6500 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R (R Z7706 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3635⟩,⟨⟨Z1016,Z5744,Z1016,Z1016⟩,⟨Z1954,(R (R Z6833 u25 25) u89 89),Z1954,Z1954⟩,(R Z2916 u25 25),Z3854⟩⟩,⟨⟨⟨Z267,Z5161,Z267,Z267⟩,⟨(R u96 Z1238 96),Z6008,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,(R (R (R Z7296 u25 25) u75 75) u89 89),Z2203,Z2203⟩,Z3176⟩,⟨⟨(R u66 Z505 66),Z5394,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1508,(R Z6276 u75 75),Z1508,Z1508⟩,⟨(R u48 Z2363 48),Z7487,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3454⟩,⟨⟨Z743,Z5585,Z743,Z743⟩,⟨(R (R Z1786 u33 33) u51 51),Z6580,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7726 u25 25) u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3703⟩,⟨⟨Z1041,Z5779,Z1041,Z1041⟩,⟨(R u55 Z1996 55),Z6939,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z2994 u114 114) u121 121),Z3876⟩⟩,⟨⟨⟨Z308,Z5230,Z308,Z308⟩,⟨(R Z1356 u89 89),(R (R Z6059 u25 25) u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2239 u75 75),(R (R (R Z7348 u25 25) u75 75) u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u55 Z3229 55)⟩,⟨⟨(R Z614 u75 75),Z5439,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1546 96),Z6368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),Z7536,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5658,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u34 Z1834 34),Z6656,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R (R Z2756 u50 50) u53 53),Z3763⟩,⟨⟨Z1105,Z5809,Z1105,Z1105⟩,⟨(R u48 Z2038 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3025 u51 51),Z4809⟩⟩,⟨⟨⟨Z377,Z5298,Z377,Z377⟩,⟨(R Z1411 u75 75),Z6136,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2281 112),Z7410,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3318⟩,⟨⟨Z654,Z5493,Z654,Z654⟩,⟨(R u96 Z1600 96),Z6428,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2465 48),(R (R Z7640 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5707,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6755,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2840,Z3820⟩,⟨⟨Z1149,Z5848,Z1149,Z1149⟩,⟨(R u112 Z2076 112),(R (R Z7125 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3080,Z4948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4993,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u55 Z1164 55),Z5859,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u9 Z2093 9),(R Z7180 u75 75),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3101⟩,⟨⟨Z403,Z5308,Z403,Z403⟩,⟨(R u32 Z1419 32),Z6160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2303,Z7421,Z2303,Z2303⟩,Z3331⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5504,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),(R (R Z6452 u25 25) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),Z7665,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3595⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5720,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u117 Z1905 117),Z6784,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2866,Z3825⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5093,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1209 32),Z5934,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u34 Z2156 34),Z7257,(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R Z3130 u53 53)⟩,⟨⟨Z475,Z5370,Z475,Z475⟩,⟨(R u96 Z1458 96),(R Z6240 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,(R (R Z7442 u25 25) u89 89),Z2340,Z2340⟩,Z3390⟩,⟨⟨Z720,Z5558,Z720,Z720⟩,⟨(R u96 Z1654 96),(R (R Z6506 u25 25) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R (R Z7712 u25 25) u89 89),Z2647,Z2647⟩,Z3645⟩,⟨⟨Z1024,Z5750,Z1024,Z1024⟩,⟨Z1974,(R (R Z6890 u25 25) u89 89),Z1974,Z1974⟩,Z2956,Z3861⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5184,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1307,Z6026,Z1307,Z1307⟩,⟨Z2212,(R (R (R Z7309 u25 25) u75 75) u89 89),Z2212,Z2212⟩,Z3202⟩,⟨⟨Z518,Z5411,Z518,Z518⟩,⟨(R Z1518 u89 89),(R (R Z6307 u25 25) u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2385 112),Z7509,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3467⟩,⟨⟨(R Z773 u75 75),Z5597,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1796,Z6604,Z1796,Z1796⟩,(R u117 (R u113 Z2714 113) 117),Z3715⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5785,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2014,Z6959,Z2014,Z2014⟩,Z3000,Z3881⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5263,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1377,Z6080,Z1377,Z1377⟩,⟨(R u48 Z2249 48),(R Z7370 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3261 u119 119)⟩,⟨⟨Z621,Z5459,Z621,Z621⟩,⟨(R u96 Z1559 96),Z6396,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),(R (R Z7581 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3515⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5676,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1852,Z6684,Z1852,Z1852⟩,Z2775,Z3771⟩,⟨⟨Z1127,Z5815,Z1127,Z1127⟩,⟨(R u48 Z2048 48),(R (R Z7071 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3047 u115 115) u121 121),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5025,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1180,Z5865,Z1180,Z1180⟩,⟨(R Z2104 u33 33),(R (R Z7204 u25 25) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3106⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5323,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1426 32),Z6188,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2315,Z7427,Z2315,Z2315⟩,Z3339⟩,⟨⟨Z677,Z5523,Z677,Z677⟩,⟨(R u32 Z1642 32),Z6472,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R (R Z7698 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3616⟩,⟨⟨Z992,Z5728,Z992,Z992⟩,⟨(R u34 Z1929 34),(R (R Z6795 u25 25) u89 89),(R u34 Z1929 34),(R u34 Z1929 34)⟩,Z2892,Z3830⟩⟩,⟨⟨⟨Z186,Z5129,Z186,Z186⟩,⟨(R u32 Z1218 32),(R Z5968 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2169,Z7263,Z2169,Z2169⟩,(R u117 Z3145 117)⟩,⟨⟨Z498,Z5375,Z498,Z498⟩,⟨Z1481,(R (R (R Z6251 u25 25) u75 75) u89 89),Z1481,Z1481⟩,⟨Z2345,Z7456,Z2345,Z2345⟩,Z3397⟩,⟨⟨Z735,Z5565,Z735,Z735⟩,⟨(R u96 Z1658 96),(R (R Z6512 u25 25) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7717 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3658⟩,⟨⟨Z1031,Z5760,Z1031,Z1031⟩,⟨Z1978,(R (R (R Z6921 u25 25) u75 75) u89 89),Z1978,Z1978⟩,Z2965,Z3866⟩⟩,⟨⟨⟨Z289,Z5189,Z289,Z289⟩,⟨(R Z1329 u25 25),(R Z6040 u75 75),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2226,(R (R (R Z7332 u25 25) u75 75) u89 89),Z2226,Z2226⟩,Z3210⟩,⟨⟨(R u9 Z525 9),Z5416,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1523 32),Z6340,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R (R Z7516 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5623,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6624,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R u117 Z2731 117) u119 119),Z3741⟩,⟨⟨(R u117 Z1077 117),Z5794,(R u117 Z1077 117),(R u117 Z1077 117)⟩,⟨(R Z2024 u119 119),(R (R Z6983 u25 25) u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3011,Z4750⟩⟩,⟨⟨⟨Z346,Z5277,Z346,Z346⟩,⟨(R Z1383 u25 25),Z6100,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2260 48),Z7399,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z628,Z5476,Z628,Z628⟩,⟨(R u32 Z1576 32),Z6404,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R Z7586 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩,⟨⟨(R u66 Z923 66),Z5684,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R Z1865 u98 98),Z6710,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u55 Z2795 55),Z3794⟩,⟨⟨Z1142,Z5826,Z1142,Z1142⟩,⟨(R u112 Z2064 112),(R (R Z7096 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3052,Z4900⟩⟩⟩,⟨⟨⟨⟨Z159,Z5053,Z159,Z159⟩,⟨Z1195,Z5870,Z1195,Z1195⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7239 u25 25) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3112⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5353,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1440 96),(R (R Z6192 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2328,Z7432,Z2328,Z2328⟩,Z3359⟩,⟨⟨Z694,Z5543,Z694,Z694⟩,⟨(R u96 Z1646 96),Z6492,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R (R Z7703 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3620⟩,⟨⟨Z1005,Z5734,Z1005,Z1005⟩,⟨Z1934,(R (R Z6830 u25 25) u89 89),Z1934,Z1934⟩,(R u49 Z2904 49),Z3842⟩⟩,⟨⟨⟨Z261,Z5147,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5996,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2188 u98 98),(R Z7293 u75 75),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3163⟩,⟨⟨(R u66 Z502 66),Z5388,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1500,(R Z6267 u75 75),Z1500,Z1500⟩,⟨(R u48 Z2359 48),Z7478,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩,⟨⟨Z739,Z5581,Z739,Z739⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R Z6532 u25 25) u89 89),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2674,(R (R Z7722 u25 25) u89 89),Z2674,Z2674⟩,Z3668⟩,⟨⟨Z1038,Z5767,Z1038,Z1038⟩,⟨(R u55 Z1991 55),Z6934,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2985,Z3873⟩⟩,⟨⟨⟨Z293,Z5213,Z293,Z293⟩,⟨Z1353,Z6056,Z1353,Z1353⟩,⟨Z2236,(R (R (R Z7345 u25 25) u75 75) u89 89),Z2236,Z2236⟩,(R u55 Z3225 55)⟩,⟨⟨Z590,Z5429,Z590,Z590⟩,⟨(R u32 Z1533 32),Z6347,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R (R Z7521 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5643,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u34 Z1821 34),Z6644,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2750,Z3760⟩,⟨⟨Z1100,Z5801,Z1100,Z1100⟩,⟨Z2030,(R (R Z6987 u25 25) u89 89),Z2030,Z2030⟩,(R Z3020 u51 51),Z4779⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5283,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1408 u89 89),Z6120,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2274 112),Z7405,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u9 Z637 9),Z5480,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1581 32),Z6416,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R (R Z7636 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3533⟩,⟨⟨Z941,Z5702,Z941,Z941⟩,⟨Z1869,Z6742,Z1869,Z1869⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3813⟩,⟨⟨Z1146,Z5833,Z1146,Z1146⟩,⟨(R u112 Z2071 112),(R (R Z7121 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3075,Z4928⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5064,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1199 u119 119),Z5879,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u34 Z2145 34),(R (R Z7243 u25 25) u89 89),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3121⟩,⟨⟨(R u9 Z466 9),Z5363,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1450 96),Z6216,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,(R (R Z7437 u25 25) u89 89),Z2334,Z2334⟩,Z3380⟩,⟨⟨Z703,Z5554,Z703,Z703⟩,⟨(R u96 Z1650 96),(R (R Z6502 u25 25) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R Z7707 u25 25) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3639⟩,⟨⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z1959,(R (R Z6834 u25 25) u89 89),Z1959,Z1959⟩,Z2946,Z3855⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5163,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z6012,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2204,(R Z7300 u75 75),Z2204,Z2204⟩,Z3181⟩,⟨⟨(R Z508 u73 73),Z5395,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1512,(R Z6288 u75 75),Z1512,Z1512⟩,⟨(R u48 Z2364 48),Z7488,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨Z747,Z5586,Z747,Z747⟩,⟨(R (R Z1787 u3 3) u33 33),Z6584,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7730 u25 25) u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3704⟩,⟨⟨Z1042,Z5780,Z1042,Z1042⟩,⟨(R u55 Z1997 55),Z6940,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z2995 u121 121),Z3877⟩⟩,⟨⟨⟨Z309,Z5242,Z309,Z309⟩,⟨Z1359,Z6068,Z1359,Z1359⟩,⟨(R Z2240 u75 75),(R (R (R Z7350 u25 25) u75 75) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3234⟩,⟨⟨(R Z616 u75 75),Z5445,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1548 96),Z6372,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),Z7547,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3509⟩,⟨⟨Z883,Z5668,Z883,Z883⟩,⟨Z1837,Z6664,Z1837,Z1837⟩,(R (R Z2757 u50 50) u53 53),Z3764⟩,⟨⟨Z1114,Z5811,Z1114,Z1114⟩,⟨(R u48 Z2041 48),Z7017,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3031,Z4829⟩⟩,⟨⟨⟨Z378,Z5303,Z378,Z378⟩,⟨(R (R Z1412 u75 75) u89 89),Z6140,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2285 112),Z7411,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3320⟩,⟨⟨Z660,Z5499,Z660,Z660⟩,⟨(R u96 Z1601 96),Z6432,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),(R (R Z7641 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3569⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5712,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6763,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u55 Z2841 55),Z3821⟩,⟨⟨(R u55 Z1152 55),Z5849,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2083,(R (R Z7126 u25 25) u89 89),Z2083,Z2083⟩,Z3081,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5001,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u55 Z1167 55),Z5862,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u9 Z2096 9),(R Z7181 u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3103⟩,⟨⟨Z404,Z5309,Z404,Z404⟩,⟨(R u32 Z1420 32),Z6164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2309,Z7422,Z2309,Z2309⟩,Z3333⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5505,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z6460,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),Z7666,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨Z989,Z5721,Z989,Z989⟩,⟨(R (R Z1919 u69 69) u97 97),Z6786,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2879,Z3827⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5098,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1212 32),Z5956,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2159,Z7259,Z2159,Z2159⟩,(R Z3131 u53 53)⟩,⟨⟨Z478,Z5371,Z478,Z478⟩,⟨Z1466,(R Z6248 u75 75),Z1466,Z1466⟩,⟨Z2342,(R (R Z7443 u25 25) u89 89),Z2342,Z2342⟩,Z3393⟩,⟨⟨Z721,Z5562,Z721,Z721⟩,⟨(R u96 Z1655 96),(R (R Z6507 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,(R (R Z7713 u25 25) u89 89),Z2648,Z2648⟩,Z3649⟩,⟨⟨Z1025,Z5751,Z1025,Z1025⟩,⟨(R Z1975 u98 98),(R (R Z6906 u25 25) u89 89),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2958,Z3862⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5185,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1322,Z6028,Z1322,Z1322⟩,⟨Z2217,(R Z7313 u75 75),Z2217,Z2217⟩,Z3206⟩,⟨⟨Z519,Z5413,Z519,Z519⟩,⟨(R u32 Z1520 32),(R (R Z6308 u25 25) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩,⟨⟨Z774,Z5603,Z774,Z774⟩,⟨(R (R Z1812 u97 97) u115 115),Z6608,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u117 (R u113 Z2724 113) 117),Z3722⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5787,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2016,(R (R Z6960 u25 25) u89 89),Z2016,Z2016⟩,Z3005,Z3885⟩⟩,⟨⟨⟨Z334,Z5266,Z334,Z334⟩,⟨Z1378,Z6084,Z1378,Z1378⟩,⟨(R u48 Z2254 48),(R Z7371 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3262 u119 119)⟩,⟨⟨Z622,Z5464,Z622,Z622⟩,⟨(R u96 Z1561 96),Z6398,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R (R Z7582 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3517⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5678,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1853,Z6688,Z1853,Z1853⟩,Z2776,Z3773⟩,⟨⟨Z1128,Z5816,Z1128,Z1128⟩,⟨(R u48 Z2050 48),(R (R Z7084 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3048 u121 121),Z4874⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z5027,(R (R u66 Z87 66) u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨Z1185,Z5866,Z1185,Z1185⟩,⟨Z2110,(R (R Z7216 u25 25) u89 89),Z2110,Z2110⟩,Z3108⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5330,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1430 32),(R (R Z6189 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,Z7428,Z2318,Z2318⟩,Z3351⟩,⟨⟨Z678,Z5526,Z678,Z678⟩,⟨(R u96 Z1643 96),Z6476,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3617⟩,⟨⟨Z993,Z5729,Z993,Z993⟩,⟨(R u34 Z1930 34),(R (R Z6807 u25 25) u89 89),(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R u49 Z2895 49),Z3831⟩⟩,⟨⟨⟨Z187,Z5137,Z187,Z187⟩,⟨(R u32 Z1219 32),Z5984,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2172,Z7264,Z2172,Z2172⟩,(R u117 Z3151 117)⟩,⟨⟨(R u66 Z499 66),Z5377,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1482,(R (R (R Z6252 u25 25) u75 75) u89 89),Z1482,Z1482⟩,⟨(R u48 Z2350 48),Z7460,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z736,Z5574,Z736,Z736⟩,⟨(R u34 Z1723 34),(R (R Z6516 u25 25) u89 89),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2671,(R (R Z7718 u25 25) u89 89),Z2671,Z2671⟩,Z3661⟩,⟨⟨Z1035,Z5764,Z1035,Z1035⟩,⟨Z1988,(R Z6924 u75 75),Z1988,Z1988⟩,(R Z2970 u50 50),Z3868⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5192,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R Z1330 u25 25),Z6042,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2227,(R Z7335 u75 75),Z2227,Z2227⟩,Z3211⟩,⟨⟨(R u9 Z528 9),Z5417,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1530 32),Z6341,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R (R Z7517 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5624,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6628,Z1818,Z1818⟩,Z2734,Z3756⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5798,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2025,(R (R Z6984 u25 25) u89 89),Z2025,Z2025⟩,Z3012,Z4751⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5279,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1395,Z6104,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R (R Z7400 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 Z630 9),Z5477,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1577 32),(R (R Z6405 u25 25) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),(R (R Z7587 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3525⟩,⟨⟨(R u66 Z926 66),Z5686,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R Z1866 u98 98),Z6712,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u55 Z2796 55),Z3799⟩,⟨⟨Z1143,Z5827,Z1143,Z1143⟩,⟨(R u112 Z2065 112),(R (R Z7107 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3054,Z4903⟩⟩⟩,⟨⟨⟨⟨Z160,Z5056,Z160,Z160⟩,⟨(R Z1196 u119 119),Z5871,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7240 u25 25) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3115⟩,⟨⟨Z459,Z5359,Z459,Z459⟩,⟨(R u96 Z1444 96),Z6204,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2330,Z7433,Z2330,Z2330⟩,Z3372⟩,⟨⟨Z695,Z5547,Z695,Z695⟩,⟨(R u96 Z1647 96),(R (R Z6497 u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),(R (R Z7704 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3632⟩,⟨⟨Z1014,Z5739,Z1014,Z1014⟩,⟨(R u34 Z1943 34),(R (R Z6831 u25 25) u89 89),(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u49 Z2907 49),Z3847⟩⟩,⟨⟨⟨Z262,Z5158,Z262,Z262⟩,⟨(R u96 Z1235 96),Z6000,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,(R Z7294 u75 75),Z2189,Z2189⟩,Z3166⟩,⟨⟨(R u66 Z503 66),Z5389,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1502,(R Z6268 u75 75),Z1502,Z1502⟩,⟨(R u48 Z2360 48),Z7481,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨Z740,Z5582,Z740,Z740⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6572,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7724 u25 25) u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3670⟩,⟨⟨Z1039,Z5770,Z1039,Z1039⟩,⟨Z1992,(R (R Z6935 u25 25) u89 89),Z1992,Z1992⟩,Z2988,Z3874⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5217,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1354 u89 89),(R (R Z6057 u25 25) u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2237 u75 75),(R (R (R Z7346 u25 25) u75 75) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u55 Z3226 55)⟩,⟨⟨Z591,Z5430,Z591,Z591⟩,⟨(R u32 Z1534 32),Z6352,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),Z7531,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5649,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1822 34),Z6648,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2754,Z3761⟩,⟨⟨Z1101,Z5805,Z1101,Z1101⟩,⟨(R u48 Z2032 48),(R (R Z6989 u25 25) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3021 u51 51),Z4795⟩⟩,⟨⟨⟨Z353,Z5287,Z353,Z353⟩,⟨(R (R Z1409 u75 75) u89 89),Z6124,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),Z7406,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z647,Z5484,Z647,Z647⟩,⟨(R u32 Z1582 32),Z6420,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),(R (R Z7637 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3563⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5704,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1870 u98 98),(R Z6748 u75 75),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3816⟩,⟨⟨Z1147,Z5836,Z1147,Z1147⟩,⟨(R u112 Z2073 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3077,Z4932⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5068,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1200 u119 119),Z5906,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u34 Z2150 34),(R (R Z7245 u25 25) u89 89),(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z3124⟩,⟨⟨(R u9 Z469 9),Z5365,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1452 96),Z6224,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2336,(R (R Z7438 u25 25) u89 89),Z2336,Z2336⟩,Z3384⟩,⟨⟨Z704,Z5555,Z704,Z704⟩,⟨(R u96 Z1651 96),(R (R Z6503 u25 25) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R (R Z7709 u25 25) u89 89),Z2628,Z2628⟩,Z3641⟩,⟨⟨Z1018,Z5746,Z1018,Z1018⟩,⟨(R Z1971 u98 98),(R (R Z6836 u25 25) u89 89),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2947,Z3858⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5164,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z6020,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2205,(R Z7301 u75 75),Z2205,Z2205⟩,Z3182⟩,⟨⟨(R u9 Z513 9),Z5408,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R Z1514 u89 89),(R Z6292 u75 75),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨Z748,Z5589,Z748,Z748⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6592,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2680 u114 114),(R (R Z7731 u25 25) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3708⟩,⟨⟨Z1044,Z5781,Z1044,Z1044⟩,⟨Z2004,Z6941,Z2004,Z2004⟩,(R (R Z2996 u114 114) u121 121),Z3878⟩⟩,⟨⟨⟨Z310,Z5249,Z310,Z310⟩,⟨Z1360,Z6072,Z1360,Z1360⟩,⟨(R Z2241 u75 75),(R (R (R Z7351 u25 25) u75 75) u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3258 u119 119)⟩,⟨⟨Z617,Z5450,Z617,Z617⟩,⟨(R u96 Z1556 96),Z6380,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R (R Z7567 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3510⟩,⟨⟨Z894,Z5669,Z894,Z894⟩,⟨Z1843,Z6668,Z1843,Z1843⟩,(R (R Z2759 u50 50) u53 53),Z3765⟩,⟨⟨Z1119,Z5812,Z1119,Z1119⟩,⟨(R u48 Z2044 48),(R (R Z7042 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3032,Z4848⟩⟩,⟨⟨⟨Z379,Z5304,Z379,Z379⟩,⟨Z1413,Z6144,Z1413,Z1413⟩,⟨(R u112 Z2287 112),(R (R Z7412 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3322⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5501,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6444,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),(R (R Z7642 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3579⟩,⟨⟨Z967,Z5713,Z967,Z967⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z6768 u25 25) u75 75) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u55 Z2843 55),Z3822⟩,⟨⟨Z1159,Z5852,Z1159,Z1159⟩,⟨(R u9 Z2087 9),(R (R Z7127 u25 25) u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3086,Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5007,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u55 Z1168 55),Z5863,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u9 Z2099 9),(R (R Z7191 u25 25) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3104⟩,⟨⟨Z405,Z5312,Z405,Z405⟩,⟨(R u32 Z1424 32),(R Z6172 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2312,(R (R Z7423 u25 25) u89 89),Z2312,Z2312⟩,Z3335⟩,⟨⟨Z671,Z5506,Z671,Z671⟩,⟨(R u96 Z1608 96),Z6464,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),Z7668,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3614⟩,⟨⟨Z990,Z5723,Z990,Z990⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,(R Z2888 u119 119),Z3828⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5118,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1215 32),Z5960,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2165,Z7260,Z2165,Z2165⟩,(R u117 Z3133 117)⟩,⟨⟨(R u66 Z496 66),Z5372,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1474,(R (R (R Z6249 u25 25) u75 75) u89 89),Z1474,Z1474⟩,⟨Z2343,Z7454,Z2343,Z2343⟩,Z3394⟩,⟨⟨Z723,Z5563,Z723,Z723⟩,⟨(R u96 Z1656 96),(R (R Z6508 u25 25) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7715 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3651⟩,⟨⟨Z1028,Z5757,Z1028,Z1028⟩,⟨(R Z1976 u98 98),Z6908,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2959,Z3863⟩⟩,⟨⟨⟨Z287,Z5186,Z287,Z287⟩,⟨Z1325,Z6032,Z1325,Z1325⟩,⟨Z2218,(R (R (R Z7321 u25 25) u75 75) u89 89),Z2218,Z2218⟩,Z3207⟩,⟨⟨Z522,Z5414,Z522,Z522⟩,⟨(R u32 Z1521 32),Z6320,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R (R Z7514 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩,⟨⟨(R Z775 u75 75),Z5618,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6612,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u117 (R u113 Z2725 113) 117),Z3724⟩,⟨⟨Z1070,Z5788,Z1070,Z1070⟩,⟨Z2018,(R (R Z6971 u25 25) u89 89),Z2018,Z2018⟩,Z3006,Z3886⟩⟩,⟨⟨⟨Z335,Z5267,Z335,Z335⟩,⟨Z1379,Z6092,Z1379,Z1379⟩,⟨(R u48 Z2255 48),(R Z7372 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3264⟩,⟨⟨(R u9 Z624 9),Z5473,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1573 32),Z6400,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R (R Z7583 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3519⟩,⟨⟨Z920,Z5679,Z920,Z920⟩,⟨Z1854,Z6704,Z1854,Z1854⟩,Z2780,Z3774⟩,⟨⟨Z1129,Z5823,Z1129,Z1129⟩,⟨(R u112 Z2058 112),Z7093,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3049 u115 115) u121 121),Z4875⟩⟩⟩,⟨⟨⟨⟨Z141,Z5028,Z141,Z141⟩,⟨Z1186,Z5867,Z1186,Z1186⟩,⟨(R (R Z2130 u97 97) u121 121),Z7226,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3109⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5336,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1431 32),(R (R Z6190 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2326,Z7429,Z2326,Z2326⟩,Z3352⟩,⟨⟨Z679,Z5529,Z679,Z679⟩,⟨(R u96 Z1644 96),Z6484,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),(R (R Z7700 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3618⟩,⟨⟨Z997,Z5731,Z997,Z997⟩,⟨(R u34 Z1931 34),(R (R Z6818 u25 25) u89 89),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u49 Z2898 49),Z3832⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5143,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),(R (R Z5985 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2183 u98 98),Z7265,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3154 u121 121)⟩,⟨⟨(R u66 Z500 66),Z5381,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1486,(R Z6260 u75 75),Z1486,Z1486⟩,⟨(R u48 Z2351 48),Z7472,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩,⟨⟨Z737,Z5576,Z737,Z737⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R Z6524 u25 25) u89 89),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2672,(R (R Z7720 u25 25) u89 89),Z2672,Z2672⟩,Z3663⟩,⟨⟨Z1036,Z5765,Z1036,Z1036⟩,⟨(R u55 Z1989 55),(R Z6927 u75 75),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z2971 u50 50),Z3869⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5203,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1333,Z6048,Z1333,Z1333⟩,⟨Z2229,(R Z7336 u75 75),Z2229,Z2229⟩,(R u55 Z3222 55)⟩,⟨⟨Z567,Z5423,Z567,Z567⟩,⟨(R u32 Z1531 32),Z6343,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R (R Z7519 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5625,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1819 34),Z6632,(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2748,Z3758⟩,⟨⟨Z1095,Z5799,Z1095,Z1095⟩,⟨(R Z2027 u119 119),(R (R Z6985 u25 25) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3015,Z4769⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5280,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1404,(R Z6108 u75 75),Z1404,Z1404⟩,⟨(R u112 Z2269 112),Z7402,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 Z631 9),Z5478,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1578 32),(R (R Z6407 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),(R (R Z7634 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3528⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5692,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1867 u98 98),(R (R Z6720 u25 25) u89 89),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u55 Z2797 55),Z3810⟩,⟨⟨Z1144,Z5828,Z1144,Z1144⟩,⟨(R u112 Z2067 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3055,Z4912⟩⟩⟩,⟨⟨⟨⟨Z161,Z5058,Z161,Z161⟩,⟨(R Z1197 u119 119),Z5872,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2136,(R (R Z7241 u25 25) u89 89),Z2136,Z2136⟩,Z3117⟩,⟨⟨(R u9 Z460 9),Z5360,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1445 96),Z6208,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2332,(R (R Z7435 u25 25) u89 89),Z2332,Z2332⟩,Z3375⟩,⟨⟨Z697,Z5548,Z697,Z697⟩,⟨(R u96 Z1648 96),(R (R Z6499 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R (R Z7705 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3633⟩,⟨⟨Z1015,Z5743,Z1015,Z1015⟩,⟨Z1948,(R (R Z6832 u25 25) u89 89),Z1948,Z1948⟩,(R u49 Z2910 49),Z3852⟩⟩,⟨⟨⟨Z263,Z5160,Z263,Z263⟩,⟨(R u96 Z1236 96),Z6004,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2199,(R Z7295 u75 75),Z2199,Z2199⟩,Z3167⟩,⟨⟨Z504,Z5393,Z504,Z504⟩,⟨Z1506,(R Z6272 u75 75),Z1506,Z1506⟩,⟨(R u48 Z2361 48),Z7482,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨Z742,Z5583,Z742,Z742⟩,⟨Z1765,Z6576,Z1765,Z1765⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7725 u25 25) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3677⟩,⟨⟨Z1040,Z5771,Z1040,Z1040⟩,⟨(R u55 Z1993 55),Z6937,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z2993 u114 114) u121 121),Z3875⟩⟩,⟨⟨⟨Z300,Z5226,Z300,Z300⟩,⟨(R Z1355 u89 89),(R (R Z6058 u25 25) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2238 u75 75),(R (R (R Z7347 u25 25) u75 75) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u55 Z3228 55)⟩,⟨⟨(R Z613 u75 75),Z5434,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1535 32),Z6356,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),Z7532,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5652,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z6652,Z1828,Z1828⟩,(R (R Z2755 u50 50) u53 53),Z3762⟩,⟨⟨Z1102,Z5807,Z1102,Z1102⟩,⟨(R u48 Z2035 48),(R (R Z6990 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3023 u51 51),Z4804⟩⟩,⟨⟨⟨Z354,Z5293,Z354,Z354⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z6126 u25 25) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2279 112),Z7409,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z648,Z5487,Z648,Z648⟩,⟨(R u96 Z1599 96),Z6424,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),(R (R Z7638 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3564⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5706,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,(R (R Z6753 u25 25) u89 89),Z1871,Z1871⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3817⟩,⟨⟨Z1148,Z5837,Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R (R Z7123 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3078,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z5072,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1203 32),Z5922,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u34 Z2153 34),(R (R Z7246 u25 25) u89 89),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R Z3126 u53 53)⟩,⟨⟨Z471,Z5368,Z471,Z471⟩,⟨(R u96 Z1456 96),Z6228,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2338,(R (R Z7439 u25 25) u89 89),Z2338,Z2338⟩,Z3385⟩,⟨⟨Z705,Z5556,Z705,Z705⟩,⟨(R u96 Z1652 96),(R (R Z6504 u25 25) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R (R Z7710 u25 25) u89 89),Z2645,Z2645⟩,Z3642⟩,⟨⟨Z1019,Z5747,Z1019,Z1019⟩,⟨(R Z1972 u98 98),(R (R Z6837 u25 25) u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2950,Z3859⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5177,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z6022,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2208,(R Z7304 u75 75),Z2208,Z2208⟩,Z3184⟩,⟨⟨(R u9 Z515 9),Z5409,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1516,(R (R Z6305 u25 25) u89 89),Z1516,Z1516⟩,⟨(R u112 Z2376 112),(R (R Z7501 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3458⟩,⟨⟨Z764,Z5594,Z764,Z764⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6596,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u117 (R u113 Z2712 113) 117),(R (R Z7732 u25 25) u89 89),(R u117 (R u113 Z2712 113) 117),(R u117 (R u113 Z2712 113) 117)⟩,Z3710⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5782,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2007,(R (R Z6948 u25 25) u89 89),Z2007,Z2007⟩,(R (R Z2997 u114 114) u121 121),Z3879⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5253,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1368,Z6074,Z1368,Z1368⟩,⟨(R u48 Z2243 48),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3259 u119 119)⟩,⟨⟨Z618,Z5453,Z618,Z618⟩,⟨(R u96 Z1557 96),Z6384,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R (R Z7579 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5671,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1850,Z6672,Z1850,Z1850⟩,(R u117 Z2764 117),Z3767⟩,⟨⟨Z1121,Z5813,Z1121,Z1121⟩,⟨(R u48 Z2045 48),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3035,Z4854⟩⟩,⟨⟨⟨Z380,Z5305,Z380,Z380⟩,⟨(R u32 Z1414 32),Z6148,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,Z7416,Z2295,Z2295⟩,Z3326⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5502,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z6448,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),Z7661,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3589⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5715,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6781,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u55 Z2844 55),Z3823⟩,⟨⟨Z1160,Z5853,Z1160,Z1160⟩,⟨Z2089,(R Z7173 u75 75),Z2089,Z2089⟩,Z3093,Z4970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27817 ok27817)
