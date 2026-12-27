import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s39187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 31339638579237) (lf 1117024659922944112) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 141296773939214) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007367613317292) (lf 7748542316153569624078) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7674638256168252850312) (lf 963877532842246168) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 7822338313941447966760) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 141300800765990) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 8560235088593331830806) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191210140627843072142) (lf 927833893154439208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 9371873826633658515502) (lf 17114325167) (lf 17114325167)) (node (lf 16846119123) (lf 1157562558757945448) (lf 16846119123) (lf 16846119123)) (node (lf 140204578857179) (lf 9076870031144286797860) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 7315267629) (lf 1116992774085738550) (lf 7315267629) (lf 7315267629)) (node (lf 1044953874766045382) (lf 8855355999663247949896) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1876163) (lf 7748542312855034740744) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 9224434984231558283314) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443154611) (lf 6862999526919656341528) (lf 16443154611) (lf 16443154611)) (node (lf 5436448785) (lf 1157562552718147598) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788145326) (lf 8781713106670514438158) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118208171548823) (lf 100066497314844) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341811) (lf 8855220876281263800364) (lf 4228341811) (lf 4228341811)) (node (lf 122609976533143) (lf 1157536166854606898) (lf 122609976533143) (lf 122609976533143)) (node (lf 69277286588502) (lf 9224480004834669281302) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 28590255439909) (lf 900814494413422636) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105533) (lf 9297996781644673400884) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 7305550239107557474312) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 1071965570347876390) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4228243495) (lf 918844288233209928) (lf 4228243495) (lf 4228243495)) (node (lf 129207314784459) (lf 9372026963314640552008) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642313) (lf 9076870015751124008968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 9076743949046417866822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 65425170161715) (lf 9372080980121890029592) (lf 65425170161715) (lf 65425170161715)) (node (lf 50033618231379) (lf 90162503909409) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191877809) (lf 801723200399786006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280507017) (lf 138549404860444) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 7896125292435443646508) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 1157555959406379078) (lf 5973385241) (lf 5973385241)) (node (lf 66528440295513) (lf 8781451909986754379812) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 26940786663461) (lf 927837191689322542) (lf 26940786663461) (lf 26940786663461)) (node (lf 5637734404) (lf 7896134305132256542774) (lf 5637734404) (lf 5637734404)) (node (lf 14967070935) (lf 9224047651573859532808) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634616894) (lf 1108016358136594470) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288719401) (lf 1144026466477916236) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629963) (lf 9298239993616737894484) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080992018976014504) (lf 7748371179367729233934) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440961) (lf 9076843030437243453514) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113261375897743) (lf 734173610880778264) (lf 113261375897743) (lf 113261375897743)) (node (lf 855785096552530070) (lf 7527082322370501181480) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 7852499029) (lf 1071946878649925665) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 9076599807470062682134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1279072875734892573) (lf 963859941058854942) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228341791) (lf 7600878309163263246382) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 1157562556744679498) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 9002920925262728740900) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 828759099802157192) (lf 963869287243235380) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7047028807) (lf 9371864826031473524794) (lf 7047028807) (lf 7047028807)) (node (lf 1827037) (lf 1107960283042988040) (lf 1827037) (lf 1827037)) (node (lf 1056895) (lf 9002920932959310135346) (lf 1056895) (lf 1056895))) (node (node (lf 11879653521) (lf 1135023665269669972) (lf 11879653521) (lf 11879653521)) (node (lf 61028197523471) (lf 141303082745889) (lf 61028197523471) (lf 61028197523471)) (node (lf 68177238007852) (lf 1125977980355788814) (lf 68177238007852) (lf 68177238007852)) (node (lf 3359063) (lf 9076897090125446414440) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (node (lf 64324987412517) (lf 1144046259834699888) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 909805195020738574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 9002920913168100835342) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14228553880) (lf 1134996726496591896) (lf 14228553880) (lf 14228553880)) (node (lf 16711622839) (lf 8855364989270316662824) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 141302814277670) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 9076743922658138800150) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 270361) (lf 963877533915988008) (lf 270361) (lf 270361)) (node (lf 499769) (lf 9371909855430677545006) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 1157562559026380908) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501002938) (lf 891810587452260390) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 11879686309) (lf 900822190994817082) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 9371873840927309676616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 9002920909869565952008) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 9224471013028577312818) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109962438246537) (lf 3473791) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685058213) (lf 7896017195049270280216) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 1157522970835828758) (lf 14027448525) (lf 14027448525)) (node (lf 62129722695761) (lf 9076897040647423164430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117658348617879) (lf 109964249595932) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107379) (lf 7896017206044386557996) (lf 12685107379) (lf 12685107379)) (node (lf 8191327264458147414166) (lf 1157555958064201778) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69277219209270) (lf 945846087204519972) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 99517413531813) (lf 963877534184423468) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 9371864822732938641460) (lf 1450145) (lf 1450145)) (node (lf 1135028616763703500) (lf 8781289765007005958152) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139104664527069) (lf 1071967769371164710) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7449468943) (lf 963880284506996808) (lf 7449468943) (lf 7449468943)) (node (lf 1053962173398212802) (lf 9298113888429124780108) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 65978214719560) (lf 675618011981463566) (lf 65978214719560) (lf 65978214719560)) (node (lf 3359023) (lf 9076843028238220197958) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43432789794827) (lf 927848735286345744) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638307581975) (lf 1135023662652096540) (lf 34638307581975) (lf 34638307581975)) (node (lf 6040502355) (lf 801730902282879012) (lf 6040502355) (lf 6040502355)) (node (lf 9445818464106941382832) (lf 1044917583901671446) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14564139161) (lf 756694358199435294) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1157560357452955718) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 7453376408669798318116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31338833174537) (lf 963877534318641198) (lf 31338833174537) (lf 31338833174537)) (node (lf 47284235075655) (lf 9298239977124063477814) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 7453223270889304653832) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889951) (lf 7453376416366379712562) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3288702993) (lf 963883583041880142) (lf 3288702993) (lf 3288702993)) (node (lf 15906611405) (lf 9371927891819419615318) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 9002749776382260445198) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 9076897073632771997770) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10035389090458612408334) (lf 783715955561054232) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1107989974287310998) (lf 7379517376979811090472) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16443416787) (lf 1107975676205760545) (lf 16443416787) (lf 16443416787)) (node (lf 66528305913909) (lf 8560181045397803286550) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613844549654) (lf 1116982328389730334) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341879) (lf 7600896323561772761134) (lf 8523341879) (lf 8523341879)) (node (lf 12765696389844770185298) (lf 1071972167417741345) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827377979483) (lf 8707809048879858073636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1044936280432255112) (lf 1135006073083625524) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5436416009) (lf 9371873833230728282170) (lf 5436416009) (lf 5436416009)) (node (lf 1826977) (lf 7748434226463977652232) (lf 1826977) (lf 1826977)) (node (lf 2105599) (lf 8707809056576439468082) (lf 2105599) (lf 2105599))) (node (node (lf 1466419) (lf 981902379597906006) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 909815644542287880) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 8560090969007209201678) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391835) (lf 9076897093423981297774) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363716799950966136868) (lf 1144052854756982908) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092016033906830) (lf 945833992576573454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69276682272814) (lf 8707809036785230168078) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 30238650343447) (lf 107212987154460) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 8855392010868080934952) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 130849265991713) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150688575524852891828) (lf 9076843001849941131286) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1319057) (lf 1134999476013858856) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 9150666020136072118318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 1108019656671526945) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 1062947375842476070) (lf 2072701) (lf 2072701))) (node (node (lf 130304812884133) (lf 963872585778118714) (lf 130304812884133) (lf 130304812884133)) (node (lf 50032947060747) (lf 9371900862525073948744) (lf 50032947060747) (lf 50032947060747)) (node (lf 1089999767986520226) (lf 8781596009781667708936) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3391773) (lf 8707773038774536716358) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033287691) (lf 89619861569552) (lf 5033287691) (lf 5033287691)) (node (lf 9002857885867424759972) (lf 8043600154838469885976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 945838393777602582) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 6567779563046216957974) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10330573015638421454856) (lf 116559171977244) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 138001528610995) (lf 7379535393577343860780) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798001593970114710) (lf 1157562555134066738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1098968476816818212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682362613922) (lf 1135001675037114412) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663171) (lf 7527109351664846848054) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 675614713446580232) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513899808129212) (lf 1108000964973576230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241755211) (lf 9298276018015710412876) (lf 6241755211) (lf 6241755211)) (node (lf 136905372803301) (lf 7748308128972945932302) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 9076870049835984470086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 96217938927759) (lf 981874338628845584) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 8855355976573503766558) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089990970819895490) (lf 1157533966891794468) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16443662547) (lf 1107967979624382486) (lf 16443662547) (lf 16443662547))) (node (node (lf 1523870) (lf 819744752982736926) (lf 1523870) (lf 1523870)) (node (lf 12685107373) (lf 9150548925446248644652) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1044946175029739594) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554745) (lf 8781541981979301953572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 89464347826477860678582280) (lf 1135002774548742190) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211393167559) (lf 8855337977568157040698) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 8781388844198808289288) (lf 14966972575) (lf 14966972575)) (node (lf 140204578693311) (lf 8781541989675883348018) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7583703057) (lf 1117005970372755534) (lf 7583703057) (lf 7583703057)) (node (lf 61028331806795) (lf 9298239996915272777818) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250187) (lf 891790796242862094) (lf 16846250187) (lf 16846250187)) (node (lf 3457357) (lf 8781713144053909782610) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11879456911) (lf 837759151089598488) (lf 11879456911) (lf 11879456911)) (node (lf 3825655849) (lf 9297996775047603634216) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 97859890626593) (lf 1761367) (lf 1761367)) (node (lf 65978550091828) (lf 9076689879462610255894) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 12819095703) (lf 783718705078321192) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 9371783754641110941742) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 1108000964973576225) (lf 14832853195) (lf 14832853195)) (node (lf 68177976049722) (lf 9224317882944665042980) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3959791627) (lf 918834390481076278) (lf 3959791627) (lf 3959791627)) (node (lf 99135754527527676485877768) (lf 9371909862027747311674) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 9076599799773481287688) (lf 1810593) (lf 1810593)) (node (lf 3416479) (lf 9224317890641246437426) (lf 3416479) (lf 3416479))) (node (node (lf 3892740147) (lf 1135024764781297750) (lf 3892740147) (lf 3892740147)) (node (lf 131405666967695) (lf 1044909887320236040) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 9224173755661961019406) (lf 132507057627309) (lf 132507057627309)) (lf 3440993)))) (node (node (node (node (lf 324281164477046788) (lf 3416479) (lf 324281164477046788) (lf 324281164477046788)) (node (lf 12685058227) (lf 7895963151853741735960) (lf 12685058227) (lf 12685058227)) (node (lf 7583965263) (lf 1071934785297694734) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 9224317870850037137422) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29688827412503) (lf 107213926793244) (lf 29688827412503) (lf 29688827412503)) (node (lf 1531963) (lf 9371927866530652176424) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 135247849373729) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 9076870023447705403414) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 878297596391964716) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 6863008549512073887796) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 5534662808028219293704) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 909835981346619430) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1433647) (lf 1116994973108994106) (lf 1433647) (lf 1433647)) (node (lf 49483124137994) (lf 9371909869724328706120) (lf 49483124137994) (lf 49483124137994)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 8560235114981610897478) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1671312) (lf 774708755769425936) (lf 1671312) (lf 1671312)) (node (lf 31339772698647) (lf 7822320290746845429784) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 1107967979624341526) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107217) (lf 8560027923010472411158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893321) (lf 119857706909724) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 7896107278036934131756) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 1044943972181000225) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371592886) (lf 7453286336677250744356) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 3087335463) (lf 819750800632234030) (lf 3087335463) (lf 3087335463)) (node (lf 5704851461) (lf 7896107283534492270646) (lf 5704851461) (lf 5704851461)) (node (lf 6376054815) (lf 7748308125674411048968) (lf 6376054815) (lf 6376054815)) (node (lf 69827243728991) (lf 1108013059601661990) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1071961176731410574) (lf 963882483530252364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315628109) (lf 9371927887421373104206) (lf 7315628109) (lf 7315628109)) (node (lf 132506789159081) (lf 738668406764765198) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440955) (lf 8781596046065551425610) (lf 3440955) (lf 3440955)))) (node (node (node (lf 95668115996815) (lf 1135014318145765392) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015642841239) (lf 8043564134837543878696) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327403610195) (lf 1157540563961659428) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 7748434234160559046678) (lf 16577880243) (lf 16577880243))) (node (node (lf 14631256222) (lf 918823944785068062) (lf 14631256222) (lf 14631256222)) (node (lf 16980091053) (lf 9298276000423524368428) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 1157559258209747018) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238745) (lf 7748542328248197529636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128105521160357) (lf 900818892459933748) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661570228418) (lf 7896125300132025040954) (lf 117661570228418) (lf 117661570228418)) (node (lf 778329) (lf 909801896485896200) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 7748542335944778924082) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 16174686383) (lf 1144027568137027662) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 9372063014101892137072) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1062927584633077774) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457359) (lf 8781713156148537688168) (lf 3457359) (lf 3457359)))) (node (node (node (lf 114910844559503) (lf 927831143637172248) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 7896107275837910876200) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 108860308766758) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028069) (lf 8781559988681230073878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14966841503) (lf 837761900606865448) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 9371846805035894243374) (lf 12819292335) (lf 12819292335)) (node (lf 14967070923) (lf 1157555961688080488) (lf 14967070923) (lf 14967070923)) (node (lf 140204713140411) (lf 8781713118765142343716) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3892674570) (lf 963870386754863158) (lf 3892674570) (lf 3892674570)) (node (lf 119310502125705) (lf 9150666026733141884986) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 8560181037701221892104) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 9076843017243103920178) (lf 3547567) (lf 3547567))) (node (node (lf 1089971177462849698) (lf 1080983768276009050) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131406606491851) (lf 738668412871671822) (lf 131406606491851) (lf 131406606491851)) (node (lf 9298240007368016167084) (lf 8707754993589701623822) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539297))))) (node (node (node (node (node (lf 81924) (lf 3482023) (lf 81924) (lf 81924)) (node (lf 64325255864371) (lf 1135039058432458864) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405532684431) (lf 891790796242821134) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 8560199055398266290190) (lf 1957999) (lf 1957999))) (node (node (lf 14295670937) (lf 981874339165716504) (lf 14295670937) (lf 14295670937)) (node (lf 12416639157) (lf 7896125290236420390952) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 141301337702438) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 8707809041183276679190) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1318945) (lf 927848736896958504) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9150539919346505515054) (lf 17114325151) (lf 17114325151)) (node (lf 16846119115) (lf 1157555961956515948) (lf 16846119115) (lf 16846119115)) (node (lf 140204578660539) (lf 9076897052742051069988) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 4094009381) (lf 1135007172595253302) (lf 4094009381) (lf 4094009381)) (node (lf 972891882211819656) (lf 9298077857433082495048) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1876131) (lf 8560199052099731406856) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 9003083062545895768114) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622757) (lf 7379508360984463310872) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 82465922490390) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696787118) (lf 9076861011850404134926) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 118209782161559) (lf 107214597963804) (lf 118209782161559) (lf 118209782161559)) (node (lf 8254906427) (lf 9297942734051098345516) (lf 8254906427) (lf 8254906427)) (node (lf 135804653068439) (lf 1157540564901183538) (lf 135804653068439) (lf 135804653068439)) (node (lf 69277286588470) (lf 801730896981180452) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 24191940468740) (lf 918828892922937388) (lf 24191940468740) (lf 24191940468740)) (node (lf 1515697) (lf 7896107282434980642868) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 7453124191697502322696) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245789) (lf 1098987168514752550) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154436111) (lf 927851485340483656) (lf 3154436111) (lf 3154436111)) (node (lf 129207314800843) (lf 9298276015816687157320) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 9076897037348888281096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 9224317901636362715206) (lf 3522847) (lf 3522847)))) (node (node (node (lf 25840603766799) (lf 900809545336029200) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 954875276826345500) (lf 30239992635415) (lf 30239992635415)) (node (lf 49483795300435) (lf 90168610832420) (lf 49483795300435) (lf 49483795300435)) (node (lf 132507057856689) (lf 891795194289373206) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428007063) (lf 138551552344092) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 8043699245025388494892) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 1157559257941311558) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 9002812838871671652388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 22542605918217) (lf 927848737299611694) (lf 22542605918217) (lf 22542605918217)) (node (lf 5637767172) (lf 9150512902146787754038) (lf 5637767172) (lf 5637767172)) (node (lf 14967070927) (lf 738665108229881864) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186097745982) (lf 1126030756914511910) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3288719377) (lf 1144026468625399884) (lf 3288719377) (lf 3288719377)) (node (lf 14832738507) (lf 9298276022413756923988) (lf 14832738507) (lf 14832738507)) (node (lf 1117020815994978472) (lf 8560027918612425900046) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473729) (lf 8781713139655863271498) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187857) (lf 756694357796782104) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311026) (lf 8043591156435308150824) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12544308438262711230546) (lf 1071946882073083940) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 9224173760060007530518) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 963877533244899358) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 7896026214343152943150) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 1044950569250865185) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302006923448) (lf 9076707901557701165092) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1044936280432255140) (lf 981883685752750132) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 4899528713) (lf 8043708259921224646714) (lf 4899528713) (lf 4899528713)) (node (lf 1827033) (lf 1125974681820905480) (lf 1827033) (lf 1827033)) (node (lf 1056893) (lf 9076707909254282559538) (lf 1056893) (lf 1056893))) (node (node (lf 16174686377) (lf 1135023667417153620) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 141303216980001) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61579966644268) (lf 7305712371992677990414) (lf 61579966644268) (lf 61579966644268)) (node (lf 3424599) (lf 9076870070726705397868) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (node (lf 11363464596172608782372) (lf 1135043456478969976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8781587041621250719886) (lf 909815644944941070) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826438094895) (lf 9076707889463073259534) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1736884) (lf 1135014318682636312) (lf 1736884) (lf 1736884)) (node (lf 12416622761) (lf 9150512894450206359592) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 129749620146209) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513108) (lf 9224317875248083648534) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270353) (lf 981877088682983464) (lf 270353) (lf 270353)) (node (lf 499745) (lf 8855419035764380090414) (lf 499745) (lf 499745)) (node (lf 6241869901) (lf 1157559260625666158) (lf 6241869901) (lf 6241869901)) (node (lf 9372081034554964132026) (lf 909824986230177830) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 130304007577765) (lf 918836589504331834) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874766045320) (lf 8855392028460266979400) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1990851) (lf 9076707886164538376200) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 9224480020227832070194) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438312073) (lf 3506559) (lf 109962438312073) (lf 109962438312073)) (node (lf 134702859460773) (lf 9371756720948718764056) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 909809593067249686) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695729) (lf 9224470993237368012814) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117659959230615) (lf 112161125400604) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001394393267) (lf 7379517379178834346028) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061571222) (lf 1157559256599134258) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672215) (lf 1044925280483065892) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 810742502202319010) (lf 981879287706239020) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105521) (lf 9371900851529957670964) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 9002650693891923230728) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 1098989367538040870) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 61026049777679) (lf 1080973872671359048) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8855401037858544992332) (lf 1679437) (lf 1679437)) (node (lf 65978214719528) (lf 6567716508253387145230) (lf 65978214719528) (lf 65978214719528)) (node (lf 3440943) (lf 8781713137456840015942) (lf 3440943) (lf 3440943)))) (node (node (node (lf 43433863667727) (lf 954852740864573456) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161703) (lf 1135024762163740700) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953392339) (lf 1157522971775352868) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818463007429755056) (lf 1062931982679588886) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 119309428007049) (lf 774708756708950046) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 8043735273822407524396) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1126008766681628705) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 7748524313849688014884) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727112241161) (lf 981880387217866798) (lf 57727112241161) (lf 57727112241161)) (node (lf 5235081287) (lf 7600959380553625829434) (lf 5235081287) (lf 5235081287)) (node (lf 17114587351) (lf 7748371176069194350600) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889919) (lf 7748524321546269409330) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7583703085) (lf 981897979403911246) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472298815690) (lf 9298239994716249522262) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 9076536752677232869390) (lf 15906726091) (lf 15906726091)) (node (lf 3424585) (lf 9224471026222716846154) (lf 3424585) (lf 3424585)))) (node (node (node (lf 82209907429036952849072136) (lf 878297595049787416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974220161174) (lf 7896026211044618059816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443449557) (lf 1157560355171254308) (lf 16443449557) (lf 16443449557)) (node (lf 68727329169461) (lf 8707754997987748134934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613844549646) (lf 1134996726899245086) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228243487) (lf 8043618181331607306286) (lf 4228243487) (lf 4228243487)) (node (lf 12765696389844770185290) (lf 1071972168693039186) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827377979451) (lf 8781596025174830497828) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8560118009301034107016) (lf 1144013272338382900) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7047159881) (lf 9371900854828492554298) (lf 7047159881) (lf 7047159881)) (node (lf 1810649) (lf 8560090965708674318344) (lf 1810649) (lf 1810649)) (node (lf 2105597) (lf 8781596032871411892274) (lf 2105597) (lf 2105597))) (node (node (lf 32439284441139) (lf 1080981569252753494) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 1157536164036034568) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091621) (lf 8707664921597154050062) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440987) (lf 9224480056511715786868) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716973740197) (lf 1144052856904466556) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 945833995731091470) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 8781596013080202592270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47830836387863) (lf 92369915805724) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 9371900844932887904296) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 130850541649958) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298262528114529304756) (lf 8781713111068560949270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351843) (lf 1135014319756378152) (lf 1351843) (lf 1351843)) (node (lf 1564861) (lf 9298239972726016966702) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1157560360539963508) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 1071954575231434790) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15906218149) (lf 963877535123947578) (lf 15906218149) (lf 15906218149)) (node (lf 50033081278475) (lf 8043744296414825070664) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906709733) (lf 9002956938666584981512) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 8781560015069509140550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 614411) (lf 107212047613968) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 1044917583901630486) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 7305649325995941199894) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10330573028833030774806) (lf 116561319460892) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845889723) (lf 7527109346167288709164) (lf 16845889723) (lf 16845889723)) (node (lf 1777753) (lf 1157536168196784198) (lf 1777753) (lf 1777753)) (node (lf 1144050661371822294) (lf 1107975676205776932) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1026919682631049378) (lf 1135014320024813612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 7822257256844736544822) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 6567716504954852261896) (lf 6376087583) (lf 6376087583)) (node (lf 9445872510601273245884) (lf 1062977062656868390) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 104465417232526) (lf 1144024267454660680) (lf 104465417232526) (lf 104465417232526)) (node (lf 7315497035) (lf 9150548944137946316878) (lf 7315497035) (lf 7315497035)) (node (lf 132506789388489) (lf 8781325797102559870990) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 9076897071433748742214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113810124972175) (lf 1080953530431176720) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957911) (lf 7895981175048344272936) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089990970954113218) (lf 909817295487451172) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 1125982378402299926) (lf 16443662515) (lf 16443662515))) (node (node (lf 1786014) (lf 837759151492251678) (lf 1786014) (lf 1786014)) (node (lf 16980091067) (lf 9371909854331165917228) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 1157552661139882058) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456473) (lf 9002902910864219226148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 97318121808009) (lf 1144009973803499566) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350274) (lf 9150485882748046737466) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 9076536749378697986056) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388959) (lf 9002902918560800620594) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879702701) (lf 1135020366734786638) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 9298276025712291807322) (lf 44535523139599) (lf 44535523139599)) (node (lf 1126030764565946570) (lf 909805195020779534) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3359055) (lf 9076861049233799479378) (lf 3359055) (lf 3359055)))) (node (node (node (lf 14026940559) (lf 878304192119652376) (lf 14026940559) (lf 14026940559)) (node (lf 3825655833) (lf 9371783751342576058408) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 141299189956646) (lf 48934106587207) (lf 48934106587207)) (node (lf 68177573347380) (lf 7748542320551616135190) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 14966579351) (lf 878297596123529256) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 7600959373956556062766) (lf 12819325103) (lf 12819325103)) (node (lf 16846135515) (lf 1108000965712068690) (lf 16846135515) (lf 16846135515)) (node (lf 69277487677498) (lf 8707908128071660404772) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3959808011) (lf 927841589735833654) (lf 3959808011) (lf 3959808011)) (node (lf 128107132035271) (lf 8855419042361449857082) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 9224173752363426136072) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 8707908135768241799218) (lf 3449251) (lf 3449251))) (node (node (lf 3892756531) (lf 1135024766928781398) (lf 3892756531) (lf 3892756531)) (node (lf 122609439695047) (lf 1157552656710696968) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307497500845) (lf 7453376396575170412558) (lf 130307497500845) (lf 130307497500845)) (lf 3473761)))) (node (node (node (node (lf 324281165013917700) (lf 3441021) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 134702859460787) (lf 9371702677753190219800) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465169) (lf 1157555955648282638) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374734) (lf 8707908115977032499214) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 47282624069655) (lf 95668450738204) (lf 47282624069655) (lf 47282624069655)) (node (lf 4094124083) (lf 9372026945722454507560) (lf 4094124083) (lf 4094124083)) (node (lf 118211661586583) (lf 141303753916454) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511223) (lf 9224443976037650251798) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 24741763391493) (lf 810742501865848876) (lf 24741763391493) (lf 24741763391493)) (node (lf 1548473) (lf 7379517383576880857140) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 6051171642093026263048) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 945864778902454310) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719399) (lf 1135009371618508858) (lf 3288719399) (lf 3288719399)) (node (lf 49483258355722) (lf 9298140907827865796680) (lf 49483258355722) (lf 49483258355722)) (node (lf 15906676901) (lf 9076842994153359736840) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8707809067571555745862) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13691617424) (lf 783715955024183312) (lf 13691617424) (lf 13691617424)) (node (lf 65424767508519) (lf 7896107267041817853976) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 1107967980363235350) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107185) (lf 8707601875600417259542) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393367) (lf 119859854393372) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 8043681230626878980140) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 1044943973859000390) (lf 5973401625) (lf 5973401625)) (node (lf 1144050111280234678) (lf 7748434241857140441124) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3624206375) (lf 837765199141748782) (lf 3624206375) (lf 3624206375)) (node (lf 5704884229) (lf 8043681236124437119030) (lf 5704884229) (lf 5704884229)) (node (lf 8523604047) (lf 8559964864919107715080) (lf 8523604047) (lf 8523604047)) (node (lf 69826975227967) (lf 1071986461069115430) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 130854635823246) (lf 1080976071694614604) (lf 130854635823246) (lf 130854635823246)) (node (lf 12249124504285802504266) (lf 9150666037728258162766) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835670185) (lf 6567779558648170446862) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 9076743951245441122378) (lf 3522875) (lf 3522875)))) (node (node (node (lf 113260302041231) (lf 1144003925214478352) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322675) (lf 9297942731852075089960) (lf 135802505322675) (lf 135802505322675)) (node (lf 6241820755) (lf 1044925280483049505) (lf 6241820755) (lf 6241820755)) (node (lf 16846315731) (lf 8560090973405255712790) (lf 16846315731) (lf 16846315731))) (node (node (lf 156134677938205) (lf 927831144039825438) (lf 156134677938205) (lf 156134677938205)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1107996566926999585) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 8560199067492894195748) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128104447385737) (lf 918833290969448500) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 8855355991966666555450) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 945830694041731080) (lf 778321) (lf 778321)) (node (lf 9445881521099197104318) (lf 8560199075189475590194) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879686313) (lf 963886879429279828) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330891) (lf 9372081028500401651824) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722466349) (lf 1071934784022036494) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539279) (lf 9076861061328427384936) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11879456905) (lf 927848735823216664) (lf 11879456905) (lf 11879456905)) (node (lf 8120639541) (lf 8043681228427855724584) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 141300532297766) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104933028053) (lf 9002920917566147346454) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 105014031999119) (lf 900812295390167080) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 8855364992568851546158) (lf 12819292319) (lf 12819292319)) (node (lf 16846151899) (lf 1157559260223012968) (lf 16846151899) (lf 16846151899)) (node (lf 139105067229403) (lf 9003074047650059616292) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 3892690954) (lf 963877534855512118) (lf 3892690954) (lf 3892690954)) (node (lf 128106595147913) (lf 9298239979323086733370) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445732885817342951584) (lf 8781541966586139164680) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375377) (lf 8781713126461723738162) (lf 3375377) (lf 3375377))) (node (node (lf 1089973376486105250) (lf 1117012565295038554) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 122609439694991) (lf 1157515273717448718) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855504637150434525356) (lf 8781541969884674048014) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375473))))) (node (node (node (node (node (lf 1589410) (lf 3506545) (lf 1589410) (lf 1589410)) (node (lf 33538661834789) (lf 1135039060579942512) (lf 33538661834789) (lf 33538661834789)) (node (lf 131406606491791) (lf 891790800202547214) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574799) (lf 8707773007988211138574) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1474712) (lf 1080953530968047640) (lf 1474712) (lf 1474712)) (node (lf 12416639145) (lf 8043699242826365239336) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 127550328455201) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664461493) (lf 8781596017478249103382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 270367) (lf 954855490918711336) (lf 270367) (lf 270367)) (node (lf 9371806279240076607646) (lf 9298113871936450363438) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029675210) (lf 1157559260491448428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134042) (lf 9224471005331995918372) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7315234853) (lf 1144014371850010678) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249747592) (lf 8855365006862502707272) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1990891) (lf 8707773004689676255240) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 9076870038840868192306) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92369178460297) (lf 3408255) (lf 92369178460297) (lf 92369178460297)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 82472029437974) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 9003083042754686468110) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 102265520603164) (lf 118209782210711) (lf 118209782210711)) (node (lf 8254873651) (lf 7379508371979579588652) (lf 8254873651) (lf 8254873651)) (node (lf 135804116066455) (lf 1157552659529269298) (lf 135804116066455) (lf 135804116066455)) (node (lf 567519531733008438) (lf 891802890870767652) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 28589986979844) (lf 927836092177694764) (lf 28589986979844) (lf 28589986979844)) (node (lf 1515681) (lf 9371846808334429126708) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 8559928836122088685576) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245757) (lf 1107994367903711270) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7449468967) (lf 927851487487967304) (lf 7449468967) (lf 7449468967)) (node (lf 1053955576194228418) (lf 9372062992111659581512) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129453998121) (lf 9224470989938833129480) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 8781695123058330501190) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43432789811215) (lf 918823943845543952) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 1080976068271767580) (lf 65424633258023) (lf 65424633258023)) (node (lf 5772050515) (lf 141298250334244) (lf 5772050515) (lf 5772050515)) (node (lf 9445818464107210014928) (lf 909809593067290646) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416393353) (lf 139648916504604) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 9150503889449974857772) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 1107994367903711265) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077785) (lf 9076599815166644076580) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112241189) (lf 954858789453594670) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 6567779555349635563528) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711701987074490430) (lf 1108019656671526950) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7583703087) (lf 954876383787122766) (lf 7583703087) (lf 7583703087)) (node (lf 15906480331) (lf 9372081013107238862932) (lf 15906480331) (lf 15906480331)) (node (lf 1117024664621220008) (lf 8707601871202370748430) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506497) (lf 9003083075740035301450) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10035244966473436872712) (lf 774708756306296856) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925142) (lf 9371756729744811786280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368595) (lf 1157555957124677668) (lf 14564368595) (lf 14564368595)) (node (lf 68727597867093) (lf 7453376400973216923670) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551816850933027094542) (lf 981874339568369694) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228309039) (lf 8855256906177794457646) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195851) (lf 1157552661676752978) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854496202495295672) (lf 9224281854147646013476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1044931881915941000) (lf 1080962877555081268) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535120453641) (lf 8855364999165921312826) (lf 44535120453641) (lf 44535120453641)) (node (lf 1827025) (lf 7305712368694143107080) (lf 1827025) (lf 1827025)) (node (lf 1056889) (lf 9224281861844227407922) (lf 1056889) (lf 1056889))) (node (node (lf 16174686353) (lf 1144030864524427348) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929432590) (lf 74769341095944) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68177036410924) (lf 7453286324582622838798) (lf 68177036410924) (lf 68177036410924)) (node (lf 3473751) (lf 9076897092324469669996) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 1135043458626453624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125297806) (lf 909805198712061966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69276749652014) (lf 9224281842053018107918) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14228553880) (lf 1144003925751349272) (lf 14228553880) (lf 14228553880)) (node (lf 12416622745) (lf 7896161319033439420456) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 129751030005798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040563618513076) (lf 8707908120375079010326) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1319071) (lf 1080956280485314600) (lf 1319071) (lf 1319071)) (node (lf 1056825) (lf 9298140893534214635566) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 1157560360137310318) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 945853783786012710) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15906250925) (lf 927843788759089210) (lf 15906250925) (lf 15906250925)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 8560235080896750436360) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 7748542346939895201862) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652559497) (lf 3539327) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 7822239225953552613400) (lf 16443220149) (lf 16443220149)) (node (lf 16174948559) (lf 1157536164975558678) (lf 16174948559) (lf 16174948559)) (node (lf 62129722499121) (lf 9224480000436622770190) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117659959279767) (lf 113260637044764) (lf 117659959279767) (lf 117659959279767)) (node (lf 16845873339) (lf 7527091331768779194412) (lf 16845873339) (lf 16845873339)) (node (lf 9076770979996205891734) (lf 1107983372787269665) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672183) (lf 1062939679260983332) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526040113757855906) (lf 1080958479508570156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445588753034933305504) (lf 8043744285419708792884) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 9076437670186895654920) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345131196) (lf 1044950569250865190) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 91277957943850287122137102) (lf 1117002669690388552) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448843) (lf 8855419052257054507084) (lf 5436448843) (lf 5436448843)) (node (lf 61579698176040) (lf 7305586271203111387150) (lf 61579698176040) (lf 61579698176040)) (node (lf 3457327) (lf 9076861042636729712710) (lf 3457327) (lf 3457327)))) (node (node (node (lf 351306060776202250) (lf 963859940119330832) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 65424633159703) (lf 1080983764853276700) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361361107) (lf 891802890870751265) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 1071939182068547606) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576584) (lf 783715955963707422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 9371900847131911159852) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1157562556476244038) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 8560181053094384680996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112224777) (lf 1080959579020197934) (lf 57727112224777) (lf 57727112224777)) (node (lf 5771952199) (lf 7896107285733515526202) (lf 5771952199) (lf 5771952199)) (node (lf 14967038111) (lf 8560027915313891016712) (lf 14967038111) (lf 14967038111)) (node (lf 140204578824415) (lf 8560181060790966075442) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3288670225) (lf 1080977171206242382) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 9372026971011221946454) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 9224110705267177717774) (lf 16846282987) (lf 16846282987)) (node (lf 3457353) (lf 8781695129655400267858) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10035389090458612408328) (lf 810737553325326360) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1515577) (lf 7379535391378320605224) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 1125990077601628196) (lf 16443482325) (lf 16443482325)) (node (lf 68177774944340) (lf 8781541974282720559126) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 86441664369572614550765582) (lf 1144003926154002462) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 8855274920576303972398) (lf 8523341871) (lf 8523341871)) (node (lf 14832853203) (lf 1157555960211685458) (lf 14832853203) (lf 14832853203)) (node (lf 68727731871803) (lf 9002956954059747770404) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3959808045) (lf 837769597188259894) (lf 3959808045) (lf 3959808045)) (node (lf 5973286921) (lf 8043744288718243676218) (lf 5973286921) (lf 5973286921)) (node (lf 1810641) (lf 8707664918298619166728) (lf 1810641) (lf 1810641)) (node (lf 2105593) (lf 9002956961756329164850) (lf 2105593) (lf 2105593))) (node (node (lf 31889461510195) (lf 1080981571400237142) (lf 31889461510195) (lf 31889461510195)) (node (lf 131405666967751) (lf 945830694041690120) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091597) (lf 8781451897892126474254) (lf 139104396091597) (lf 139104396091597)) (lf 3375457)))) (node (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622771) (lf 6198817656675055681552) (lf 12416622771) (lf 12416622771)) (node (lf 5436465229) (lf 1157552657113350158) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735727) (lf 9002956941965119864846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 107213658325020) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 8043744278822639026216) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 141303216980006) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040562678857908) (lf 9076861016248450646038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1466531) (lf 1144006675268616232) (lf 1466531) (lf 1466531)) (node (lf 1564857) (lf 9298276001523035996206) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1157562559563251828) (lf 6241820701) (lf 6241820701)) (node (lf 68727732019293) (lf 1098976173398310950) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15906349229) (lf 981886984287633466) (lf 15906349229) (lf 15906349229)) (node (lf 49483258363979) (lf 9150548940839411433544) (lf 49483258363979) (lf 49483258363979)) (node (lf 16443580645) (lf 9076743914961557405704) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 9002920943954426413126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758734481) (lf 734173610343907344) (lf 13758734481) (lf 13758734481)) (node (lf 31339772796967) (lf 7896044216647034552344) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 1157554856673509398) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 7453223278585886048278) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84628054252200188107210760) (lf 117658683621404) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856947) (lf 9297996777246626889772) (lf 16845856947) (lf 16845856947)) (node (lf 5973401685) (lf 945864778902454305) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371822262) (lf 1125990074983694372) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 30239724216359) (lf 1144008874291871788) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704884297) (lf 7896044233139708969014) (lf 5704884297) (lf 5704884297)) (node (lf 6376054863) (lf 7305586267904576503816) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 1071984262045827110) (lf 2089087) (lf 2089087))) (node (node (lf 130854635831471) (lf 927853684363739212) (lf 130854635831471) (lf 130854635831471)) (node (lf 59929625469003) (lf 9371909873022863589454) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803273) (lf 9002686725987477143566) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 9224480031222948347974) (lf 3359035) (lf 3359035)))) (node (node (node (lf 113811198713999) (lf 1116982327450206224) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669491) (lf 9371720700947792756776) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1157536165915082788) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 7305712376390724501526) (lf 16846348531) (lf 16846348531))) (node (node (lf 14631256222) (lf 878304192522305566) (lf 14631256222) (lf 14631256222)) (node (lf 12685058221) (lf 9150666019036560490540) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 1157554860163170378) (lf 14564368537) (lf 14564368537)) (node (lf 136905775456441) (lf 9076689887159191650340) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289445) (lf 819754099167117364) (lf 128104984289445) (lf 128104984289445)) (node (lf 113263121064130) (lf 9298059835337991585850) (lf 113263121064130) (lf 113263121064130)) (node (lf 9371950412022486253726) (lf 801715503818391560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204310388927) (lf 9076689894855773044786) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879702697) (lf 1135020368882270286) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 9372063002007264231514) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941613) (lf 945833992576614414) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 9224435001823744327762) (lf 3408207) (lf 3408207)))) (node (node (node (lf 97316511015049) (lf 900809545872900120) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639543) (lf 7600959370658021179432) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 108856349081633) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028083) (lf 8560199059796312801302) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12819095695) (lf 810740302842593320) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 8855337970971087274030) (lf 12819325087) (lf 12819325087)) (node (lf 14967070931) (lf 1157562557281550418) (lf 14967070931) (lf 14967070931)) (node (lf 140204713140467) (lf 8781695104366632828964) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3892690988) (lf 927848737836482614) (lf 3892690988) (lf 3892690988)) (node (lf 114912455614601) (lf 9150566947541339553850) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105561) (lf 7453376393276635529224) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 8781695112063214223410) (lf 3482023) (lf 3482023))) (node (node (lf 102816619602099) (lf 1144031964036055126) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 1157554855733985288) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 7748524301755060109326) (lf 139104127393965) (lf 139104127393965)) (lf 3490145)))) (node (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (node (lf 12148170917) (lf 7822194189957278826520) (lf 12148170917) (lf 12148170917)) (node (lf 5436448841) (lf 1157559254183215118) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374702) (lf 8781695092272004923406) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47282624118807) (lf 107214061027356) (lf 47282624118807) (lf 47282624118807)) (node (lf 67624059232307) (lf 9372062974519473537064) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804116164759) (lf 141304022384678) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 9076897045045469675542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139809902597) (lf 819749701120606252) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548465) (lf 7379535397975390371892) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 639585916427550728) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672121417788) (lf 1044943972181000230) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288719375) (lf 1144016570873266234) (lf 3288719375) (lf 3288719375)) (node (lf 120410416455883) (lf 9371927884122838220872) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 9224416946743304585224) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 8781596043866528170054) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1671340) (lf 810737552788455440) (lf 1671340) (lf 1671340)) (node (lf 65424767508503) (lf 8043681219631762702360) (lf 65424767508503) (lf 65424767508503)) (node (lf 8855378520966094717072) (lf 1157560354231730198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 8781388851895389683734) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877015) (lf 131952334995484) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 9371846803936382615596) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 1157552660871446598) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8560090981101837107236) (lf 2039929) (lf 2039929))) (node (node (lf 3624255527) (lf 900815593925050414) (lf 3624255527) (lf 3624255527)) (node (lf 5637767240) (lf 9371846809433940754486) (lf 5637767240) (lf 5637767240)) (node (lf 6375989279) (lf 8781325793804024987656) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634747998) (lf 1099008059235991590) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1450033) (lf 1117004868713644108) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 9372062995410194464846) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117024664621449416) (lf 7305649321597894688782) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375425) (lf 9224317903835385970762) (lf 3375425) (lf 3375425)))) (node (node (node (lf 113261375783055) (lf 89620398440472) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968418967) (lf 9371729708147047514152) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433491) (lf 1157552658589745188) (lf 7852433491) (lf 7852433491)) (node (lf 16846315699) (lf 8707664925995200561174) (lf 16846315699) (lf 16846315699))) (node (node (lf 156136825421853) (lf 927848736225869854) (lf 156136825421853) (lf 156136825421853)) (node (lf 4228341815) (lf 7822230230848925761582) (lf 4228341815) (lf 4228341815)) (node (lf 9150562459341049888920) (lf 1107996567665557578) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812360920) (lf 8707773020082839044132) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104984289417) (lf 927840490224205876) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436416071) (lf 9150503897146556252218) (lf 5436416071) (lf 5436416071)) (node (lf 761889) (lf 1044909887320277000) (lf 761889) (lf 761889)) (node (lf 9445881518900173848766) (lf 8707773027779420438578) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11879686289) (lf 1080980469741125716) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534031) (lf 9372081032898448162936) (lf 52232104534031) (lf 52232104534031)) (node (lf 68726792233005) (lf 1098956382188912654) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375445) (lf 9003083092232709718120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 14026940553) (lf 954852741401444376) (lf 14026940553) (lf 14026940553)) (node (lf 3825541145) (lf 9371846801737359360040) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 111055640772641) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104933028021) (lf 9076707893861119770646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122606218043535) (lf 900827139132686376) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 9150512897748741242926) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 1108013059601661985) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067229371) (lf 9076861023945032040484) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1417261) (lf 981884785264377910) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 9298276008120105762874) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 9003074055346641010738) (lf 3440913) (lf 3440913))) (node (node (lf 1089973376620322978) (lf 1135026963804553306) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717199) (lf 78067875979278) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368015970476) (lf 9002902898769591320590) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408241))))) (node (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299827) (lf 1144046257687216240) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125297862) (lf 1157533965415399438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 8781559984283183562766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1736856) (lf 1116982327987077144) (lf 1736856) (lf 1736856)) (node (lf 12416639129) (lf 9371864816135868874792) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 127552006717478) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664330421) (lf 9002956946363166375958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270365) (lf 963862690173468712) (lf 270365) (lf 270365)) (node (lf 1056831) (lf 9150548926545760272430) (lf 1056831) (lf 1056831)) (node (lf 1810525) (lf 1157560360003092588) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501134010) (lf 9224480012531250675748) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7315365933) (lf 1144021519950659638) (lf 7315365933) (lf 7315365933)) (node (lf 1044953874296258696) (lf 9150512912042392404040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925315) (lf 8781559980984648679432) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 9076897060438632464434) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109961364504713) (lf 3441023) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443187381) (lf 7822230218754297856024) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 141297310810134) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946281) (lf 9076870019049658892302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100066162573463) (lf 109962102112284) (lf 100066162573463) (lf 100066162573463)) (node (lf 11585104751533025091634) (lf 7527082324569524437036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061571270) (lf 1157554858552557618) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65978684325942) (lf 909817289648685092) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 28590255415300) (lf 963864889196724268) (lf 28590255415300) (lf 28590255415300)) (node (lf 2105529) (lf 7896125296833490157620) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 8707502788712033533960) (lf 16980353229) (lf 16980353229)) (node (lf 139105067180221) (lf 945866977925742630) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7449600047) (lf 963880282359513160) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173263995074) (lf 9372081006510169096264) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66527500509225) (lf 6051207674188580175886) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522857) (lf 9003056051943247773766) (lf 3522857) (lf 3522857)))) (node (node (node (lf 43433863553039) (lf 927831143100301328) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258007) (lf 1135019264605519900) (lf 65424633258007) (lf 65424633258007)) (node (lf 6040485971) (lf 801730896981164065) (lf 6040485971) (lf 6040485971)) (node (lf 9445818464107209818288) (lf 945838390623125526) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563877001) (lf 139651063988252) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 1107994368642302022) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 9224173767756588924964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727649128487) (lf 963865988708352046) (lf 57727649128487) (lf 57727649128487)) (node (lf 47834058006599) (lf 8043744286519220420662) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 7305649318299359805448) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889967) (lf 1126035154961088550) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3288703017) (lf 963883580894396494) (lf 3288703017) (lf 3288703017)) (node (lf 15906513101) (lf 9298140915524447191126) (lf 15906513101) (lf 15906513101)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 9076870052035007725642) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10035389081661512728584) (lf 878296495538143256) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107986675685277846) (lf 6863008542915004121128) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832804051) (lf 1157559255659610148) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 7748524306153106620438) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960966121102950414) (lf 1080953531370700830) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4228309023) (lf 9150404811357684154414) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 1157554860700041298) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 8560235096289913225252) (lf 2056315) (lf 2056315))) (node (node (lf 1044936279962452104) (lf 1116991674574110772) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 9298086856935755857978) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 7453286321284087955464) (lf 2105567) (lf 2105567)) (node (lf 1056881) (lf 8560235103986494619698) (lf 1056881) (lf 1056881))) (node (node (lf 8855234388183685070992) (lf 981902377450422358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300615) (lf 1157533965012746248) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091627) (lf 7748434229762512535566) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 9224471044914414518380) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 40133852209157) (lf 3473785) (lf 40133852209157) (lf 40133852209157)) (node (lf 11363716799950966136882) (lf 1144050655733727352) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8781650092566125265038) (lf 1157536164438687758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 61580100878382) (lf 8560235084195285319694) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 1237015) (lf 89620801110044) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8043735271623384268840) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 141303082745894) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618382004) (lf 8781695096670051434518) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1319065) (lf 1116985077504344104) (lf 1319065) (lf 1319065)) (node (lf 401441) (lf 9371927869829187059758) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 1157562559160598638) (lf 6241869853) (lf 6241869853)) (node (lf 9372076526007534436538) (lf 1044932977064558630) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12684992677) (lf 927848738104918074) (lf 12684992677) (lf 12684992677)) (node (lf 50033081294923) (lf 9298113886230101524552) (lf 50033081294923) (lf 50033081294923)) (node (lf 1597603) (lf 8707809033486695284744) (lf 1597603) (lf 1597603)) (node (lf 3522841) (lf 8560199086184591867974) (lf 3522841) (lf 3522841)))) (node (node (node (lf 122891) (lf 734170311808974864) (lf 122891) (lf 122891)) (node (lf 16443154597) (lf 7896026202248525037592) (lf 16443154597) (lf 16443154597)) (node (lf 14027448465) (lf 945838390623084566) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184976) (lf 738672804811276310) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1253401) (lf 113262784528412) (lf 1253401) (lf 1253401)) (node (lf 12819325107) (lf 7822239236948668891180) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002144061472918) (lf 1157560356110778418) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775308983) (lf 1071946878649942052) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026915284316102818) (lf 1116987276527599660) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630403) (lf 7379535399074901999670) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 6051207670890045292552) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345000124) (lf 1071972167417741350) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 131403519221903) (lf 1135017068199903304) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162635) (lf 9150666036628746534988) (lf 59928820162635) (lf 59928820162635)) (node (lf 65977744687144) (lf 7453160223793056235534) (lf 65977744687144) (lf 65977744687144)) (node (lf 3391797) (lf 9003083073541012045894) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2877899257575297376266) (lf 963877532305375248) (lf 2877899257575297376266) (lf 2877899257575297376266)) (node (lf 93696104730989123407855638) (lf 1135039055815114780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771796639938) (lf 891802894830452772) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16846332147) (lf 1098960780235423766) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698373279) (lf 810737553727979550) (lf 14698373279) (lf 14698373279)) (node (lf 12685107381) (lf 8043744281021662281772) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1157540566511796298) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554777) (lf 8707755005684329529380) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 89464347826477860678582308) (lf 1116988376039227438) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5772001351) (lf 8043681238323460374586) (lf 5772001351) (lf 5772001351)) (node (lf 17114587343) (lf 8707601867903835865096) (lf 17114587343) (lf 17114587343)) (node (lf 140204578824383) (lf 8707755013380910923826) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7583703081) (lf 1117005968225271886) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 9372081014206750490710) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 801718802353274894) (lf 16040943819) (lf 16040943819)) (node (lf 3539273) (lf 9076843034835289964626) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9731956873) (lf 819744752580083736) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716114) (lf 1157562554194542628) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68177774944308) (lf 9002902903167637831702) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 10671546511) (lf 774711505823563816) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 9297996778346138517550) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 1157559258746617938) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 9076743930354720194596) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3154485259) (lf 900819991971561526) (lf 3154485259) (lf 3154485259)) (node (lf 7047028745) (lf 9298122885732774887482) (lf 7047028745) (lf 7047028745)) (node (lf 2105565) (lf 8781451894593591590920) (lf 2105565) (lf 2105565)) (node (lf 2105585) (lf 9076743938051301589042) (lf 2105585) (lf 2105585))) (node (node (lf 3624304691) (lf 1117010366271782998) (lf 3624304691) (lf 3624304691)) (node (lf 114912858267791) (lf 945830697196208136) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 9076599803072016171022) (lf 139104396091565) (lf 139104396091565)) (lf 3408225)))) (node (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025331) (lf 6715371531134182948888) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 1071934784021995534) (lf 5436465225) (lf 5436465225)) (node (lf 132507191861423) (lf 9076743918260092289038) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447049751) (lf 94568939094044) (lf 47832447049751) (lf 47832447049751)) (node (lf 9150418326558640242840) (lf 9298140890235679752232) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068499) (lf 141303619682342) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 9003083047152732979222) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9372062977818008420398) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1157562559697469558) (lf 8389369933) (lf 8389369933)) (node (lf 68727732019261) (lf 1107983372787269670) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1062952877965025444) (lf 1080966176089964602) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 42886054371338) (lf 9298122893429356281928) (lf 42886054371338) (lf 42886054371338)) (node (lf 15638241445) (lf 8781695088973470040072) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 9076707920249398837318) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409168) (lf 756694357259911184) (lf 1409168) (lf 1409168)) (node (lf 65424767508531) (lf 9371783742546483036184) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948553) (lf 1157555956185153558) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 7748371183765775745046) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028833030774792) (lf 117660831105052) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1126004373065261234) (lf 7822320301741961707564) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401673) (lf 945864782056669254) (lf 5973401673) (lf 5973401673)) (node (lf 1117028513516011702) (lf 7305712384087305895972) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 29689901285415) (lf 810743601377476654) (lf 29689901285415) (lf 29689901285415)) (node (lf 5167980549) (lf 7822320307239519846454) (lf 5167980549) (lf 5167980549)) (node (lf 8523604055) (lf 7453160220494521352200) (lf 8523604055) (lf 8523604055)) (node (lf 69827243729007) (lf 1099005860212703270) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 130853696299150) (lf 963882481382768716) (lf 130853696299150) (lf 130853696299150)) (node (lf 7315529805) (lf 9298140911126400680014) (lf 7315529805) (lf 7315529805)) (node (lf 136905372803241) (lf 9076473702282449567758) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 8560235117180634153034) (lf 3391803) (lf 3391803)))) (node (node (node (lf 113811198828687) (lf 1134996725959720976) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669463) (lf 7527055300772736909352) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385299) (lf 945846087204503585) (lf 5973385299) (lf 5973385299)) (node (lf 16577880275) (lf 7453286328980669349910) (lf 16577880275) (lf 16577880275))) (node (node (lf 1786042) (lf 900809546275553310) (lf 1786042) (lf 1786042)) (node (lf 16980091061) (lf 9372026947921477763116) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 1157555959674814538) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 9224263839749136498724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101716168319113) (lf 837768497676632116) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661167575234) (lf 9371846811632964010042) (lf 117661167575234) (lf 117661167575234)) (node (lf 778333) (lf 891787497707978760) (lf 778333) (lf 778333)) (node (lf 9445881521099734106334) (lf 9224263847445717893170) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879702673) (lf 1144027565989544014) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556295) (lf 9298276037806919712880) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 1044913185855160334) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440975) (lf 9076870056433054236754) (lf 3440975) (lf 3440975)))) (node (node (node (lf 114908697059465) (lf 918823944382414872) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639465) (lf 7822320299542938452008) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254343) (lf 108862456250406) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 8707773012386257649686) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14966579343) (lf 819747502097350696) (lf 14966579343) (lf 14966579343)) (node (lf 17114325179) (lf 9150485876150976970798) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 1157554862176436328) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204713140443) (lf 9076843009546522525732) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3087368202) (lf 954863187500105782) (lf 3087368202) (lf 3087368202)) (node (lf 128107668906183) (lf 9298140900131284402234) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105553) (lf 7748524298456525225992) (lf 2105553) (lf 2105553)) (node (lf 3514795) (lf 9003056040948131495986) (lf 3514795) (lf 3514795))) (node (node (lf 837769598330101922) (lf 1144031966183538774) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 113813078204559) (lf 738668406630522894) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 8560181040999756775438) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795)))) (node (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702322573477) (lf 7895981166252251250712) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965261) (lf 1107963581577830414) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913600174) (lf 9076842997451894620174) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 100615985504407) (lf 98966985670684) (lf 100615985504407) (lf 100615985504407)) (node (lf 8254890043) (lf 9372080988917983051816) (lf 8254890043) (lf 8254890043)) (node (lf 135804653068487) (lf 1157533967831318578) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 9224470997635414523926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 234211372563734532) (lf 837764099630121004) (lf 234211372563734532) (lf 234211372563734532)) (node (lf 1548449) (lf 7896044232040197341236) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 6567680476157833232392) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792886373586534460) (lf 1062958370958917670) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7449485359) (lf 918844286085726280) (lf 7449485359) (lf 7449485359)) (node (lf 129206509478091) (lf 9298239987019668127816) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 9076861008551869251592) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 9002956972751445442630) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13691617424) (lf 819744752043212816) (lf 13691617424) (lf 13691617424)) (node (lf 34638307680295) (lf 9372026936926361485336) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1157562553255018518) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 9076536757075279380502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462601) (lf 136350381572124) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 7822338316140471222316) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1157554859894734918) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 8707664933691781955620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1384489) (lf 918829992434565166) (lf 1384489) (lf 1384489)) (node (lf 5100863492) (lf 9371864823832450269238) (lf 5100863492) (lf 5100863492)) (node (lf 8523603999) (lf 9076473698983914684424) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634747966) (lf 1099009158747635750) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288719405) (lf 1135019267223158860) (lf 3288719405) (lf 3288719405)) (node (lf 14027432139) (lf 9150666041026793046100) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621449384) (lf 7453223274187839537166) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408193) (lf 8781695125257353756746) (lf 3408193) (lf 3408193)))) (node (node (node (lf 927837191354318991) (lf 107212584484888) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322647) (lf 7379508369780556333096) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852466261) (lf 1157554857613033508) (lf 7852466261) (lf 7852466261)) (node (lf 16309182643) (lf 9002812831175090257942) (lf 16309182643) (lf 16309182643))) (node (node (lf 1279072875734892573) (lf 954852741804097566) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228341807) (lf 9150395804158429397038) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 1157560357721391178) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 8781559996377811468324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128105521160329) (lf 954862087988478004) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973286983) (lf 9298077849736501100602) (lf 5973286983) (lf 5973286983)) (node (lf 106390194915959185433296928) (lf 1071931485487153160) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105473) (lf 8781560004074392862770) (lf 2105473) (lf 2105473))) (node (node (lf 16174686381) (lf 1117009266760155220) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556239) (lf 141300800765985) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177238007884) (lf 1107963581577871374) (lf 68177238007884) (lf 68177238007884)) (node (lf 3424597) (lf 9076870068527682142312) (lf 3424597) (lf 3424597)))) (node (node (node (lf 14027202705) (lf 963859940656201752) (lf 14027202705) (lf 14027202705)) (node (lf 8120639529) (lf 7600977385056530694184) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 111059332055078) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 9224281846451064619030) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 122608365592727) (lf 918826693899681832) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819226783) (lf 9298086850338686091310) (lf 12819226783) (lf 12819226783)) (node (lf 14698569931) (lf 1157560359734657128) (lf 14698569931) (lf 14698569931)) (node (lf 139105067032763) (lf 9224434976534976888868) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3288703013) (lf 1080963977066709046) (lf 3288703013) (lf 3288703013)) (node (lf 128107668906121) (lf 9372062984415078187066) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 9076861031641613434930) (lf 3457297) (lf 3457297))) (node (node (lf 1482805) (lf 1144034163059310682) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 78073982926862) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298226494919463764140) (lf 9076689875064563744782) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p39187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c32686b30d6a1a342548233014a07fc1178bcd21ba2b5c0f78ca6979b1dbc3b5856f0ace0c8418c85f70b92172c15b850501a9047e2ca8a4102d611a4300876f0eda1dac2ba8567064e0c642538263130e1e4461e8a3f15b617f44e1817d03fe08bc2df813f023e312c80d8c448f2302e4055468988d205ac300876d0ed615d42b38327063243bc34487910b3a2a8c84a868d02b6193413184a717ea2b6c4c38a3f19fe2e9e1b08cc8947f1dbc3b6876917991e46300816b21de1a24234876f0eda1da419583270f22165451f8ad7197e33dc1b08ba1174a168c0b18a7c947f43bc86e47918c021db43b5868d0c9a2fd45ed8cbf06c2438a344c76f0eda0cac193822f0d12020c01585bd02c505ae300876f0eda1dac3b485770aea15bc2b3832b064e28fc1c1879117ce2e845d28ba70b32270c2fb85c90b9608bc2c2816b201a29f428285a3219e2e725d3c5750aee0e0c5d387910eda1dac195832717b205ac117859d0d1e1a34234864d17e92f9e5f3836f21c92fd62b38575094e1da45d38b9917e732fc673847f1a0d1e462ba857707061e425d3c76f0ed61da45d385d717412f6e86e8ad6978b2fcc2df4ad78ede1dac3b48ad721ce2f6a520c76d0ed63ff208fc00b023d28fe19583270eda1dbc51f8595148216fa56dcca71a0e0c9c18c90de947f18043b587690aee15d41c590f1147e2fcc5ec8adb045e020c5fa85d7174e0cd45e24adb8ed61da484a8bf50bae176c86e8ada97eb1dbc3b5876917b6437456b4bd98aee15d41c5876f0eda1da45fa8cf717b22e8454dc5a715354256089859d02612fce195832714830cbc84a4a3f865e0cac19390950aee15d41c5876d0ed61da451f8bf50bae2f745d38a41153e16845f950f1865e43be3b7876b21db16642fb90eb8b1200125fac5770aea0e2c3b6876919ee2fd41b78bcf174943a61d98cde979f168c53e4bcd979e175c5ec869d17992f3e3b6876b0ed22f7434e8bcea1cf176c56d4ad78ede1da456b50e586c632f251fc76f0eda17143b48bd9147e2a6c5d085a717e7005c5f94c3d995e30f464d4ad78bae177456b4ffd8ca63ff2871c76f0eda16f467b421184221ebc3c350378b3a40da86fd0df191d438611f9042a1bf098c122898693871dbc3b6876b0b321a342c285f690031dd440046018ed2270c4e080048bfb18042be85fca1bb0cac190819697cf2f9c1b08bf28f9b203c34ac8030f991a3e34a857f0d1d436e0c985f88f4f1de43d347918ede1db42ca85bc8ee302dc3c387710f22037a86cc1070eef146c166871f103a1ddc3ca80e0a1af07442138634902f206440b50d58eda1dbc2df50d38ca240323d8c7b1101a206a868c7790f1d433e6808cd309ce3392866c5850afa1db43b5822f0d19432e68a82a519554326005833e930f1da44c289870009431e08a865d056a07f2862c031072d430e68181a5191d2a8e2ce8653154543063b7876b0b8e17da85fc2b701b142f615a80d0a17703bc06950b98a021c1285bc243027942d624d90aaa16705f40bb50b18ed2153c2bd50af83b604a40b050ad90161f02855c32f06b142a62188382a0ff41fc07050858ace1da484250a58abe42943a050a78abe411c852d0730fd9428e19984a8a1430c8c84fc315036542762cb81308ad3159c2b4832c8c971dbc325509b873a102284cc6550d691efe3df8310a12f189c3075095a11a0012849c2f301a1424617b80d0a11f07d415b5075a0ea0c42846c11302c1422e2688086a113193435a5087865e0012842c409081e173c30e50838caa1aca840c7790ff1202e3b9880aa0ff157c3c888190fdd416e82d80da84170b7410547f58eee1fd42af507d9daa1204777507b8ac6102283cc26f0d3e41de188904720eb1ef4839c8231041082e15d826f03d60c44839820a8f5f20643d750738f5e20643df507189ae1b8a837c5c90bfd31b66368c6f065941b640687b0a0d719542c850698252419e16a8230a0cb0a2c04250638b9241862c98590a0bf0b540ed832ca0bb166c1e5505b8f2a0c443bb87c4a0ab021482a808aa0b30a4482a50578662001282ac4d5209d414e0008178a0a319742c840cd821e1364066504f821e0332826c1150009412e3a386ba8f6b208c3da5049865e0d4a3a2c7610a761d12823c7610e89411640c8790a0871d9c31983111002200c3e150418ec61d9c2f0503f8abe1f9c41187eca07b16742c8503b8cb216423f0c8230fc140e63fd87d390461f4a81bc22f026540d619583190b9e06d280ac657202940ce01781a302f540c605c84aea05f0f641cd502d8ede1db4815c5bd06b60d2a814c64f0d15409e2e690258ede1da430d50238016049a810c45d088d18a631485a8a03f199c0f8501d835604f280dc245187940660a2813aa02f34341eb8cc8a02b1db43b4832706321acc35a849d04c1404e1d58398987b090c61e5011848a07ca807c20903e140363b6876b08d21a2a805c3ab200d402634f8b16a00f00cc1cc50058d3a2ef2551c76d0ed6087c3464aa18ede1dac5518aa0a0070ecc1cc4c6798ce051467d50018eda1da424c86b29fff01bc02e4aa38ede1dac2ed85dd16252a8655185d715413ff6110868c9ff716242c380049ff306146324ff7806605ea7fac6b304ba12a27f9c1a519f13fc6195831903653fbe21181cf0b4a18ca7f6c3510701) (ReplayFast.packedGroup 6 0x5dc0d181990b9a40bc26f913f0e6a1aa4351847108fe1afc09d85a30bc21c44386858b0c9e3b4c1ac8dc8a27f173438587110bc2189430e513ba27644f61978358a27738cc89cc0ef01b144de122912d226a3b9a1acc40306b144d61229011053207bc0ff91338116035c898c455225f137c223512d806644ae09d81ef023a000a817c3b3200d104623f834e88173c743138f1e837710442b2840a836f06dc18b81ba977b00c48174b41968244745714b8790461ea25a1c76d0ed215d42b38b8696832d0c3b6876916812e263b6876914122ef42d08b88a1fb2e641eb8c0e8de71cdc3794bb78ed61da487e4b6396c62ee43b58769176d44a6225868aa00b1cdc5044ff58eda1da42ba8567064e0c6413084a90d71309e104812097771db43b48bb58d6a08cc09e4b878cb23fd435a4b85984e32725a1c76d0ed22d0c802898696871a6434f8b4296031afc35347e58fb2200c3f24a758ede29d458085a70b462e12580c76f0eda2eec2d28b8695fb13fc1d44ae195c21db43b48b010d362bf25a0cb411769448e8918d0c94eb1dbc3b68a74a24f140c3825125999a449468b4cbd997a33fc23f8ce4978f0a648194b9997322f1c660500d834640325ccc3df07c232ca5cac76d0ed22ce45ca8b98a24b11fc67a5123998211fc6764bc787b2335a5cac69b0d3e2e5254cc76d0ed228245ea85a315312dce3b7876b14122f443758b72972f137c2244b938e261bc2579c76f0ed22bca5b8c76b0ed22e645c986e9172d2dbe3b58769178e2ee45b886e916dd2f1e3b58769178e2db261ecc951952090c61b4c279962090c61f4bb3977a2bf43038bba96832d0434d8bb2979312041a74af7879a2a760cc862095172a2c6138c3d048e31ca54dcbc914bb1db43b48a0915362a742d28ba494b7168c2d28af694b31dac3b48a5d14b61ba452c4b6981de02b25b2d11d0ede1da45b2860716d130a611981f2951730f4122824d18512a26019876b0ed22c0457f86e9073529d65448a8b0b4229d254ec76d0ed22a6c54e4b09848607ca573c7370c212b8e3b6876915ce2c2434d869915c52c263b4876d15ce261c34e8b08991303bc0304bc9864e0c641318c89130d2f1e5e386eb17912ee637786ed14252ede5b18bb90dd62eda890cd0307ae32fa5b3d0b30bf12d8e3b5876916c62da43748b66a23f00cc1cb4b0f8ed2284c58786ed15e14476305860914112bce5798b890c0e2e123c7c7610f0a1e3c41187c910421f9c3fc874309d60f442af50098a8a1d72583c54b094d2b9e5739009160d446e0628088a233045412c81fd05ea029a1c3c43b03ca02021c2c3850ae60e1a84dc4292135445e218851f0af518ce3b38632a22b043c0508100a227071431851118d0e1494397510f8ed60a3c33e86e0a20f0b3438e455d8aba155c049910701d244363cc8784a217132c2a4842b0af544262e3862295b7157c56d80ec897f1d9425f855e81bf041c15f80dea20f12ec04980b281c3042c28c80e0a20b041c16480e0a2071d8c289866b0e3d4406328833308d2114287fc07502a600a287ec6550e0d43ee0d28cd6a003195c80047838f061f243e750f98a2a1dc287bc8050f031fdc3c050f583a2109c03450f38b2a1642509c7690ed6284450980048eef198c1978776a1e3061462e50ef8b0a1a323bbca090ed61da43af80051422231449a81070bb21dda7fec1090502131c0598ffd0d9543b640e87958fee1e523d1c64d0b211de63bc87a2a1cf16642fc4a7394121db43b48b7f0b4629ca644cc8919fe091465247df90361dce3b987df08c54396166851b21c7041c07050df8cb21ad23b8c1090ee142263b6876921114376328868a8f1320343c447c18f820c42867c4030c4142b68568310a10b1dbc3b48577210a188280dc789101a1df2806c1a919291ece41187b294131dbc3b48a07141200127fec8110f1b1fdc3c64ff39fe63222664cc7b034a3302647c113000930d62e3861a97b732f466983d719f12f3e051904e97431dbc3b6876b0b321a2c2c285f895371dbc3b48ba10b422a6a5d0c76f0ed22f3c5d04bcd8ede1db42c985bc95b71e643f64ad780de102252ac55f0f1220343f8477f88aa021a3bac7750efd28fe3fd879990461e62344c5c70c3905ae2c085830009047e0b58a550b32047c3b5876d147d05ae52a85990afe047c3b5876d0d1e08840ff816b0ed2329c34486b5153f08cc0f74a55823e1dac3b6868f044205ac3b7868b0b0a19342fb8a550d131a24532c0b9010d29563b7876b023e1db434585850bee28fe347822f17b6180208fc6010ede1dac3b485750ace1154234811f065e16042c38a09142617dc2eb8cbf19ce270c2538d0708fe27da4e1c76d0ed2193435987b188e21112344cc35194e0c9c18c82651a0e091c4c3411f8cc618043b6876b0ed21d7c1958327023e07a455182211482270c86e859515ae058c67b8c8f18be051454e8a9f14ca295428b82c304f61c7c33bc7b1041d047e08f846902d618043b7876b0d12261c5e6857f0b0a193433b85f715b628fc625c0b9010928fe2ba8567095628fc61e4bcd823e1a245fa8bcd188b1db43b486b497eb1db43b5822f17b316743464bcd8c021dbc3b590ed17b62b6a344c76d0ed20c9c18c826104c6193425286b2823f11a4300876d0ed61da42bb85750ace1a241c085951482)) (q (ReplayFast.packedGroup 6 0xcc3e38f3b1e66323464585cd1046091c120823706a605dc0bd82bd02fe0a6489687c30f3220043148e4b046611c423f847d0d3a2da478f80e91bb242ac1ab83cd06b60e5c02785a9084218c21a9c353088a1154883915ca2bf0f641a7515d83e2444e0ff808aa20f07ac0b6902286a706646458c8d1e7600cc238847f08ea11f434e8f1f06a60f34201835707360e5c6ec835b0a1606742d4841f21f318c440087f090471734646803303e607bc14c82a1053607fc10482011e7a193c87e847108fe43e478f8177065e05f40bf90ab06ae208c2158403000a00dc042889b03ae007c04050fd8d52112439a84df0e1d43e66458c8d006611c423f847508fa3c7c85583cd08060e6c1cb8dd90a16067418883ad0fe91f1e3e38185006605e40f59022a0f3168c1d985e28f8f061401986e70f8e05da82fc4df22a91e3e29d878ea0b70ba483c4ffd866600127fac10720fd208e083905a9033180c87e480d898243e2401d0151fe91fe63b391128fef1d947fe47f38ec6441a3e4c28b20bd1b2e3b286ca8d931d9436440db820e036a06ec10701b91d063b087408e871d843a1473d8ec21cf239fc7610e7d0196085806480cf042c03346c78eca1b1a036c10b00d901a608580688c5f1d9c31746358ece18d205bc109016d02c608480b08167042405940b5821202d238dc7630e351c7e3b1871e8e331d8c38c471d8ec61c72318c7670c611eee3e487ba8f2f1f243cb47a18fee1e823ecc8030fb11f4640187d08f5b200c3d647e3901a1f8a3e5c80d0f951fa640c87e88f6f20643db47e790461f9a2afc7f90abd1fc63f9855e8fdf1fc42af47ed8fde157a3e2c7ed0abd0c463e283108f871f0c18840e7820a039a074c10501d103ae08280ea81cb0414072406b821601aa076c10501d944562a69114a137150c84d50098ed24022888c76b222141c63b69070a13b044c84e5103858e440a87ac10b21e9037e28780dea1af1d9c86b515b89a242a2857c28b215d41a614590688103044404043a586620e92080c10d020119263b786488c8f1dbc32346458ede1912227c333089d3fbe3b38fee86af0cbc1ab4355865e0d52228c33308a1114e199845287530cc41d443a786620e9a399c76b0e651b963b686e483fb04540fe475d8ed21d72371c76d0dc51b863b686e08dbf1db436f46dd8eda1b72097c113025d04c608981308257044c095412d822604b2099c113026507e608a81f883ef04540fb41fb822a07ea3adc7690eb51d663b487588eaf1da43ab47318ed61cc2397c76b0e5d1cb63b5872c8e571dac395438782220e1a8acc5cd06a70cbc30f83530c4a0d6c2d447a5901a1e928aac7110e191f1e0c281ef040208248aa87c6a2af42ac817c3cd19270ecc1cb47c783de07fc0f982a105360a6479f864f0f8e111435486a70892115439a86bd09be1a442be870e8f8f324c64884831c9a40bc26f84e12272376c0ce831107661f1c2f287c9103e1c6a8aac199030a00cc2e690818766178c1cb8d6d8c4a0f3430f48218622157c84087c68f7b0ecc2f247a98c4a187a25fc0331d563aa47518ead097e05ec14c91530c53454422444bf9d5e3104621803322aa090411b8d6d0302061c18887bd0f8e208c3e488210f521fe40d68629088a112428484e30e861a8425f83d3075e0e5a6b6c2471c5e08dc1208eaf1882310c019817905320a6c6b68db9033a0c443de87c710461f2441087f9103e18a422284490a12138c3a186a10d7e12fc38d83af0bc918a66208c4308e211f423f84750d3a3a9419790ab06ae0f341ad839b0c5213842af4d6d9ada2e5c89c5155833200cc0f9829902da3b048a9c47108fe3a9485583cd0736454626f80d69adb11c423f913d1d490d661ac8d6d1eb23d6c75c8f5d028a061480c8123024208cc126800703fe395c6b380b901560224238914f88aa11126b6cd6d2257091409e4d6d9ada09148088173225535b60d18199048a3b7c76c8edd1b7e404414c816d1ada3b0635484490e6a137c89f4d6d88e211fc89e8ec886b30d647608f731d7e051409c8033034637ac09d8233049a397400180071ada02e48a5c0ef014d3b067608f671d7605140c2901902460484126800703fe39646258d689d8300cc760914b229b06140bb514b8066311c624817702f606040c3813d049608ec3da4ec180663bcc7605149826a44de00581229de7002c00147b586220a9c3da87bc9d83068c0d0819b03323af47608dbb1de6112489b8233049a38c40778b691912029c26785490806129a89bcec10b9a312462386a90d4e1b0c35f91370c9e3b0a8a2cc891c6144de39a803309be138c3878743053220840bc8823030e44b63de83109de711c423f913d1d6d0d661ac8ef3048a44b277cc3110f921f1a779c2451df23bcc774813d0b9a068c6e28199048a00cc8088299226e137c89c8e3b09061aa435387350d7e1c3c3278efaa26f11241cd8483079a322471d4359848a44b489b83591dd640448a2813ca28f03bc02d5145853206640b681a31b82451426f9139227e38dc39a86a908e2122489e8ecaa28b068c6e0819900660e6c1e6813b02963ffc6a54359848a40441ac914382da04f28a0c06f00750d668088299048a44b401981770332068c1ac8dc72282137c89c8e3d0906027407180d8a28311241cd8483079a322471e43598066) (q (ReplayFast.packedGroup 6 0xf941cd84df2275466e2e6818519151c8e0198722a323137c89c46a580661a92314c7d90fe10d2601991910c520d243d68ea486931734019818519260f341a4838f089118a68c88f33006618a48c7902f06a918a6019818502f20a643145199899a1b828c7c35b06f6463a8cbc7b70f7d46567f7871b102e1ff28c9c29901a14646799803308fe46443918ea4a32311c41ab835b06f600cc391918fa2ba350a8c6c26323170a1c0544f338c061754799800ea313050c09c4f338c0617541c6843f0d2e1b9c1ac8033056a3cca8c3c299046607f28c2c1a302ed460e08a9086a3030d841a643d387a61d0a8bfc06f005145f605c802aa2ab05e42f2829922a945ee09f812ea2f302e401251778012000a8bac0ef00b145ce0408036a2df0ab48b74cbb8c9e1734387870d0e9e1c94196469588fe11d423e8cbb19720ecc1cb839909c2110419e8343082e00243f8869506e145c621a8080a2df0acc196516d89b602228b5c229026545a614c8178a2cf07fc095515d8766002419f51538766117419e50fd813e021287cc1ff03e142061b1834c9e7b08843424f23879a1aa478ac7350c4535b60bd82991e6532362e68c8b806605dc0cc90808f53001c091478f8466431a391c3b300160d0c360c44107311a960bb83970bc606646b6462d85b21cca22cc3cd06a90d4e32787230e190d260bb85e3041f06643d4404f851a0cb2007c033009e18b41078f3b1d5a0d4c0078f11218e1a14119821f16023cf2007c44500660d2480384e109be0e5c1e68c8b0dce116478f83d91bb2458c725824703e61aa4353809b00060d3415086c10d86003c25fc78f016d116622c845d1e790d262228449071e117479e84591e3e0d841a444598b9a0cbc35243539e7617346458c8d08e211fc23a847d1e3e0cbc35290ab06ae3cf41e6835b0d7e16bc2d4839b072e107c0e784e121f1083e316820f097d08de22e8444841f3cdc11b83531e26083c3428233043e1a9c35f8f3e86a708dc79b844508aa1164726824703de1a9c0ff86bd0d7e0d4c79f44598892137c01981211e420ecc1cb83cd07b2458c6ed43d38fea20aa11bc3d31e6e08dc22c9079184700cc3d6c44500060ce41a644599e6e0f4c11b85cd00660cbc35283b3072e0f3422c86bf22a60d6c1aa44599e2a108632e8420846f00cc37384450892137c27184e122ce0ecc1cb82370d7e116435386a1048e09043b087431c86308c41583cf0fe908de0198449088a137c8b383b3072e0f3427084e30b9a3c8c1e782371c9e091c3d642378c9e167411b8c2583e205e40ff817d026508de22484df05320a6c15090fd0e1a1c3c12382370e221cd46128c2322b93c8e7218f23048e193c0f9829921f9459e2e6832f0d4a0ecc1cb83cd0f5a091c8b2c45d1c9d1eb62e681f30d520a6439a870b0c361c4431285de87a73cdc01983d3024241e41d99007072e137c1e683d922c6373c3d690c70d7e08cc3535163991244e40cc9161853205ea3d6cdcf1bba087c34243d38b9a3cdc01984450892138c270812107660e5c1e6916103e607c40bc817b048208dc0ff82c302fa06040cc8c890f5a0f641e98c7918ea458c77c84590abd1eb65ff8bfd035a1eb43e151639e461674099516180660e5c22484df05320a6c150913922c21afc35386a103d61cd433787110e15458622484e109c6137c8b183d9079e2ffc5fe8ddd0c9e45828b1c44909c2138c26f8c7918ea3c8c6e8864f07a64586386870f21fa1c4439a823722bb177c350862b0d8220828acc17d0079454e35085a90e6a189430d4f3788fe3cdc0909078a20f11048035079990e3c2279bc0331e6e07c40bc81ff02fa41b60898133207b16040024f37853200cc799d151200512fe0278033087e1b9c75784bf0cba173415a90c70466454c87e462d809e3aac3168f0f190f0874342c65d056a07ea316cf33009e3aac31680331e6e111422484e3190e321437381f3048208dc0bc81f10302061c3428ef90d4220b43a1462d809e3aac7998f370892138427184df088a0a640908f1d0c5a091c724913922be375a79bc47f02423c723e3c66b03e11a96089864f207918b614d82a105323cd42e68c87190a1b9c0f786850d4a1cd43a1870f0e1620ac416864f0e223cdc10184591df21fd40c0862d0bc11a160ff84550d7a19a479b83538c9e167434841218226421a027c033009e048479d8f110b9a19741a98421856a431c11990fc86a7197408a85cd08e211fc78f832f0b2242ac1e6839b09be110415a81fb0e1a07fc38886850ce63cf2090c04f00660614210823302ee05e40cc82e506a61f1c107829903321b9c88381210f731cd4350420fa18e3c4a090c6bf0d86083c83c8120841f0aec15387b920da083a3e3d0c71e1d0d4e14c823308fe120c34e83530f8e4564789865d03f94566238902f22b110860c2804f006605dc0bc819905320d4c21086a70d7e3b047898f3f0cba44fe11081faa20f173489f862309be0f341cd4421830a00cc0bc829908fe120c21087c6904707fc81147c798f631dc7218f090cba07f40fd825904a607fc0938121000e04fc6ab821901720cb403d8024884311f423a8471030a00cc0bb817905be410481182990dce07fc15d84210f7719740fd442198e242ac1e6839b072e13841d782a70f76157a1a9cf0f0cba408c0ff81fa809f) (ReplayFast.packedGroup 6 0x1f3e1bd87cf21fe191c2168354a3bf45747ff8d90a0eb41d43a151dd86de45728edc17d22d1476610f81f8a3af04840a451cf8c3e46e60f2805ca31f05b48084c61829217341d98c7718f600cc1cb8c4fa00e0f3426f861f0c7e31362cb80d722de05641118130844b056411290948f9f165c0ad837b0b8108ee238834e8293463c0a491cf047600cc8dc817702f606040c382990766414c1cb900707ae0f4426f8c4d189e3184302865b234e114423884550d521a8419e91cb05ba09d426180091df21f3c1b851b98476463c0a4865b239e00cc0cc81a907660e5c80383cd07ae137c6de8fff1a8e00248dc91caa3ab0e5c2ed860ea3a70f3430590ab08e21aa28c7c1490cb6473c11d803307660e5c80383cd09be474c0bd905305323184302918f0cb6469c238849b0d5208cc126824503fa38c28c7ceab231e0d528e9d00709be00cc1cb83df079a06640d28db908a211547ff91cb0bc700246a14149a39e08ec0a485e31d9600cc8e8c3d71925178e8e781491d5208ec0d291cf029200cc1d98c9320a60f342f18ee6a39f00cc11d81852335473622c839aa3970ecc1a151c3833205ea8ddc54b0eb9458e387870505a61cca8aac2d70e653c5614486e097ef0dcc1aa47db86c645722f1c35506b60dec8e5447583fe02121acc13d0276068435486a709861d0c13f847484d725e4133c26b062a099a11dd1c30bc600cc1d98c9307320f3426f91cd0cb60d641ec823b2376371c1ad83631aa201bc7ff80290332092e09f8138847700cc8e18c9306b20f641e791cd0cb60ecc1cc84df0a5e0f342f185cd22aa06040c38f15048a093411d824b04660d7c26f83b30066469c238834d06c21f6c86391631c611f6e5fc8bf71042410c28685de86b3473432d91c300660ecc1cc84df192614bc1e683590bc63b442e691550302061c78a8c4f189a08cc125823b048a3be475b87db03fa114414c845520660cf420b83e49e2b17348d384711e2947368e183590bc605247758ecb0b9a00cc64983d91b820ecc1cc84df079a473412691631c6d0d7e1af8477069947361ec8dc1079a04f423e8199068e3ffc8e5d15d1a95402e26f900a88fb11f409e51c9887200e28e3c299202111f60cc847ca38b066464451c386b2178c0a480331d523abc752865b0b9a0ecc64983d91b720e6426f845122aa11540be83430012350c8e0c06f006d46f6238834ca36314048d343598bc646f41d9803319260e6426f83cd029217541aa835b067a457422a91b1079a0d54197838d0dce1a5c6a5837b06b13c5609e86a903323c528dfc14b027546f62f1814900663aa432d83b319260f341aa839906b6137c8ddc33d23731154228519588ce11422f1c0330dce061400583b3073217942f1833f0686049c0918509058e19ac8ca51b7849a09146d551b5848a34ca8d9c5012363196c22851af8b8216f414986e0a35b065c46551ab886e13441c051a98996113a1acd04d06b1469e32d8452a34b154406a51a380e200da027c0d701a6021c04582ad05660434027423d8b9a08f28d0c0330005467e0ff81eea29310cc32350f3856a035a824c42d0c8d310e0ed803a988304fc16f44bf972e1c2216fc6270b5908f632790f282930ecc11e82df0dce052425f81a500660e640bd872389be310a25fc0330766324c1e6839909be12fc7688723188240be0bd8c438532035a620c1990346371c8b180611c7a038c04ec24d01391c8e1d9839908e2110482483db86b60cf216fc23d006606140bb817905320ecc1cc85e509be1c4438487350e464524354423d829200cc37382df1d5e310462183b319260f6c1e8902f073238bc2708483088a115c22e87ef0fea202c40e919f0c4e181435486a1047a1b2a8cfc5e30bbe061c38d42df829200cc0c282df233705dc1d98f2285bf06142ea8033001e32442cf83b322ae0b7c0bb5157830a4516019817885bf0b7c005812702460cfc2f182bb04ee07042119042a287075c0da50538066189c306839902f6177c39a84df05321c443844c618bbe1834385c7110e6a1c2638585850e1112fe23f834f07b2371c1e6834d18c200cc26f84e122c638f4126809b027a1aa4353813b088a130400b81a104fe12fa3d4c1430f5141460d4817689c7138c1ed839aa05f00cc1cb8399079a0f7c26f91631b711cee0d3873b0c193cce1eb834e9e470e5c30485e2991b001c00147b583461e3e126813c8693091479141499e660d240a483b5806635b20a4cc8d030e06048cd85cd034606840a483b5049a026c04e86a90d4e0424140853f01d61d842d9c7a106210ed62e6919b191a05240cc818703020ed42e686e70f6a1e3c23e43b58b9a466c0a481a3033200cc8a185cd065e40bc1aa861f076a16cc08a90508293068c0cc803308e211fc8ab8dbd192605241e68fff1a8d3b0601980031d820a6482951439c6636f4649913b879a32223dac033069e0f341ec83b5033204f40bd8245049608ec6248c470f693c8e8a181f2876b188c39a86a9048a0ed223ecf23069d11d6365880b104d0ed68a28dba875f068c09e414988fe31342418e33189e11f423a8471006644ec0c0818702920e5c80383cd09be458c6de8bc701ad05261da83af233a04f409d81a1029220828cec24b0476208289dcc4d189e180c019817902ee1a9414c81a3076a0ebc6de87c50fa6)))) (q (q (ReplayFast.packedGroup 6 0x2c5e019876f0ed617245b34b11a23a1dbc3b687691622181458b4be78aee1a242b38c4d080e15d41c08c7515e62f9c63bccd306c232ca5f3c5750aee0e043448567189a101c63a8af300662f9c3b7876b0ed231dc63c85c91ffe322c0bd8177053205f4383857f0bf1322e2ba857707021a242b38c4d080e31d457981a919160d8460a4c79999a0d846804c778aea15dc1c086890ace31342038c7515e62f9c63b8c8b15120f7c63c4c8b8aea15dc1c086890ace31342038c7515e62f9c0d48c799ffe301a63bc5750aee0e043448567189a101c63a8af317ce0f5c1b08a8903523ffc60a4c758aea15dc1c086890ede1db43b583210632330467c836118ea3194089859b18ee0cf40c990370bf204cc68585c9043a343c65482b7054a2d543328b5298ef1dbc3b583ab032617f263ac68919820d840058c7718ea342c57c876f0eda1dac091812502fa07fc87785f898eb002c3b7876b067e0d041d5845508ba17dc676858518e931de005857f0b32342c1a0845508ba33b463ad1bd089d2be60a28c9495eb172c1e283a495e71dbc3b48af3223a2bd43028af8989b1eac3e7c58320ad1eae3b7876b0b960f142fb46898ede1da4344473b8b264352361c6190eb91a8614486e289c719748e3442183b2191a1e8c149231e02721b4c35b0b810b7e01991e6833f0be40c3c28704c502760a4809d0b2e003c301803323d2061c64983cd07ae067c0d3c1a506d1067e2ea8dd51e361f3c1aa8d5b06b645720c3c3b3200e137c0c38033205d061e1d9800f200e138426f803319260f5c1e684e323d202740a48199034a069c0cf8f23223a18240c385df0ec60b7c63b8dd100ba01c462642df8c160f441e691d321560d54238835b06f61114350915d08ae09d45f28820813b003c16f91e90066475c1d98c93079a0f5c04e90531f3102760cc81a51baa3cb48ee809c85bf0b7c0078149006610840d2817702fa47541eb86c323de04bc09f83b3026e414c11990c71e991b0e019800f034a05dc8ea83cd02f60a648f4814906d215f42bf90ab06aa11c426586c3172e1c3a361c4710c061a5c39a854b0eba183435484ab0602189c64491e08843003c0a4803323ae324c1eb907888170f5c1cb42df801e052401991d705be06943d58177191607fc0be813f02550b7e019800f09c617548f7919b027e313c1eb83d11e3a31d463c840b23da0b7c2d583b30bbe1cec0c0818706d61b0c2109006a3370524019812f02fa466a8f7c1490b02323a8f6c033233547ae2a784069e6711fc79951e980660f7c0d491e7a3aa05da8f2c1a306d1478e122813aa3bf3c4c0d18deca38f08740fd519d849a36aa8bdc17d22f5003e0078149231f044c7fe51078a021c3a859c2d503a60cb281ec70f0e0e14848aa4f3787ca34e681c8632996f1afc2d74cb5822640da645c245026d3186089903d025d308e22e86728f5709140f746a582ee05f4125812e86d3092c1b443b58866192a1b4c033216604ba007c00f07690d262378086801f0524019819923ae003c1a483691f3a3cbc0d18e1319260f348ef835b06c636440ad917e86db077c323436983320da41b685cd0292165c3d586a5027e056c09d8233218e1f6c6b446a58b9a1a923d5c245027604fc352c12f02fa322a23ec24506bf04ec09f835e86db00cc8838dd519260f347ff87db1ab50da62e681490332165c0198cb7196a3c6c0d1819b1bea0ecc64983cd0c3e401c352862502fa061c2ef8fff0a1a04bc6bb813f22ba0db41b4813b0a5e46721a4d1d7069211f423f8c228d2b00cc883447d83323c840d1869486bf467c09843498292066400785cd0b2e0d7c23f915f0f5643fc23e834f06920d6c119824d079a188c39a86a10d7a170c0ad90c718c232241b18d3298c30d8c68f47ab88fe457c2e6859f03320d3c1e686230e6a1aa435082e504ea0ecc3528181088a06b422b845d0f56202c365435fa3ae003c0cc835f18c205242e691c7189e0f34812861f00c218fc08683b3200e137c6264c4f8066324a1afc1490332173401980410346421463b83b3189e324a007d1d7001e066401986e71e6e463c0d1835f23c6324c1e68c8923020f34244834722ba3ffc69c51e3a3c6324c609c3cd1ffd0d7e0198e0f182630441d98c9306c20cf41af900707aa0f3c284903fa07e13a28c7d107231d478e3ed8d8ca31f3cb46ea8c9306c20f348ae809ca20f0f646494f37833200cc7cc8c93079a3c6c0d18df51ffe47746bb4ec1846604ea210c50d1041084e0be8178813b3ffc6ad400f842606642ea8421001e068c34a834d069e0f347608c8900c2038c04e83611d1d3b061b08e1c8d2b00cc6fd8c93079a32240308e6d01c60272210c21303320524019847f090639b479b8c9303460f346448dfa86b302e401342138baa003c0cc835902921a5c34a8421069a0d3c1a483cd00c2322407180f5013a3b0434290c7042609a2760c3611cb5108634a85cd084200cc64983cd00c232240718349013a395234ac03308fe120c34a803319263b041e6836f19123ffc69a4ec18766441c19e43598baa003c0d1918f238e0d341a783d506c20d621a4c24506923b021acc6e723c208dc1ac51c78766401c26f90f301ae471c6f1518f8346173423f83b3200e137c87986a5231e378a8f0c233048a431c6f4409d8906027287fc47f0699) (q (ReplayFast.packedGroup 6 0x6d40d985c714e52a5e3b7876906560c642c48ff1036a29ce201861a94e329cc5dc8a9894df1dbc3b6876b14de2ee43748b7b16fa168c5384a6f8ed62dcc58685a3152e1bac5374b0d8eda1dac5e986eb16e92c163b6876917aa2ee45bf4aeb86560c640da47778eee0d541e691d515d52be63b7876b0b36436a575c77715d60cbc626876d19be1afc4d6800495d7313457c8aeb19b12be62cc90d30b321b9c626856f0ace0c8418c850515f22c345824af98b321b9c190831915f22c3652082b695f32ee43b5876915f12c163b58769169e2e743758b9a95f32d5c3748b548eef2be43bb4b0380160d023bbcc4d023e06645758cd9160605f40c9817702ea315400082a5024e32840ff86530eed2c0e3b7876b0bfa2e841d5845506792bae08f819915d52be6626876f0ed22be466f91d5079a30d480b4af9823e06643b7876d0ed61da435f8ba3174a1bac0ba817b02fa00042fe83ab067d29761b08cc094b31dbc3b4832b063206d40d983fd0c3520663b6876908e2420c65e47b18ede1da41fa861a8f570d841a5468986c20cfa08fc76b0ed21a2440c832f2336047c2e58b0d0f56164c3d885991a1629646898af907ee29748e38c1d18b2345257ccaf5023d29761e683f7238e2b9a52cd00119de1da43b686b308e21dac19583270892137c3828c9702c6069452c47b1a3362064344876d0ed22be43d88d0d20021acc8098cec8f63297440c919b15f21eac2c986630eda1da467f90010d66339467d87b094bb2fec40c8af900162c0c093812303fe04fc0a28c9b0cc615d42b7900108de320c22e8b0506820d6c52e4b03823e1dbc3b58b1495f32fec08f876f0ed62c0c57c8b15226d2c0e08f88191606317435f8bb307ee300262ec7ab0b26047c40c81a9182a0fdc57a4b038f56164c40c919b023e172c5818af50ed61da41e683f715ce30546808c59805e2c468b087069607047c40c876f0ed61afc5888bb315ce0fdc5818c21005e05dc58ac17d078a17f2581c76b0eda2c545fd800b0cc6047c2e5919b0ede1da42ba856f0e0a13f41ce846f0bfa2c0c0be866b024d2fee3d5859310320cbc8cd811f0b962c34344876b0ed20cac19383210632319462c8c6b18ba1afc5888bb307ee2fec01781a902f62b9c14c870718d91eae3d5811e98b32064197919b023e172c586876d0ed240043598c59202711c411b4b058eda1dac5824f2388ba110a109c90d122a181c478411f8ed21dac8cd811f0b921c1c3828567019e084c40c832f0d121dbc2bb80050b0617dc2fc803500b210346008941188b254c302894c823f311408f8c6f19c2319e00591a0988b206408f82130b360cbc8cd81130b2217246228ce100661dbc3b5832b064e32740d2817702fa17f41d5812f23ca0e5c0b48c131841311686a813f18f63272587c03302f644741cd4213823e466c344876b0ed2335c68785c90e0e1c1414c84df04252c36089859b0b21084e01982130ede1dac80985fc823f206419786890ede1dac08f8b0d18ca2be489b817d000a16242c185f895f31a2409f8af922b92c36090881895d72bac019876f0ed6401c576caed02ed2bae0198bb902f51cee3b58b730c0e1cec5754aed82fa3c8a3bbc76d0ed61dda56ec8170fd9047e08f8115231d2a6e08a8ffc9517435c87b90f48eef1664346473b8c0e2c3208fc6e706420c6415b919b023e1ddc62282330e751dde6578cdf054a47b4576473ba3e647c4650411f8642206434485770ace0c9c34b8737023e47bc39d82311536261c5458777216a126c5b4840c95370c9c18c82628eef284c373832106320adc3b685770aea15bc2b3846f0a0a2b7488e8b632272103239dc819065e466c2cd81130b221b9c1908319056e1cdc2b785671ffa14148f38b0e823f466c40c832f0b32047c08990cd0b21047e40c919b0eda16643b5868d0d1615dc2ba8c67023e1ddc041873b153600d4012838aa3df1cdc373832106320adc3b48cd9219647ba576caed23a9270e3458455138547ce8cd8819188a1da43b686b308e208cc8008be7194647c615281f2a3df2bc48f6d11d23a9479e2e4911d034a32748ea8c8097672c443b7876d0ed22eca8f0c1a50279475e3028b12a3ab00cc3b7876b072e0e6c1d58bb9042617f256fcbb902f12b7656f8adca3a7413c0444add95ba2c0a56fc6650cd62b7a586c6eb16192efe64e8d17048a32c2548c39d0a0929763b7876d14ba181c5df8a910b4e2e2a67dcce508ba33ea574cae915db1dbc3b48aed15e1319e3b7876d06560c9c0b1816106f616f2582cb03160a2b763338adc94b334546338a58a38f06a460e4aed8c0a2bb28cdc58d231f421c40c515d8e7633e2877c4a50d71407e375901ea0f314fc81bc79901d12f9e2738448903320643448c4d17ce164c660907918361db43b785bd0aee159c2038fff206d41e65cc902c980f0f7c1eb8c06980306a40d28c0090331db43b78be70b2616fc09f881918f7069409c481997ce164c3b7876d0b7a40dc2bb86890ace31342038fff103231ec1eb8c0103522a2458b8c9ca06f15dc2ba8382903331345f390371966164c2bb86890ace101c3b6876f0b7e0cac193902d02c23ffc40c50378eda1dbc2c9902f8b7e16f42bb857502b60e0a796c1a502ed3c8e1d585fc9ab7137c14c870899171df43c480b698eb1ba45b3c0330735) (ReplayFast.packedGroup 6 0x28042c885cd1a1a116484b81a5193529468068c1a949f0d541e6911e949b0664522c0330ed61da40bd8d5b073512fe3b5876902f60a6425f4739872a047c197876d06560c6438b81b52186253c00247178ede1da42e6861b0ede1da41958319080617340d9861c8e13047c195832706420c64684818518d911360cb8036872b167c2d085a7089a421c38a87690ed60e5426f87090caa3fec38247158b3e0dac63c470986d6167c63c839509be1684504876b0ed21c2414c87150c9e19745d386bf0d3607cc65547158ed60e5426f87690e120a642d08a09023e1db45d386bf0d360d8465f8cc319661a340a481ff154607b464f45df901241cc3a0444d8ede0cac193811302c624321cac11f072a33541ad8033239a047c56f43958b420dac22685df0bc20ecc2cf835b0ede1dac5e88c77066a2f041ab847108960e54667444d86d6169c2cf844d0bba178438a83b3226e293a38ac76b0ed2161c197858b18ee1c1c2fec03322d117861d98ce0889b401c08f85770ade0f2c1b58ce10b420d6c2cf876f0eda1dac5d68c7706ae11c41ca8ccf0cb64004225868b14e2337a1cac76d0ed6110c7918455205233621b5c11f0ede1db43b5875f0aee15bc2b386e706d6282456285e10dd61ba438a87170e2617f439c84c307962eb45ad8505019e2914528853f089a0e5486e8cd8872b041c1ca841720fd11363b785770ade047c1e58567175a1414504876d0ed211542268b4f0d662eac34c8cdf068600041cc4739823e1dbc3b685770ade0f2c5d745fd958a1784389836b14121bac373876f0eda17742fe8b7915aa047c195832106320adc0cb8aa3160917f61b585e1158a1c4c504876d0ed6293439c90e907662bdc2fe8cd895ef2b142cf85e10bba0ecc19b8c77024e0cbc527cc8f18a9293656285e1149e130c20e87150ebe1fb48228a4c949f0ecc5ef4a4d8ade1b9c2b3835b06d62b1450485e10dd21c5438b8a4d0a0a1c4c2cf876d0ed60ecc63b8cd90ca21a2c5a78356949b1dbc8718a4c8bc32b141b58a090dce1dbc3b6876b0ebe15bc2b38bd709862bdc2828bd10a62177c2f0841d0a16293c58ac107059241fa587c0e90ef2157a582c3b319b12bde1b5876f0ed6280c7fe4ac586d6047c3b7876b19aa2b145828bd109ce2ee46738b7b161e2bdc6834b0f8ed61db43b78bd714121b9c08f832106321afc34d8d0516921944847868c960b1dac3b6876f06d62b145eb8a090dce047c2b785670a0a2c1468386bf0d3234145e58651169e1a2a582c56f0ace141408f8af7a0022b7e1b08cbe958b047c66a836b09ca282254ec47108912836375811f0eda1dac80f81f11a0a17f60ff864d0d19139601986e90dd6047c3b7876918ea0f34587817b153a340a1b5c5fd06b61684506811f158a00cc5f084230ebe2b7c28b8af71a061ddc0e58631100a0d8465f836b0fea13948e64af7823e1b9c2bb85670c06174c57b9121080e31d45c44af7823e00cc373876d0ed20c8418c832f08b231d41cd8a0f09be139c2c88b0519ce197c15b4adf8066047c1cb8a73079a0d548904ac58b42189c2ec87130bae2bdc3758adf0dce047c3b685770ade0cac1908319162a0adc551819707962b1258ac11f0eda15dc2b783cb16b92bde08f85770ade0f2c3004adf8eee342a506c5fd0b42047c3b6876b0aee15bc56f8a0d0bb62c52539c76f0ed200cc88f9007079a2ee48e18620941b1db43b585a1141a282c2fe811f14e62bdc68386571ff6164257bc5a10bfa2b7c0e5876d0ed61da45ee8423023e15dc2b787390e6e18c44028af7162b0f2c5d84af7823e2f843af836b07621fd256fc76d0ed62834505876917ba047c3de8a7315be341c39b87771a052b7e373811f0cae16443bb85d294e71b9c08f876d0ed615bc2b38ce70a0a139c5e9477780662b7c3b78769006605dc57b839a8bfb16842d286e706b6167c08f876d0ed615dc2b783210632335463b83cb065e0d5c2fe8bb10bb60cd45e18b4f17a62ee45be91370cda315466c8aa3056d17f608f8cd50eda175c4de8004823f17f46268a730eee047c54b8c769623002c1a14af9879a2bae1d5911e94e71ddc1ad8bcc8eef047c54b877714e631346698aeb189a0f3458a8bda94e7047c3b7876d0aee15d419583190b2616fc2de8a73070606d40ad8b1521820f341d590c9205a3142576c199100700cc0bb477790061ddc57680d70eee2d544018aed176e07a4626856f0ace40542824aed83d21db43b4832106320a6415b865518521ad2401c77706420c644018af9056e04547fe8aec95f30ad46268b111941200e3bb8b55176e2dd4401859f06560c9c57c816296eb047c0cc876d0ed232c432c8bb51939200e5db8c4d0eda1da42b7856714de141480086570d66127454d880296ab047c19583190b8e06d25a7c56f0ace2c5e225850495db29cc5a14aeb823e06643b7876b00662bb41cb47778eee17f608f81990ede1dac019817702fa17f41d58397079a2bac58ac76f0ed230d2588c5c9023e06643b5876900662c5c2bf8b10961b16642c84777989a1ddc67085c90ed61da45868ccf0cb642e2586cc4d0b922be462a800b189a1dbc3b5833f06820eac22e85f70b32336254cc5c70b2129c635f8cd88eef2a643bb4a6f94de29c254cc5750aee167c5398380952f2a5c8434a73823e1dbc3b4832b0632))) (q (ReplayFast.packedGroup 6 0x447a4c3c81902d60dac2e9832b063206d4522898702d6047c3b7876d0b7e40b409f8cbf18a2061489b4a4586560c640da876f0ed20f347fd861a930f29d43bb8d009033174c3b787691032409c2e6861d03320f34522481994b620640b5836b0aee159c1958319080e06d4644805d15e629d44c34af382d61dbc3b6832b064e16fc2de802102c1296e2e985770ace102481381b983722bcc1958319036605ac08f876f0ed629448168aff14b632fa579c5d3180e2e6460d41b98aee159c204816b06d6174c5ed81b890332b8c089816b06d61dac3b480051ffa161c2c58ce510322b965cb870495c705ac3b7876d205d2b862e983cd223e2a5e08f8cf70766174a0dcccf9023e33dc1958319182a06e40d48a9694e3093409d4987930e174c0b5836b14e21dbc3b685770ace101c54b8ff32056332254bc76f0ed6296c57f498782d60dac2e980330ede1db43b483cd0c422f6c2df813f130e33240bb498787ae325461b8987027529c608f876f0ed233dc65f8a71079a18848904a7182d640b252dd11f0bae2bea528cc0114a1261e1198c3d049a1ce468645d3930e2a5c2e949878ba60664640816b0ede1db452d45d3990205ac3b7876d0ed2261c2e98cb306d6334c0d285bd19ae0d6c1c486208ba7174c4c38c8121f61dbc3b490ce930f32040b5876f0eda261c52dc36b14e1261e4c38cd7023e33543b7832f14b6334c313894d0009296e640816b0ede1db452d4a7199a6296e12585be930f174c0b5876f0ed2188420183cd19660dac8168cd28ba73204607898719c2174c6508919854a40ca2e9c98719c2320460781a306560c640d9811f19aa05ac3b787690aee159c19081150ba6187466b840d14e21c4c66c8aa30ca631540cb8591030a24622e9c987181e32040d1811f06560c640d9876f0ed2174c842862114b6333c09e900119be08cc1268ae3093630b252dcce102d61dbc3b6856f0ace10fc2828ae1027a08cc39c8cdf15c60d442de8cd314b604e2570c76f0ed6282458986e91615261e6078c810ed61da44c382b50cba431c38382330b9a407466b498795c232846408c0f03460cac18c81b30aee159c19385850b9a335c20689871776098a570cca1181e32040d1832b063206cc3b787690aee159c193861d19ae10344c3823304c607cc14c8bb6930f1db43b489872132337a4c3c76f048a2b844c3860515c92ba63b6876921dd2b7e24d845295b308cc35a4ad5876643223c1c78306e12b1622e834094eb047c8788cf6809b00bc0264a7194261dbc3b591d715fd297650485d71425293e0ff84550d1d29363b58769224d26864d08b50941b2d9457449a1969618145ab499f8bb617645af471588d2113a272c3d906950e561ec90c487130f341a5436b86d60e242bb856f023e0f2c1ca85750aee167c1c083b3133e2684002438986d61c542ba85770b3e0e0408f83891a0a0e541b5876d0ed61da42b38471141a0ccc52686b31a0e1afc4d68ba5174616442728d090b5e1734890813f080e29d2526c11f0eda0c8418c86570cb6197c6838d09056e329c35f82a516a52836238811f1a0a1db43b587690aea15bc6738bf3149a11bc22e86b30caa329c5c68b91171e28346844a4d823e2d0c5f94715823e0d3465f438987120dac2cf85770aea0e04869811f0eda1dac38a868b08aa2fd45818c5e8e2b047c2ba856f0ace193432784a717e634242828b7087130dac2cf811f0ede1dac2bb85750ade0e241e583810e2a176c2ee8b9e8e2b1dbc3b58b810bb22e0a337c47f08890e261ca803306d61dbc3b485770aea15bc2b38321063219bc2c2864d0c9e194432984a70a0a0adc0bb81990c3a101c1c4912316de343a337c76d0ed61a2c22a839506d617861d9833c8713167c2bb857502ee06642f0838915e517860cc8fff18010e561b5811f19aa32cc1ca83cd0bc2337c3b6876b06560c845278cd7204a1734670871519b21c4c35f866f0b5e07fc09f8131032e31540c28ad88e2b0dac65985e119be047c66a8395079a1c545278cd70ede1da43108a4d0eda1dac345845514ba284c2eb833c94bb066466f8cb3190204f434f834c949f047c66a836b0c4e293650485a90d320d3238ac11f19aa1dbc3b485850c36335c31385a914121afc39b8cd90c9e33822f0c395079a32cc08f8cd506d61dbc3b4856f0ace0c8418c85e10b0a195432c86570c36338415b850519ae310453745e18eda1da41e8d1bd0d650e561b5834b19650dae3b787690aee159c1ad836b07a20e542e6861d0c3606641e6840900aa29146598c8106ce2fac1258028872b0dac1ca85770ace101c2f083d10b3e31dc5d98199023e1dbc3b6876b0e2a44843138bd70066414c2ee81768e2b29345d945e186d629721e8c71506d70d6c1b583d10bc2293c67045e1823e178468447398eda1da486f4717996207bc38b8c3f06ae11c425286a71a2d1c5e0ff876d0ed612fc68a868f0d1a115432684450906345a25fccb1065e08246478c6e87a30d6c38b876f0ed2173430e835708e2409420183cd03320f445228ccf181e00bc25f47178e2e1ce41ad8459189d1c5e1ad8cd708b21ce484b81a519010f4638b8739072a0d6c53883d1001e335a1e8c62708b20d5c84b85ab08e21a9c09a83d1190129c638b90010e7229c43138d0c94e31ce4197865b20020e541ad876f0eda) (q (ReplayFast.packedGroup 6 0x198616e826f0f7d18ae28d85dd0c43438c876871c8c0309ec33386c68b57072c31845a98a960bf435887588af7052c2d7457789b61b922bac5810b7d15be2c185be89ff18dc22c84bf8602186a22cc6370c3d0fde28f852308a10f6e01e803903ba02021e8c08b010e0a3482743a38c6e17ea1d0c45d1cb1047e08f90b2809f047c027439f823e32ea1b5c11f22dd0cb608f91168657047c8854321823e1f2218cc11f0af506e608f832c826f0cc4647411f826e047a0c0c5030751047e0dc811f0ba2293208fc11f026f06e42c69056823f06e43b78769023e173c52c861c823f0f6c0c0811f026e340c1b5832b06420c6465382b7054a06d45064181823e04dc1b5832106320f6c65382b7054a0602193c2a502f5060608f8d0303720cc40b5876b0ed20cac18c81b521862bc449d8aef0dd216441d1873a826f0f6c09b41758662413209bc13706d606e4198816b023e1dac3b4832b06420c6415b818102ea16440898197123e24d4375893082eb04dc0dc85cf06d605d43898d0b19521db40b5876b0d1a07fc2b3836a82eb04dc0dc85cf06d632a4152832106320adc0c0811f0ed60cac55a81970de21dac1b582a5156a1db45be876f16f6284c0dc85cf17c605ac3af84df0a620c9c5af850b083e0e7c537862b02521a3459081751a16080c10382ed0d8a20821cfc76b0ede2dec50981b90b9e2f8c0b5876d19f216fc0949035192a1a345908aef0336342c101820705da410a193c3ab0bc906060dc816b0ede1dac0be83f70b9e0f4465482a5030204bc22c8b7b133e0e7c1d08b6316ee14bc3b5876f16f610640dc85cf071a0cac193903515de40345288fff02d20f8c2cf8d3888b306e43b785d90bba28245ad86e907422dca1fbc1b9066205ac3b787690b22044c52c861d1ff104de1b581b9066205ac08f876f0ed60cac1908319026e2ee41fb8591022604540cb82b7123e265c2ec899a87ef16241fb4137826e0f6e08a83f6826f0dac1ed871314261cdc1908319056e1db43b48b93054a32bc35986b508e211643138607194a05ac3b7876d0b7e04fc1b582a5046604dc639445986d606e45b984ff1e46328a1edc36b02d61db43b5876907b61acc25f868d03fe11646578567854a07c222cc7690eda1acc30181b9066205ac195832706321cdc3008263036a2d041cf839d13fe16421edc16b0eda1dac22c84bf0d161a3422a81ff06d605ac3b7876d0ace0a9465786210e6e329452e83db0b79159e1b586f303e232ba25fc36b1a26432c37944598eda1da435a832106320adc1938261014a03421fbd05703710f460dc85cf1ff10dae08f8d0907ee0dac68a876f0ed615dc2ba856f08b234041c08c7907a233d4237845d067a2e3c2eb8b8a88b305ac3b7876d0aee15d42df85bd027e0e0c0ad84be87a30fdc666836b1a2a06e4190831907a20adc27f80d687a30d8408f8d0903720cc40b5876d0ed2045432f85910b9e343c31385a90d7e0f4468b436b95c60c84195811f08b2065c38483f702d60dac5208cb086d733d43b687690aea159c2d5836b0e2e129c68b8ad10d362b4a22cc3f708b22a8c65885770aea159c1c08c7915c633d42d5836b0e2e129c68b8233172916ae67a836b224911663b6876f02d616fc09f8459097f31bc384913688b31db43b7816b0b7e04fc5518c9d027608cc8448bbe87ef0fdc3bb8d0087ef06e41fb85cf1a1e116425f8af31a2a1afc68b8739193a161611991e0897f116408f8d0903720fdc2e78d0f0c4e28242c2816b0eda1dac65884bf1a2e1afc34d8d15233e1a3222cc11f1a1206e41fb85cf1a1e189c22c44bf99620fdc2c2876d0ed2400435a8cf504660dac68a84bf03dd0fde08f8d09037205ac195832706420c643d88d0f0c4e2bfc65883f7200233d41b58d15149e07fc104866118da16ac09f8130949f32c40f7823315d22e12330cd150ede1dac2ba856f0cce19a42378bc087ef2bfc658811f1a1206e43d88d0f0c4e282468b83f70cc21a6434d8ae319ea1c5e3b6876b088a293c0f7466187ee2bfc08f8d0903721ec46878627066205ac3b7876d1402164432885a919ea0d6c5df871687ef345c57f811f1a1206e43d88d0f0c4e0cc40b5876f0eda345435f8a010b22198457e83cd07ed2bfe08f8d0903721ec46878627066205ac08a85910ca6196468a8d170d7e11662d4835b06aa11641fbc3f7212e06a461041b9823e0cac1908aff0372044c0cb803c95ff15dc2b7811f07952bee29f82ef21492bde177874295e705ac5204ae382d6434a570d0730e852a862c4858d152f1c140678706951301bc0134a75903a29ce3ca90e294b71dd43c9477782d61dbc3b687770b79180652e8600948b0a0426386c9138718cc40cc801101d1dde1bd8bc48c43189c80245d3829604e21b5c16b0eda1dac32689c28373421c3b785d303321da40b5836b03723fcc57086208ba705ac1b58819037234042e985770ace0cac18c8777080e06d45ed8a888eef174c0b5836b037220646808a9714e506e60dc8ae30eed06e62e9876f0ed215dc2b3832b063210240d9862103711dde190832b023e065c0b5876f0eda15dc2b783270eee16fc0b083cb2281261e31990f700d51dde4c383210656047c0cb816b06d61dbc3b48a750eee0f343108bda8eef05ac1b588191a02047c67b85d3148a1ddc7f94a459542) (ReplayFast.packedGroup 6 0x192a746ce8d0b3638e27fdd0d1103d1e9e7f781510f4e201a7fcc8151fe71f9c2754ff189a213545444f23834642da6adc143024934e6005876c9a2f01bc0124d1588fe4602689c3610711343e0008d0a9a1b1c4c6114d0b89021eb2684c3611a99341e75e814b1d4534160ed81969a07009c680c35b219133fe1b1834a99f715842b6840699f3075c0dc4cf783323ffa577c57d0e8e2bbc5ce4cf589020d32677c5610ad612a21e4c3c906310f9e634831907ce0e92676c4290795339e2b6852307b533960ef81e5007533861f98c6899bf00dc8b8803c99b30b540cb4cd7851e1b9266ac111006d334e16a8cb1063a0b548b94ccf859e08c2666c28d010d33262bf8c9c998709748634cc1878e01f401d4cbf879200f265ec3cb07b532ee18086b499670f2c01e4cb1807a10d401b4caf85e206e2634c3bf18d132b618a81008ebf0ea45d6875e99570bf43114ca98e8e1c12653c3d71c09329617f81009947075c0404ca186021d6a64fc195031a06e264ec7470d69326e0d2878e992f0ddc2488356992b11bc645c4d50109321628e8523074d320e0a28a70990303140154b978a8a186a574c465089d1ce61fa83a915d20e921f4c3e9077e0e9227ec34f079a2e5c1d443f789fa1ce41fb83a898f33b040fc437b86f60d5a63bc391088d31d60058b110ce617740934c7389024602637c23308e230fa636c3b306860cf40008c93068e1eb24cdc13523e115e62bc857f0afa266c1d34c6b86c62c0a634c3c3063131961d58b1093370f0c4cd4c5f83b206ca62ec481046d31661d583a6829f09c40a74bc382122f0a62ac76120b53146017817a95f7041457d4b158a322c523e1c2dd0f852f960858be48abf105c2af47698b3a1da2330c2bb0cc10e7e06a839e9837074460d4bf3838a2fca626c5cd20d518ae165862a98831d8c86c4c078cfa301a5f5c4c717d52f5e2138bd6970b146c5c241678cbe114a0b2c167064605925cec5cd173911662e384588d8b150436244ff8b8e13fa39cc5d10e7130fe32a904a8e77195439d47f38a361fca5fdc59b17f52fc617b8bf09763134c5d84b778a9e2dda5c0c59b17012e8e1818ba296bb0c0c5ae4577852a15da57fc2f715fd1c5e38b85ae987b00241b78340986f0b642928730985b18dc2df4c2186c2432260ec3170646098260dc42700d243dc5eb4c1589120d32607c65904ba07e2605c4c30b421b22603c2d7051e1cbc2b586e49803074c0d946fd85a61bf43974bfb832604ba5fac1c50c651f0e15d826f0f852fce30486328f6737dc70e83d71c05094605a82510f661e125f8c7030a8a1d6a5f5c2810d912f9615e81c91df12f8e252835697c3322c0354bdf8bd6164238fc51b0e3d2c362e38b0c97bb171c31b861c8933195c24c845297b7171c83042b187fa0ac25ebc1d10c611aa639b86a88af3172c1e283a6821b194c89f40d5821a03522b8c5790ae20cc41e54a5b94b601b25eac15b025d2f4e2ca86cd0b792f462ca86cd0b7d037e3ca80de94e729cc1884af78a7e2bda5e6c78d0165093e89687b3049d2f2e3f78bc58fc6122a5e1c09104e616cc07643538a3e0d4a5e0c2a903f52efe0179184977715042544bb997722fc40a28be49773050c0a68c84976f32b41048c688abf12dc29a855e976700ac0404bb1851e1a0c3724baf86ae10ac8554b0d8c9a2c325d6c3a708520ea25d5c5c90c9e1c843864a4f8012293a5d3c1ff174b11540454ba38aa61d625d0c1fb050607f24cdc5d122c51da61788133133642521fbc4290cb60fdc32d91a70ed21142158c5cf0751096e158825b03f92e7e0888038973b1d1c30d4b9b83fe2e6614c81f0889b044c088831f06522bd42264b958ca61642582c00116092e4e240844897230d6c09f85c2971f0444086805a971b00cc0178c0a97171b343464b898a7e0bbc0754b85859a1c6a5c1c65303f12e060c9813296ff0dec1aa4b7d80560094265843906312dee0f081d500b92de60e884270c652dde19783310c2610b42034b7585fe154c30a875c89630a0426380b5203601aa256c4b10ac612b25b9c333065e0cc42a484090ae6129a5b8c333065e132c2534b6f80860bac0764b65865e0cc4215840896c70cbc2b2856307012d7e1d683b10fdd2d762a9810096b71344264835696ab06440c581b896a706240c781b896a30bf42a58b4f8d621d725a5c2d722212d263908706968712042224b0b96162d065a083df07c23d225a0cf5f07b23d42590c45501112c4e2908730961737b46f183d71bc92c1622e834295ff151438187588d870c043614afd8a9e2bce17e875895e3186c577c62303b2192a574c3552156267e2a0899e95c70a1c1304ad389ce111a568c133051604ba55ac22302af055c0984aa386c63d32537c12f05aa04c252ec4290819296635a86bb099a1b92528c54f0eb5293e1b1833e8d87153c3614a4d85160222520c4e70735125e24b84529427150c2a48452941b0d841a04a0989fa469a4cfc4cb0659266e14287768f930bec05287bf8a9a04023d8c5510aa6188a3bbc1db05a206e23b7c35108111db601780028ed710b430b81d90c911da6264875f8a920c6239dc7470d651ce627e83a68e2f0d3434e813a8e1319740fc46f3848604ea378c61b00aa18722d5c5d90b551bae26686e28d8b132422584aa829f1e9c77c823f029d))))) (q (q (q (ReplayFast.packedGroup 6 0x48ba1e4c0d50791100606a840087ef03541fb4c6981aa31a264fc0d5193d2d4e06a8b5296ab03545aa4b7d81aa2df24cfc0d5133d1da606a87688eef03543bb411f81aa047a1b5c0d506d50cb606a832c86570354195506f81aa42c2190c0d506410c6606a8318837303540dc4b05960a0e62681c25d242d113608a844c99ab197c23482210d2533462cc906e9953164c2e14c8f879a0d3a63cc5991531039688680e498a7195435b4be9830a179206ac0d519a92f362638b9f85021b1c5c7cbcd102117ce28280d2825304fc0948c788af71afc2bd457189be034a194c1610b81035606a8b9e864b021c22a8b10863f1954654410f834604e206ac0d5032615c464740d581aa0eac18f8329032e0f142f985f1021d03560be83ab064a03525c6c4df073503561c68b8d02f20a6406a8af989be0e62192caf9171d04461eb911e821f314c1928111021e340a192cbe918a60c94194816121920d6c1b785c119a148d605e846b010d40ee08a903aa46719640fc523183b605a28ecc65323b145b6269916ca45f165c84e877702653c5626b8f14a45b1b8c375922b89a6113a914c3e10c21484626784d5089d335e2668cd69fdb132c7f650779ba6376c1eb8dd0961b1924586864a97ab165c5ea4cf98992149418c4ccb8a761d840e8860520ed231e35b87588f771be45d14783898600542d3878300d50aae15587ba90e70e3c285885f8fda20ce3f484ea820721cc17d885f050e027c43581030216041c037883300090dc61a3837091230d1c1f2410390be040c43982fb013e154408041038206041c42f8873050e0bec04f87c910d622dc0024103820621ce0828107111e2244002410388e242ac42f8287020e040c08582fb013e21ac0808b5d0a8e035c00288c7106622ec457801f00f622a40dc836b068e0b4c66586e91185217e083810910ba217c002486790e221964338865000921ae08a826090cb21940b6886890cf219c0b6886a90e321c4439800499c70be467c48d591a623540024cb98eb61aca619ccb918661204671415382a604ba10fc653043e4842913c2fb21dd488e1439222979f0a1c5e74caf85d603aa590c283195d0d0612a821503f1006e00d8b210681483e2ca8469241e194422790850a82481c25752258ca607ea911c4cf179d356e0038d5aa443097435d521f851a029a90ec0d105f607f290ac2bb2429486e32f81f8a43310ec32452178cb207f290ac2772259484e05c80a8a4231da40fd520f8ca21142906c2f903b206e2905c4d70db9463e2c9918e941b002c5064ca98b9a32a2904c51d0992150418c5207a2da1a42902c5c3240716f40f1908c8db71b6c26d9201815602a48ffc2fb04c547f614182890d1947ee15b82f501a547e62a5870ea3ef160c145828f0b8546be4ac895d068e2582875c2330f2133862c191ae98c703442a380d6972b068c0d48f2e8e73253448b85d912a111362ca8b9487eb088404543e7866243ac09b91711a1e45c4005824307ce0fd40f98299054a035c2818ed687eb0cc41fa8739089a00121f3d171001633848b8800b0012090c8f08d5118c60f9c06391f596b6021a84ac22f212933861218ce0a3e7443407551ef828604ea5e1c2e71785315629b8c5495f71d8457d5089866242221fbc5d107ed2e2e2ca8b8aa24716548914bf388322fca616c59318590fa62e783e8a3db0a2c0b04ce1a3c23b421f3c3e709f23382278c28d04610f9e67084f107cd2c860578b20a3cf13e41d451d7879a2e728cfd19f026547563908704a1e3090c87851cd886e0db28e3c22f2387056c84e4b8b8c9a2e2a8d3c60f06d141be390906ea33709141d7518f8c6e16f28c2c47f046d0da61a58369027145ce1d487010c3506062e88180a2e3090c00181f302e604f2108c211016d45be23f9169869a0ce42225163834a43e41258130a2c3132435b515d886644da89fc35b19e944e62e1913783c6191a892c5cf0f45448e32686cd0d1544860ad8bfaa23b1c842fb5117832632d2888c1e10101442e2a58756a1ab18dc2e041578d1a055c86a4369827e0da287dc1a31c2543c68cf8b80a1df0a1413150e986061d7286fc0091aa5437601590db804e07840b1460f8c4a183a830c72120c22eaa86cc7210d25435626986e28f4b04fc5fd41518f4a0542869c291209d43460be803aa19f090c8f050cd8fc21232865c4e7204143160ee8cd8a18701bc69f50c1a15a1b1a85cc54b0eb542ce12182471e61404e80986b2a14b07fc09350998d9a2f4c2e181e3209142163269084a11f16ec8385047a08e03b43bcc779105942262e8906aa10b1b3434846a5834a1a9283fc6cd0d6530de3488c370d194186382905b85ee1d72825c24306bd1ce62e787389d1b129489e4e3b9d1a164c2cb8e3a8c330c0430c8a50a06b0dbc19f502f83523142816c6c90f9b1f341b843c9878e0f22200c40107de0c62815c401215540a60018c77800231dc1a15027862e065a812c0310005407e16c8706887f10fc04e501d80de00e2670c3a919c20e9a80dc37906ad405e0d9861ea02b0be40d950138d6e0bf4528439380160e4a636c1e503c600a25c3c2890dc90e4e240800317920e4c22447ad80660ecc1cc87ad088231b20d6cb87035905c60b881f087130e247ff423b879a08ea806c7470e1d4016265802a9ff33fe438e500183be) (ReplayFast.packedGroup 6 0x2a4056819f050e01841318cab1c4d067e08a80a9033e02b2861ce51022638fc030805b03324624861524f8066044c7798e3ea49b16ec0b25245822616e40b252038346069460d49e1885200ea4b4c589077e0e9421780388cd3282c4f0866912d143b62c18431086616f2834c0c7010d3fe608981650b0613641489202990b044c1c288b9190a351c1b089fc990b22e41b789fd935a168c4d548b9921a243c2d088fa8f2b076c8464793939e0d1c4d64351822a03dc069806101a213ec17982c185a60ada06fc2c10a460d4406f803c8c432674305893a81bf16241608c850a4a148c28e80df0ada1584283858d0b06490c1688d270baa17dc37387050072034c31092450f2622b446088ab071e14bc1638ff88f27188416085250a46037c28382c521c61e4c3ca87d1103a1fcc4df89d3071e10541dd46218582149428e80df0a0e27f445c82c70c410f0e08990ec81bf41a406f808b0a3a035c06f889f0a4614742c18589249a17541e185fea49b148c925c03d2487044c1689242a493184c52852478016472a921c03903ba065a1e1c2d107854906148803d0072076c00e908c84f309e405b523f879217da8cac2d9022617bc876c1df032d41a629282c087870f0c693c11523f50d461a882c0999b14bc44bc415071e0f8a3b9c1d3036914a616880d68787037c4b482cd0a0e1b9c31043518a3a035a160c08b01bf15ac2b0852907920d442c685290b121dcc44b8353059e0f0c16085830d160a3c28f870505ee06e466680df030a045414c866303fe00dc03881e100f641a469381f11e21349e0a190331a4d41a64888c4111253fb60d1814311e133367f68ccd0a5216243b9889706a60b3c2c683c30582160c345828f0a3e1c1417b81b906a215ac2b0811502260f2401b80711d7e07940eb8dbb03461ce27f6c1ff0a5216243b9889717320d4a666c5290b121dcc44b8353053207fc08a811303e23a8a44bc5290a3e27ec06b40df8a52147c3b9866307860d44498889701bd2f8e8768b8493f70454441489786a20f0c4988897059a1dcc33185070dce29d45c240df822a037c48f8883859e47ea06fc92b112e1bb45c280df10391dce08a81130582021c1468231059e14a4394c51f01ad14a61a8803c87870b0408a811305ae0f0c66682308717008c846435187160d441e1c5270e5243121c5c2c1022a044c666906686a30b041c584df0a5215ac2b0811306a20f2466c43519106041c3f782c105aa16342c1868b051e021c1c5866302fa07fc2b6856b0ac2141c2c48317037a07740e981db07863fb41a880290b82413c3718be320d2278450189fb0ece109c20387730c3a1aac4f85069822a43943c987950eea20745c286e70dda0adc47c89971312109c00a806c9fdb045442b90e50f2a20745c286e70dda0adc4204351822a0b541c587ef110607740e981db062e041c26f866302fa0d448728795103a491c5c243518582163426f84510cc607fc2b6856b0ac2141c4f08a030ece109c3b989f113f63fb41a88bd1094d27ee4a88a030b12044c30f89d300ba011c30490231b8d220e2b5856107921fbc45e88c10ec60b04458811305aa16342c1868b051e021c1c584df08a2198c2b585610a0e336401a831703a6076c41892411136224c08584270ee622d444188a713f62f4425580a101a527ee44d88310ada15ac2c685890dc63fb435786ab115a01744508705008e04d46f04883912620c445e858306b600542d280290b8235745e7813511411fbe08981df0be233621c5c7ef0716147c45c438b8b1a0b042c1868b0b12431401c8087116222ac2fb838b066a229a3f7c58d0582160c34586630b12021c3f789fd13c2147c4df90c5007217dc1c58335135d0e2e2b6856b003e16d41c547ef85aa04540898c4121ca17543ca8cd9103a431418b8b850a3e491a3b9c52d088212d43b987ee8583220c23682c09107148c2ea90c48583044c08a80830a3a465429285230b1232142c1923f0bfe17dc16a906720d20c54136828f050600e416089fb2486220c44490e50f2a20743f986e70dda0adc43849fb822a27ec50590e50f2a20743f986e70dda0adc4cc5243820e15b42b0858d0b121d942639249137e27f492186e70e0a034c439924513a5490e08a9242a49304548728795103a1fcc923c6e724870adc06b481b828623e2160c56d0ac2141c2c68589022a22e446088ab10ba224c45f88a10ec6042426392412486206c38e82c1114a0adc069870510e622b4922c0530c261032439c52f082a21ca921c4c70ada15ac2b0880b0f1202dc059800d002e023c04a88a7116a0e2c255859f0d2e1b22920c1150dce1bb415b88a4a47f148c862c1130072431401e51958b1a465288dc02703c2058c145911aa3eb0d5c26c91f4a47b35746cd82451ad548ee13f85a30d9148e6269808c992f07440354adf8a0243ca313d0ab175e150c18c44ed81de02a224dd0b515be126c64b8543175e13b418c41678a8e15340b3460d8c4e18326cccd991a9a08246b5500d8caa173480652378992129a917cc931dd1219643288710fee2662432d22f10ca05b43fb892ea45f21a43fb894ea42f0d8419e520d80620f6452044ef87d213bc18c421f859e06e206ac0d5043d338e06a8ce299f3035467c520981aa48323afc0d50ebd443606a92089643035459050b181aa)) (q (ReplayFast.packedGroup 6 0xdf4013532b8056009421c83808af70dbc2bd532981a64b9406b5327863a0c8c118532587661a22991c3d706954c862bb86b6a037124480d531f86c20dbc6bb51b388d246ca98ec4cf010d4c6e03b805aa63307ec5d0811ea5e314dc97852dd8a6e4b7298bc09f020144160f182850371296e52d9104a62b1d1c2e6861ca627007c0664891882e2242988c05316b94c3e3b082bb0dde41d2823c53f0096182c823530d8522058279bc4191e6d40e620c860917e640e41f2530b802609cc26280b4a6130c043ac4a3f971228fc5bc530785e21dda982c2d303714c0e1998c95992a022a87bc333066215142824c9796f243dc64b51d98aa2152405440d581aa4762980c5810b8216f40ea92ff852606e238ac6510e291c7e166871ea5fb14ec20b87f4a5f7041c28d8add0fe51f362d087cd18154be613d86caa5ef19ec37252f583a2168482147e78dce1f9a2f5c31d06261d6c393864687a714c41e945b18b6217ac32547e78fce13a2815d02b07054bce17080eaa5e31a643a052ef8cf61b8296bc31b25ad4bb6048827301694bae220852d17954ba629e8adaa5cf0a5426d904ea5cb0bd408052e38a464b862188318a5bf136c14a86e0a5bb1a7c3a0441f883e18c2448c53511214b6e08484c70fe946663559198992f109c64b52d9812602d23efc7df0e35125e32b8496a5af0c7416b82d90266058296ac6e502ca05a40ed8cb4a5a72e546ea52d1859e4b3e17981b8a59b139c1cc52cb8c6e30d286ac59321a94a3634f8946a50f135c21583189fbb4a1c946882e9eeb4a649404f3f9e7e05147ee82091ee93cfe79f82091e2546d62c487530c3535c608a8d71236a34fa964c1cf038e24b2963c51921c5272e4a089cd0c0e275a4b1c589075204544e5896316154b160259076a587029c2a680aaa58303dc02d4d71822a4a641268d70a4db49b443752bf893e42aa85fc545217d4af641587a117114aee30a81b4a5730914718498786460c5485081b50082180c4c352b7804a10e401552b58b0618f42e052b390d2004441d52b19e6a053475752af92fe2a2c41f52ad8b1218f430f52ab8b1218f430d52a9906e0094480886311ee029c464805b0122011468c52a7848a4a9672a847f1cb14a8e1228e4ca543398471f82091d394a7e217842b253b20dc94dc01311f54a6612382431ac134be0898d2f1a754a5e0899297247a34be69781451a614a5e08a81131a0e3c3c7179295829a3922787c1431e1d4a4e1478084a523112c349528f934610e44234f0f8296091477b4d079a0e050c0a68f0ea51b005443a4995875643424b1c97d12c607ac4ca5281822a044c940523d822a48f2945c14506c2355a684cd091a8d4a069408d44a513240447d8347120d4a1e008801710854a162a58704a5070a946b15281822a4a02551c36f15454a066aa81451ad549fe4788119122d49f647b801712dd49ee2a684a6a4f323dc04a8906a4ef49dc4bc809111c149de049809511a149d6734836f1a6949ce45388b5068e22b2938c28f052a0212937c0552141390e7218e5108fe391a936c863026a21a2935c54d014e12b2546ca8d0a222a0a933c2a10a7e499a92ec115050a4972877c11521dd499e152877981d21de43a0524f8ece073c8964f858a7214fc4fa43ff9f0a150c2a8854907fe499c05643ff87fe493a933c11504ce02a4143826321870bc406c4e2d85e2061a1ffcf850aa2150c08a90c324ce0ffc7168def01b20a6462843ff834606946ff83ff1c4d499e7c285430aa238b42c68f850a92150c22983cd022a49aa861c58d1f0a15242a18453079a0454861926724d72f247b752679f0a150c2a88e2ca4c312047eb50c39f0a158c06f84010aa2150c08a8e2d1ea93e1607f80f7195603fc030819f2186045465580ff00c2067c1338f85008214ac12188d103e60b8414c82a501d61e844158741130a496e2a280d89f0b03fc08a81131d8a3e1407b805b231201bc6b84f858b1204540cc81a500c21ec47c24e2d848607cc14c80d8995715345c6c54101a503fe2c480ff0a8215342a58b8d1c5a06da5c6c0ff0a962e342c481150c46496c6ff8def1c4e12840d28caaa4b7162407f854b0c462e3408a81a312820f7c7d88f85094232ae92782671297090c49c40ff971a16342c490ab1bfe068c07f894107be3ec4311874d0a8a3ed4229894b09ce3e8207fcb8d215604547aa8589036e03fc1338e71048632ac2a285470c36076484981b2995704547aa858d0b12114c4be8fa109ce07cc7da82990e9a1c3a5c6ccab171a06dc2c485410a9a152c716c61b03b206cc17980d8971b32ac0db90a10b1a162493383d9138e2e3422989cb24b6139c24080ff1c5a3a8207fc1b70b1249842a980ff24d3317c30d525ba4b603cc930525b822a3dbc133925b1d112e361ec80331719499e0898c671b9538b63a6870f06d6076430d4cab8b1a162493381a3034a389c31187b10e9a152c2a28cab1c5a114c6db8e1709ce2e4a933c58d0b1225041ec83d71c4e188c3a6854b0a8a38b4229894b09ce385a8d4c58d23512ba62c68ae8a4cb02f418c526381be0d5c2488400a4c3162492fc1150152067c0568623050e497617e8262a4b7090c4b9525992f20d1c4b7525783aa06ca92ac6f70bed46a626891a8a4a70a0c044525181be0d5c1aa854907da0c62655c589022a) (q (ReplayFast.packedGroup 6 0x3a44004903494a733442e485990e4217e4219864f0d164364147859101be294c8ea8bab05ee0b3c0dc86430c761cb418c86cf20c11cb62b1872c94a7166432785c90b22037c66887210bf210cc34584fb14970c6426d8086949339c473e83d91b6d291e20b92fa9487147c51ec4fb063128ee28a851314951d2627d828f23aa2eac17e874903ea098a10dcbeb098e2e3a10bc217043606e251cc22108d2022251bc6ad15e528d61b1932294670ecc5824a31801638bc517c113000a082e51783331c8e0cc47229029145e0ccc10584550662391404581ff044208bc7208e2f03e2049c14c817d01ae402c01e4a2f8666002c7178a2f08aa082c117808a945f0cc472283331c8e16040058e2f0002111c56984df1ca6035c8798299184a39023d3c5a50f4d28b61198b829457075417c81b49453077c5e84a278d9a41fc629874b04c128961b38cf48ddf1c8487346118dde184232bc3330cae2a623dfc2ff0f7d288e41387e3091928862b1856b1521287e1a3927484f309e47fd9102943b19ac6204a1b943628742898515148d287650d8a430a362ea250dc5110a2e14645244a17855a1c1a410c32f0662014c204467d8cfa45b401f46df82161fd201fc03f0666149433e808a8a4b19ec292846e8a4f149c36f474d8a860362396c7490e9a1b8c19186488dfb0534945467d976219f42bb80868deb1d84853403f807e044c08a86f50df70b5c9bc46f5a4e245b497b808a8dbf17b41e546dd92d625744678675126d19e693f8119119624d4492867585d6411a2f7c1190b6117a6057929d2551179e0f181628b6334241b783631d9909e626082788a631d8483a43d389b60a54371420ba2ca391a096c08d2562357a046c143028a365a01fc12d007e1954046831d0646082c372856b07a61cca105c03f025a19e43908c4d0c89023601f812d0b623134324403f825a301c01f864d0aee023418d92390dc902362bb8c070e5e1494046403f807e082c1e9c5e717bd082e325831d0e5900fe0968679161a164418e81df03ca17a401f412da6fe04b437186df0ad619d42c885e70c96191418e85cd26f904b69bf8323063609b414a828f05260a2432586490bce17b42f786030b2204b433a920b0dba15ac25984cd09a61cbc37e86e70dea196c32e86fb143a0f4c298820b164a2ca419a8b2a841720841058b3d167e0cd45a24821950e2a4c19a8a7c8417071c08c820b16d62d5c19a8b60841707ac624820a8a6304245198a2b143628dc08c81eb188d0f4e50f83d30a62208450b869f176e344250bc109142e28b451881190882315a410c2c30a6e20840e38c5514322cc419a8b3294331d841718ae1242920863b088210e8620ac4168ef9037e2864510850b0a222a3a510ca850a122a0250cc7610fea4bf420e8a7f0ed6295a410c2e305d2299a298c5370ec220843a1882b143214c45318a610a1610743fa4a198212289419a8a268a63071c29b88210e8620b43b08ef9057a288400b853090430b8c1748b188a6314dc3b08743104e20b43c48ef9016a0af404a8b1887a71d841e981c714462cb45938a29163e14c4285841d02120b8c15e882087a71d845358a83151a286454a82e9083a04241e94a238586071c08c8a23166a2d1c51782e30a6204249874a238ec20ba45118b6d16b228d4298850b083a04244104a2383d63b0c11b8eba943f1d8450f8b39164628ec5a68a790212071c08c820a943f1d8429b8a1f16362c7452f8a2305d20af40e3810920e9287e50f8a6d14d229dc5578a7a943f0b0c0e38119147a287c59b8a53147128f659d8a3d14a7042462a4a1f8a6e11047778c570d3e2cbc171930e943b287450f40b7802e02da50fcac7157a0cd45664a1d943a2aac55b8aa515722ac45578aba943b1d8450e8a1f1592294c5608acf1552042400b8511083a14c452a8278943b1d8429b8aa7083a0cd450e4aa7957e2b0c5568ab3154e2abe220869f03d63dba50ecaaf143a2b2c174869f0212142c853537f8cf216c419186dea6fb1cbc398867518f117a629385e90e614dee37f8b12a6f30a3c33e8230a1cb0bbc3a04be397c643929bbc4cb099a463a9bac5650ae612a29b9c43306314cee1b088faa1b3193c2cc90d889c7138c10e933b0e11425e0a28124835706ac84b51d58c9e17248ea53718d6e1ad417b90b8855708641554a5b8392296a948c6510dfe4a429b7c42b0872016a9b6c49309460c623e3c7110b9a19543a3831f0e0e137c14c87c7088d4dae2a8805719494da605c80a6892f13d424b536789aa0c62651c42f19452e0e0ff8b82a6cb08845c152258b9a2e7431181d920292f1e1108bc724494d8e178936185f603429afd2d126bb0bfc068535b87b21eaa9acc22903714d5e1c3808126ab10d42fd5353991208ec5b4535182aa04ba83dc57320f54d3e077934f06d603429a7c1af00e201629a6c2bb03d619843db82a6a697071c1618310a69309cc04a80b2a68f0bcc3bb4b21859e2c829a2c6f721054d0e2a1934188520c6299fc4d70dc14cf6366864d210a1494346533b85e204cc09882850eed45862699160a6730c4c18e81b299470154651509f83aa427c0b053378506098c1898230a37f09148df533586624ccc21483cb09e6149c18f53338e8e17345ce8af10c820ed2998d27104ae1ada997c0b9265547be12291eea65b) (ReplayFast.packedGroup 6 0x236c4768413037a1624089862300c22334176860b0e8220a43ba88010a7220d4023806b1b8e16ee0a18dda8a73079433a8fef11cd108e08a811321060cb437d858d0d761a5c2c486e70dfe14e416d831705f2188c030842311aa238447688db119e233429b87410c1620a440085bb1192070450c8c17034632422ddd2710226058c2cf85b717e6239a211d27102263e14529908d02c600342cf85bb0b6e272c44d90e5104e20a441587cb10021e845348941134627342118bf494d329a44a3893d096e105c1b84a6994d22fcc4cb489b9f0a27d44eb89531366281c025889a94a73e1408285890c46045408986fb14a626744eb896b122a254c0e0804b14da48543cc92f294db044c5fc8bff183204640b98f2c94a7041408a81130ec2439441590730f42294c523804b0c1629a46e38ddb1bda255c47c8205028229ae100912c948f24dc4788a47039e071c4a69195122d29a602592f294a726344ae89011282070490a4539a10649c42c686bb0d2e1b9c435808f0a72223c7c288c505de439441587a101da010491281b70a0d291e49d921511e1288e4eb8105173a281c927879901da010402581b712a5230649a855b82da254a2abc113249914e62c686bb210649c4435832d0dfe14e43738697011e230429b855721561de446a82bf05c61d0441290452426438c28c851511b2456c46f4539865a23b437f899d05c2163435d908324e221ac04789f50a7203a43cd90450dfe267415f80da8aaf155c4fa88ed133a275c4d9853905c20d1c25b80e9091a1f8c3ce45578aae23042ad877911ad23063bc88e08ab712dc3bc88d511b60b8c1a38a230e810cb684192710b1a1aec34b80df0b121b9c383870505e221ac04780a909b623049a18a47065a155c2ad8a53135e27c447589d3096e0d1c51190e48ab7223c45a855724e6229c87284b71445155e2ab855a94a7291c06f85890b1a1c1484186bb24e21c1c178886b0152136c46093430d2e1b9c28d832d14d2156e2ad85370a76294c4d34a69a10616242c687070e0a1aec178927110d602a426d88c101be4d0c196851b020e291c3b0808f0d2e1b9c3bc88e111b61f1446b432d89f60cb2523c5890b1a1c1484186bb24e21c1c178886b0152136c460808f0d2e27d44768a110a72041452347c5896e0d1c20b87c4948f1d8c06f934313ae13ec1968319118a26cc209851b096e0d1c3e2d0cd0f8923062c686bb210649c42c4870705e221ac04786970dce23045338a470ef224d4462862b1421299e46c89c10ef33e1417787788bbb176c2ee8a028bdf044c48689ab125a17bc4b24a5b885e00a24e5c9cb188a182c3048a0694a7271c46d89d7096e2bea50ac63d142919d6031842f08724a3c46b89b30cea24f2525c1150226333a523c8cb11d618ac4474a4388de022a25ec4bd096e276a50ac0df262a2e740d98543140b0fc418c48c1993e490a28bc5170a3223024f9c1c70a61278e00a883892671d9c3b28a0092270c04179870691874a2c68448bb8a96416a31ac1cf0c6922ce3048047192e376c11781431b8d22b609a86091bb5226e1a39038913304140858a1491170bc4131485985e6047a406c535148d1f7e7ee8d2e8e9322f493988a7113622b430485a51f491c660218e1c8a27038c2389277012e21ba283c8c5113619d4456435383be1922186c32f215109965028c9710b1085e10f83208207193c2cc87210d1643641478103042e327c10fc2f70606034210bc5c90e42193c38382b3193d040e32785990e421a2c86c828f0b92175433186e719a217e42198a53065e0ccc5338217043e09945bb85530606141c3868353063212cc26d84d70d9e13b40559009006e18ec9ab81b9001a040c15c851317c626c44f189d513e6222c40685150a6a105c1868ff48a2722cc46188b7115222bc3b185130e3214d420b8adc8a0f085c6688a530666099418185530b92166439085f916ee193c3458433065e299c86c828f0baa198c37382cf0e0606e4321863b03c6079453090e90d9e0c6428386a10e9222ec4598899118622a422084bd05961f7a3a4cc4113622754499891310b2106c00a8a5a8d4327cc62088b684cb1724390864f04c9087e10b85c90e42193c10f82658e0e033c8ea421f842e294c2e485990e4217e4327868b21b20a3c5bb8b5d043e0dac0ec91b8843f085c32785990e421a2c66885c90bf210cc1a985531495085e32785990e421a2c66885c90bf210cc529832f0666299c86c828f0d42087c3a4870d0e0e151417e86ad0eba099431d82168e930bc40fa82608d4310cc05680a909b61a8452191d48d430bf435686a10e9218dc3ae4a67899a1cb48ea86ab160d1cb628f85410631087e32785990e421a2c529872d043d297e030805b03ae4b42396c333065e12b42668bbb0d56475210fccd10b92166439085f90866193c345821f0e5a448c31b86d920c2147c18c472d8b321c84327868b21b20a3c533864f0b321c843458cd10b9217e42198a53065e298452f872c94cf33442e485990e4217e4219864f0bce078c115864903721d3c531c36b0e0d298626b838094bf00ac26d83c88e5b1664390864f0d164b9c043421f99a217242cc87210bf210cc327868b21b20a3c396864309f6087a396c5630e5a1aec37147518346250a10fd1d517561d4410f4a57890609344bc4a559a7e)))) (q (q (ReplayFast.packedGroup 6 0x25c11c927710fe3e1437389f521ca209c405889b0fd63d5441587a1104a1fa45c491b11ede09244ed87791ec623161ec8bc8849319d408a819d01c202b4730927702fe1b7404b887f1f0a1b9c4fa90e510561e845c480411e2e068c4a390a1047206dc3018249020a020c4b080d1116a0b141b581bd0a61226e08a84b309b2136c1ab89a713de3d541b086c88dbb04540ce80e10cea02b4730817f12f2144c8d88f6f09023d541ab84d90fd519d6070811504ce02a4274c28704031444068419d82fe038410080d1033a0b842c6844f1f0a0454373826709d226144bb89790a26439441587a1171219d4240844112fa1b7c1d78f248ceb0ebc798419d82fe3e1437380e10402034414c8233015a19d404b89f521ca20ac3d0811304863acc1738105171200bc0bd81a9033a1b740f847798dce0e3428189e70a1213aa33ac58d089e19d4373888b0ef2140c4fa89e5088227fa445c1130fc738fc00587e2905b0ffc73e47e3a34239f236fc35709b2189a100c0d101c20804170c6df01590806170817f1f0a041407081150dce099c4c289790ec20bbc872882b105a1e842748513010625545c483af0082044c7598201040a0acc77c81bd033a06cc49c46dd8402081429844e9822a099c3bc898485c305fc070823305ce02b417089f5012e394411a80d1053227d47c280e90f361e7440b880b0dba198c3f1867b09d2283a3f1c6e714222e1446246dd8226045495081f085c33e1437390e5104a4114170877889d312e436342e188aa044c0488097048621fc759808312c2081445a92c7162105fe07081150dce238447687e304ce234417492dd104e1e240bf886109764d220bfc0e111da0b8446f87e301a2222c47086e7022a099c46882e925ba20b434f87610b1a162408984d50106233c137889b04861b747598c991e4a0824102862709d23be438291d5037a05fc16991ac9137045413388d104de044c61c8e511c7e081477c819b02fe050446688cb11920a449a346dd91c2045413388d10d3e044c12184811d661b74104846909d1222e470811504ce234434f8e6124ee218426a87eb1eaa12048d886dc8fd7045478b80df175e42ac18c83ff07e63d8a313c0df0c4d1f8e17088df11da238429b80e10b1a1624373808f033e02b405488cd050e135417685110e0e1c3c97784df11d21a6425c92f1104e1f8c223848a85d7465430e42e191da2384070858d0b12045422a844f05d60b8438788e508821b7413386dfa316144236ec8e1022a02b4468869f1ede19d679882431d110bae47688e101c216342c486e70e0e23ac17592710a22234417492dd104a205c33a86630cd6292c467467591d62e144474511822a222a175c8eb08aa23842c68583022a1a2c47486650d320bac2748e2d015913a608a8f871e8a099c74e824311a10bae08a80a910c2099c93b8e9c85c3238447686e70dfe235417182e111d24bc44129045111e0afc28a90e285c323b437f88d511c2038408a811324e20bac34f82e111a10bae08a81130df6233c37f88d50b1a115422788e101c20bac05688d103d639847b79277090221847aa832d87a60dec97342eb8dfe235408a811324e20384170c26704c6067c0548313062e233496f8721032e05b446540e18b1a045408986e70d2e1aec8419271065a1bec17582e111c223b429b876101c2237c25a84e90dfe23541718741105645b42a180df26860c6446c8413085e144436f883489d312d447685370b1a1624373870f11ca0bc4284844110d613a40478bc50fd5038617088ed11c214dc175832d21061a5c06984d3022a044c37d88cf01be1b9c37f85432686235418c88d905c60aec2178741106a209482280e1111d0b86175832d210649c42c686bb0d2e037c373867505f221ac04780a909b61b7417080d30a864a1c18c842d11361de44f2489b8152136c938858325ee170490981d521191b7617c886b011e037c2c685890dce104c18c85430e1e0b4c67192090ef2281c213885a85c3163435d908324e219d417c886b011e041419686970b121b9c170870f05a648243bc89f513fe281c25a85090ece4baa170c58d21061aec938867505f221ac05484db011e3e1408282eb065a1a5c06f86e70dfe150c9a18319085a1de453389f5133a281c28884b505c21d9c587467585d6420c19692710b1a1aec06f85830b1219d4189872505a621ac38780a90a86136c2bb9287063210b42e080b925ad19d619686750dfe034a33ad083065a0bac33a80df0b1a16243878543250e0d5c36e8319085e016428181ba897b12f44d346dd822a044c33ec6fb22d919e68b683188ceb037c98a842d0cfa1b3431b87328a73150c0694423938226cc19a89e485d704540899083065a1bec938858d0d761a5c06f85890dce42ac211870f0aaa0ea416982f110d6023c05484db063219d431180610a721b740828f850ef2275c4a98b0b05d6012c07487990f42226c48a82771446465449a867917f24d2a511c27713ae254c02582eb0b12188c08989cb144608146e3489b8b12188c17881b9037a044c9839105126a272c1618c1914d6371a29cc0610b12188c178886b011e06e41d490ab022a044c47288e111da236c467852d119a14e458582ed0c162324983910503c2232c47388350586042c0238ccb0402371a33acce32412016c5ce81b68a73) (q (ReplayFast.packedGroup 6 0x82472787151c8e2b940898e2f0b121c4437f87211c9602740c28e4518b21792074c17f03da27d41778f8501c216342c486e7011e067c05680a9128e0a1c2888707132205b407489270f42465441589eb0c0e1d0a135c9530d32253a0f6c0ed033a05fc7c280e1022a0b14133837b06ba0e44196869f03da07fc175866304d61bfc33d897d12ee12d422085090fce1f74231426b822a099c1bd835d065a1a7c0f681ff05d63e142c685830b121c14349898304d6134c331871508aa137c34f811504ce1b9c1f98817088e0e8423c84771ccd0fce08a8267170a22821d0c69f0ec204141d087ed0a3622821d0c0df082628f20f6c69f053207b2196c11504ce0dec1ae92710b1a16240898985048a091c196896b14961bec3418705089e09ac721432d822638bc2c6858903fe0824727871522da390c196826b011214943824391833a038408a82c504ce0dec1ae85890b1a044c38386fb05d60e2e33d808a85d749c48b686e0858b06740bf8f8501c216342c4811502261b9c047819f015a02a4143851104c61c1c16d8313062e0b14390819705d60e441d086fb0716255a1d0c391020a07fc1c5893b123e06fc16183a115ee14c441582770f4223e45b7908d003a21021d0c93b0c061884303898d2092265a1c5c761020a03a43cf87990f421dd441587430742291c48b908d07160074006893d10760724212806c8743180c0b6860b0c0e2494824892c872323044ce42eb87420bac34c855b13390bae4cc816d129d0b160708115015a02a41438263062e0b6c288819f011e06740bf8f85020a044c96f93370982484c0b082eb0ec21a644cc894f058a243a175c105133a254c50789150eca0b160e09037242903b60ce817f1f0a0414070811502261b9c07682c508fe0bac0cf80ad015208cc143851104c60c4c18b839107e64cdc8d89213097913064b5869912cd12f608a8f0d02263aec0b08d69097a050c48a44bd8d3226644a7890f12ce06940cd8a1887e703840bf81051f0a067407682c505d6067c05480ad04660a1c288811504c60c4c18b83910b121634383847f02261c840cb83a1022a0fcc38a8f6887e7045408981850e2a3aea1d0c9350d3224ba1c8c5890b1a1c1c23f811502261b9c26d92df0df64bbc390844f1ed2065c75d8f0d030a24d448f8917123606940cd8a1902750bae23f84890b1a04541338e5906f6113c1ae84d324e21c5437042c581da06740bf80e101be16342c4811505d6099c162835721560dec1ae927104d64cfc943832d0e0a114c39083f30a26397472b843f1cb10dee34c869d13090d76507869f13010b1608a82670b1a395416284830a2626147a58699089e260404183d3241e4b7a175c0ed033a03842c68589022a044c0cf80ad01520a1c28882630e0e1c3c18983170dbe3adc17589530d32253c96f87211e9e065c0c2891685d7045478480df0b1206940d18f511bc6188c20283f124c903b60ce80e10b1a162408a80ed06ba067c05680a9128e0a1c28887070e1e264436f8f0902da069449382eb1ea10d764fa858d0b120454089826712f21a6c16289ef06ae09ac93884d720e21c14977837b0df6474a162c1151caa0934784426b86ae135c31340ed82fe27d40ce80e101be16342c48115022603b4504826b058a067c05680a9128e0a1c28882630e0e1c3c4c88313062e13dc18c816d124e46540cb861d13d62bd430383eb23bd0b164fa87611f0a041406f858d0b120454373826712f21a6c4f792710dc61b8433182c510fe413c1ae89db22262584887870513e228ec45a84f7170a0c6440e841306fa12f43fa435d8cc619ec34189f112c222d413782c70cee2e12162c9f50d3627bc17787611f0a16342c48091058a19ec89342c5822a39045048e59022638c408289db0206130472e818521fe0d3c5df841708b62b6a135c115058a099c4bc869b13de134c26d84d713b621fc4d3809107420d8472f86d91cb503b64fa819d02fe0384076826b058b02f4054426b89660bbc3b081050b1a045413389790d3627bc26984db09ae113c4ed887f134e024472b8e59066a116c1ae8033072a4ba41cb40ed833a038408a82c501da067c133897904d604548ce8dce84d71b9c0bf89f5058a03b40db860315ee20ac3d082ef1f0a03a4070811501da067c1338979033a09348af8f0a81db0b144fa819d02fe3e1407086e7128e0e4417781151b9e069457b882b0f4203b4047824d04d50e460bf894700960d3a162c2c5008205fc4fa82ef033a3e14070858d0b12045408986e717121e6c3cf87a10f6e1dd441587430c060e440cf826712f21a6c4f78675036a0bcc48989910df60a9c15d89608ceb075c0ec884d09d743d44f5439182fe27d41778f850dce01045c487a110561d0c301879b0fd2037c2c6858900c201644a3842f0c0e0c644f5854303ca412438289e70bda26dc285839109d50b160ce80e10cea0b146478060858b05fc4fa82ef0ec206747c2810501c216342c481150dce06640cf826712f21a6c4f792710dc2198c36e85d50e42040c4f889130d06258445a826f058a1c7c40a881f20e63be43a181bd0c0606d236ec11502261b7478881491e151b7608a824d229a397233ac11502263a8c1a783cd00c206640cf878f1c6109261458a4a847310ec30d419d81c204540ce8f1702fe1b7433a80ad1cc2) (ReplayFast.packedGroup 6 0x5246a742119032221c25d80110421206625c85a325f21ebe40c8b788cc3042c938893304da104c08989ef13d6264449381d1057a29fc4b0820d12f20a141438907256e21fc2d1811900223532106c2bd03a2042c0f587c30cc220043d78bd7030a083253fd27113de09b4141828b12f2241c16e85a3208529f615392710b1a160c113868c947702ac49a890f11ee218c34e8095111524d6313832d126a28444c08a3b12fd2826055884d107e20dc4178095065926763e98890913f20c45f18856854f159407090e9054e29d433183030c7a29b42cf811504c6180c5d785830b121b9c8d88a7d085210c430f85c103aa06e41b581b305721c9402080ef133a189c44f8621141129f62b280e121d20a9c181863d14da00e253dc1d303b64ab421592b4917b25c44dd898b117a256a53bc63d0b0616fc2de81d508564ab253ac63d0ae6160c2c486e119c216fc4b5842b03aa187a536c589085e29a4028861e94d71eec37b80d694132284452898292ef25cc4e6898d12ba22f63b382dd26990a9e1538793886610ec01c42a7822a03841818263054e2d7405591b10ae61b8c2b290e9175e104c4998a0914d21e4c4bf8a0110a609d434e84b912ee1b0c0d98c01139a07544968535121a29ac4d5843113762c5445e4a6b89720d1c00a85a7205925de2b986e31402162430f894d085626ac4bb890d026a295e2d38f3892ef044c52b479394d215cc371811504c6180c2c4811312ee260442a87930c3e253c214842b007626b43d3890f03b6058a3d3c1d1026a09c43d3479390aa1b0c0d98c0103aa243c01d8431135a1e4c01485a5002a35e2534c589085e1b7430f49778ae61b8c08989770b4629a452b88b894d3162421584310c3e299e600803a92ef15cc08a82630c06104c2c4811314ce20fc5bc87ff101629a430f8429085625c44b7897704fe295c47b49778972037c365866308de0cd44bb4a698972045408981b3267230040ea891d11ee09fc91d86cb0cc608c44aa81191dce11fc7664a67897209d434e8e1f1e721b240d1880f10022de4319883b037a06ca504c93301c22d74055811312f227bc504890714af02e40b24a0984ea27ac30184130b12168c0e786331412187c4a3842b085e04d44d3884d0f4f00543d34a098ffa205c40380e1060606cc60081d7124e2134504899114a70b745f24a098dce1be44f888b50bb21fca153c2a7022a038418182630aca43a4301811307e201e40b1848716ea01445044a478eea01a251ec27f022a20fc429869d0b46073c67e8f3921c23de251dc1130b463ce477b8a238286325a314c8970a1618a2504c0410ae61b8c5d780e1236203bc0c08a091446156c47b4a23865a237c0144a0993de241c4f5884d065a168c0068c96890f0fc42c4805d0876187a03cc3f100f10a9e2b280e121d20c0c5d78573011e2d741f884870dc603b40dc8079835e01e402e40ed81c246c408a830304c6044c373831d05720ab40b18a0912f226444f7890704ea0b743b280ed1432093412382a718e2465a50cca111e4a3ce42d3834c9423045408982431d8a05147bc4a09811e04540898627126a41f44f28243130225b447b8765097209fc150814502821b2461990ac93cb3d542408f6e926b023c08a811314ae12243108ecb1f32051447b448787e20104070808f236204541318603175e15cc373859f0c7a4ab402881af037225ac37086630e4a267431389350c421224243897f107e25cc0e88f36933b27ac42689f116f222d43fe8817170925ae31e8583022616fc2de837d02c124d65d7836b0c7a180c2b986e70dc21c9444f88df886200e244fc6630572167c2c181130b820584006822d113e22945018c9710ad22965c2851b14e9227e08a88a5113e228493981eb1ea923062148038812f24e404b88cc9137044c0ea8161263606ca41ac1d5036913062608da8903f207c46680471069209621883a4903f012c022883a903b17a443147eba4e2044c2db85e68fd305146e347e7887610dc01447dd9c3e068c49c414d9d66053479c47b791ee025c464479b9ca2068c6db478f80b210bc0304779897212dc4d647618e92224a38fc5830b1210a421685f68dbf01cc02d46dd83ae06ca33bc09d1f350e762c684db0d6e48441ab86270b06135408a81130cee39847388e8911160e740638ff91ae2170c78786c186c623ea1cec96f12ee0d1c19a844112e625c41ce897c8cef13542c69211022a19dc7d08f5507ce090c7cb896f12ee00cc19a86c08cef16349088115022612047778f6f0ceb002c8b846279c86189c79284811e61189e24184891e351886122824d254917961ff8e0a8ab7045472192a71115144e74482451cb113060d28db2897b06d40db81d700b511e6269808688ef0c64231d161010d0e8608990dc865b34bc1d0832c87e7144c93b88608743050c94a4391919a024c434432d822634bc717814b1c710bae2c185c3086e15ba0f6c11303da052c0a68db8858b068c0d48f3483db044c6e181431bad05fe0f6811502fe373a0f6c115034606a4789419d808206a40db894682ff06946f640e181c20342076c1c1039e251c95d89ea81c30384074c70301a503862c68589022a044c070819d01da07b44fa80e904ce25e434d89ef02fe258437d8b990e0d05fe08a826712f2091c08982451c5e16342c481eb1322))) (q (ReplayFast.packedGroup 6 0x1fce423810b12ed1f0e0dd8115139a25fc4cb896503d62c2a3d3c90d11ee23e447a87670f851d264228843066a212a318c36302863c7228bc58d041a1adc93887930e8e1a5c0708303175e15cc2c186e70c6204fc3d387f30ee600e421c842f00e617043a48b5d0dca041c047866317c627c450189bf13a626bc3b385170f751fce37380e1041a1d1c3c9858d0d6e18c43d3803c8f8b0e3c49547a7827e49c45d785730b0610a421884350b821b943318037027e160c2e083030ee61d245f1889f1406274c4d7898312a218243d347bb8a6a1f12318c6310872237a318c6310f5f10bc4604783a64e4152318c58d041a1adc93887930d2e0384318843500e62d74055808f0d96243448388ff120223ec44987670a6a145c08387c48d97044c0f0801d02c118c60708303041a1d1c365805d16ba02ac05c863086e312dc1b846cb836a06dc3b991a28c63163410686b724e21e4c07083030ae61b9c36581b90c621e060ed80368c6349c42c185c1059b224c48886e5059a18c2365d2710b060c7415c908d0b82224c48886e50c63198c45245dd886600e22d5c58d26610c3e2198ce4861707640da42a786060c8c12b81b5042301745ae420d81c20c0c2b290e9054e0c6c15d821101c20c0c2b290e905760834153857301be0c2c02086ca86170a9c938830f14020c2c18d83230aca03848748603022616ac49781970baa306a2d5c2a724e20c3c500830b01c20c0c2b290e90576180c27589bd0b5610c48768b79135a19847f788b889d7176c60d430f854e0c2c18788050f0217743c1804109d6159407090e907e20eac085927112660c0c15d860308261ebc01d90f502fa273431885350c511ebe25c84ea8f070384181856521d20aec10682a70ae6037c365cb5d236211bc05d925301551776187830b054e0384181856521d20aec18d83230b06162408985ab0bba248c0cb8a6b0bed177640287810ff61f4c938860308261624214843121da187c85080410bba19842ec89068cc3044c33045dd839a01a22d5c7fd102e20143c0830b01c20c0c2b290e905760834153831b0826162437381c90b5610a430f90a1008201a22ecc901112223ea2d5c17d01be160c2c489bb0bf61ccc4df85d90fe622aa187c30b01c20c0c2b290e905760834153831b0646180c06f8113061e27ac5bc8bd70b4217544d381970e6610c449385dd136d0c3e18580e10606159487482bb041a0a9c18d83230c0615cc08984b9061e16ac36581970baa0f245eb89ba8d9724b44918b790862168449045ab8636180c20980df03921b2c5bc8bd70b5616842ea8733137e10c44d746cba4e2104c2c48113137610a421890ed0c3e27344d590a1068e01043c1890d0cc30a442ebc02702c90c3e18582a724e224cc07083030aca43a415d820d06360c8c301830f132a0eac18d832301be044c3188bd70bae17540cb8733126118c618d83230b061624089892d13f249540cb430f8756042c209858d09be14b428584530fe21f4486880df02260c3c2ea81970e6624b42eb8930861f142c2b9841301be2f5c1dd838f08de27344ee842b066a26aa185c2a724e224cc07083030aca43a415d820d06360c8c30185730826160c2c481130dce21344298855097218c441c81970baa0f242fb88450dee2144296850b0616201420f87f90c5e0c3c41d85a121421b0c94780410c510c2e9388855097224cc20987f525b60c2c417828705220bac51e88368c63214c18d86030826037c2c1858902fa072c33088570e6617542fd8631085210c43fd861f108e210c3e990a100822242330c5d90b561ff440b87f310610aee21d8a6c841b0a9c18d856501c243a41068211886618e41e1803a841b198c153927104da0c6c191856501c243a43018baf082616342c4811314fa1bdc3908453175a065c106884d10a6215441c84b9039608442d18837050a0a4441f80ab105e02542ad421193861b2a106c113054e0c6c1918a7d0e42065c37b80e10f7649c4499866304da159487486030b0608442cf85bf050a0a441458819057627ac4c8892712f208344b042bb89721b2c407881110021e345bc897f26922212108c113054e0c6c19181970b122eb42c6845324e2159407090e90c060c0c5d7866104220a0c146828b01564adc5ae804114750846373860302260c6c19181970cc2042c938893304da084440c84b90f5e204c4bf8997125a259434e82bb05ba072486048138cc209b493888190972042c499841303a221cc34e86c7101e204c400863317ae168448f891b14a6255a48fc1d10216262c48f82bb05ba3be24c5c20d0bb6262c218898890e749c4499811312fa23dc1488165004e10ac218897710e625c240cc933130228044cc892f041a259a3d7c11502261ebc4bf8997125a25940f5869d02323b12108c11306360c8c0cb8589175a0a1414392b7042224344968965110a0464008881884230454133808f050e0a14089831b0646065c938826d0c06074453f87af12ce266449782bb023208423d7c4b90b461ebc3654a7fa4e20c8c2098589121e242c43184b90a5a29fc01d84b10852010480b4a7f821649c449986030826162453f4211850a0a1c95b810b0b122eb4938893304da180c2098211121e242c43184b90a5a206453fd29f0026187c48088fb214210c4020862911fd20660898d531a92) (q (ReplayFast.packedGroup 6 0x1c84346408d81c202345ae8553062a163493886b70eba24c430190650282037c18c84b30082160c2e1802b236221cc2ea86e714d6203498886131412306c4f5892b121920362c686b70b06170c0158357101a22f4431890711f6240493c8a1e917b0454089832d1eea341c12390b304863ce46398f24901b26044b78979114225cc4c1873d8eca2032046d2710b0641942e1802b10e60c8c18a814101c216342c4811515421acc13388bd036604045d985510f6225dc39e89cb1fba023245ec11524e21634359826706ba160c2e1802b06ae24d402989770e7a3f7445e8d9a926b0454938858d0d66099c1918315126a01440da8c3512ef465401b4935a4e2160c2e1802b06ae0c8c884805d24321cf44e585d692630ff40c0492b81562d74020913d0c06163435b856f12564c440128935141124ae020913d0c06163435b856f0b12187c02880251476282248fc9ef0b4627aa45ec56f190a4a2c4fe487390e622ce1418084914b16342c485470aa61c3a44fc6b304cd21ce83292710636038406f829710e6154c55082270e6521ce089831b0646065c0a080df10e60604659487381560c54070810102260c6c191819710cb014c01b438b8c42189a0a0c141086610ec432919500750dee37d838a841b045408984f08283160c08a8113028249c41bd843910ca1bec10685c10d960212106c865041a03840a0837b24e215cc2c686e30dca1aec39282fb00fe06e2432c20d1542038242ac12d011a3abc0a58ef486f703841068573028249c41bd859f0b1a1b8c35d82fb10d6027c08a811315421bec97b808890a30c740da437b81c208340a092710ae616342c18589022a044c01c837b10a217e437d87210dc21aec17d90fd10d521462c685890bea2a5a1bdc039086210a41d580e1041a05041bd9271175e160c1df803710961ddc3b985c11396017442847778b1a16243bb81db0e0e0b640dc48519c3a3efc1ca8fa49097044c1899026904b160c2c4911c8bbf1bec042437b8b120dea258c42f13c1050610680e10b1205041bdc61d0c360fc417f8429085e299a0a0c20d01c216343598141030e0d7437384b106f6177c4e582ff0ee62094422c431007520d64e785a313992096070820d0b1a1acc0a0818706ba12c41bd86e70bbe272c0e782ff036a0c8c0db857300522da482745df8b1a1acc0c3835d09620dec5d784290856177c02b81b68bbf160c2de835d0b1a1acc2ef8f391e4a0d84409c9b313561de6303893c8bbf0d742c686b30226177c3bc8ed506c2069449e45df8b0616f41ae858d0d6604547bc81a512a6251c4a7894d127224f429b8275047e177c60547798b0616f4089814511720a44621816286f72ebc2c18fb10ef20dec1e6842b0b7a1eac7ef47799e82044c78082ff036e1dcc0e780410ade3f7c0a28837121a22e4477843109d623fa1bdc05d06f5061e08a82fb030d0dee5d785891c4e3ec47a081a3128e25041a383d9127a20947e3435d86f60d744f744b1885e1d844e584b105221b2a258c4390b0616f45d784b100fa175a258c5830b7a163435987788283163410686b3175e03842c18589028210e421785bd0c3612c495b87611396175c3bcc915121e241c45c86991fbd1d8617f91428baf044c09685d68e7b02ac2c185bd0b1a1acc487886311720dec93c8e908baf044c6428ef489631594089826b03c20594055816300ee32b20a0c58d041a1acc2b280e10b12044c0a0826b015612c4013837d0856186c0e785d702020c5418b8162896315942c18589022605942de842b0c36073c2eb8101062a0c5c0b0437b86f627d434d897884d70bec87741cf85fe20d20a0c58d041a1acc5d784130b121b9c95b8141085610c430d83a50ec2073c48a8837121a241c480853703a21a64302873d1f623f1c41483d9148d073e10692b7028210ac3b0856f0b1a1acc08981cf140e27ac42988850d32073400884b11aa605146b041cf841a4adc0a0842b0ec2162430d835b0ade163435981cf0b46204c258888d04d61de443c44b1802212c2409c85b109a4a3c34c87798c0a3f7a3b0c5890c3615bc5078a0110aa221c48789cf002218140464141a56e08343b081410a2f145c50085a51359145e2d185a71355050610692b70ec23f742b7858d0d66366c0a0826b90fe223434c88868283044c6a68d5d02822ebc6bc858d041a1acc6cd923d0826038408a84b1140227bc42a898109120bec1318517130e068c13544b19b360834258885b0d322132258cd5d1b3648f420980e1022a1de44f5897905f6099c131808f130e12c40d189468ef32ebc6bc847f236236323b0c56f0b1a1acc48a890f106e241c43188b911f61a640098d9a84370a0410d408d822635440468d5e8baf160c089805d085616f42eb451784fa073403584b10efa27bc3c4877901690a9e0478864841b204c10685170d5a1e4c3a380e106062ebc2b281130dce00dc01c8773085210c4876805d054e4c5c01381650ec220643318be3010a021c343889f1406282c4e989511222168c45948198226045483380849027083428b86ad10321bdc3c988452362204a422c589086a160c2fb90c490331e4c2c184350b1a162440785f724961c32409c57301be16342c1868d1485145e28b88118dee203e37c80d68ffb20fc0f588408feb14bc085806d117a1dec1c7850b1fe5) (ReplayFast.packedGroup 6 0x261e216843307490ca62c1811324e2133419486e492ef023406f85830b121c840818cd10bf213249b949719302169c4b74805804e044c2c185bd02ca045447b88fb10c620dc45c890d0026435c6ae8d6b100a090c3c6930a92db14bc31441c5838a074441d4931822a044c37d9271011a2a844989198926b1a1c04349318d06021a444c6ab0eb9219613a803a90bb02342a680df0996206646f83188e8322245f1885c8bd702342a6858d0b122d7497291068ad30bfc0da43ef811a029408a82fb06f709840f1c2871165061e1f7835482832ba418c40ed8b06044c846816503c616f2070c9731272182c4c2408d81da050406f837b0632061c04680e108d620620c3c08701db03840a080df06f60c64046858d0b06045408984db09b21354076906702061a2c05e9069109620442b4826106ba1bd2076c14101be0dec2f5831881c3050406f837b0632061c05e837b01c2061c077814101da1d0420780f101be0c6404681150156098c23c873a8e83050406f837b23ea0c620c3c14101be0dec18c818709b21d020c3c1870e8303b40a080df06f60c6404680e1022a044c042808708d608c418988650201061e076814101be0dec18c808d01c2136c26a85690cfa41a437a8187262200da37ac4db0b063fe42e1839d13de25e44d38907252e169c5088f388ad302342c6811521061d2c13086b68ab7031c7fc42a78216042441740ed8282037c1bd83190ad203b213ac1dd03a60172076c0e1054e03d404682750ab603b437a8727a34606e237ac58d0b121c9450b462b951205822adc2750b1a038415380f5022a023407782610d6e0dec2c1855b0eba14540dc82d905aa1a322adc58d01c20a9c07a8115011a03bc13086b7215646c42c1858906ba1ddc315861b0b7e1dcc02e89cb00de3ec474c8fd71fbe28946d042758b1a038415380f5022a023407782610d6e42ac8d8814101be0dec18c84b30b12044c37380ed06ba156c3bb906704ea18ac30d877313963ec49308e988c5716342c4919503be298a13ac58d0d6e0d748558115022627bc4bc89f5138e241c4b0827505d214ec9508741104e2864405859f0d91156e15380e101da023407a855b234616342c4836b03721c9c383455b8302050406f8cb281db163407082a701ea045404680ef04c21adc1bd85890eba14540dc86f505aa03b430f82dd80a200da076c1150dea038415380f5011a0dec2c680ef04c21adc3ae851503720b5415c836b10222dd445f876501da25e445a89f11322251c4938275020e146c16e81bf14e503b68d890ab01c20a9c07780f5022a0234130837b0b1a1adc3ae851506d61bd40dc82d516ea22fc408818102821b9c313855b01da18dc315869d125f090c4f2462b81be22844c1891d0c560f2c4b8455b8ab625b449c816d1239156e855858d0d6e156a45fc94f133205b449746f586f6050406f83190c8b02142f5c4d5011514562c481af239d0a9e0a080df06f60c64070851516ba02f4070851516ba023c181814106f6023408a86e70156098c34b87470d5a021437a85eb0c8a167c153480f94162f8c45f46458282037c1bd83190c8a1cf62358102854f1b9c0a0808d06f614540708b5d011e045418180ab04c61a5c3a386ad010a1bd42f580df06320a9c1b6c46b09b90a9e070851516ba02ac04681150606098c356808f0dce05041bd86970e8e021437a85eb036e198c06f83190b1a160c26881030d160db437c82a68bd7037c18c84b3022a044c993823120ce192432382b90bd6021c2cf85d509a2337c006880f10fe221c43c885d10ea1cf4444480f8162086c3c38a0b117e205c28d871c8deb021404681150302050406f85830b12044c37a823120ce0b5c2fc83cb21891bd6070851516ba02ac04681150606098c356814106f616342c186f50d164d1440746f581be11ac18c45098a124baa28ac14101be0dec18c8515210615a626d84788a2b15a4070814101be0dec18c808d0b1a162408a81130cfa229408092e505b60c4c17f87070a2a021c04286870461145625984d909aa0e744d389db116a27d44e38947020e145420b853b0c161bd2452c0bd015519f608a91fe8ad303840a080df06f60c64046858d0b12045434b8569019e1c1c8ff80df06320454089867d06b9061e34b84db030e0d722b4c69701ae4ca428880ab09b60d721bdc08d01c216342c481150226158c2a885470aa622941d4870505ea0b4c2b480f701e6098435d893106ba0dec37049318b1224c430d81b7139603fa498c1e512ed02360a080e101be16342c48315064649c404682870d6e24c426c83190aa2154c07b818115420d740d987b101fe272c8ca80c519bd03fe7a080ff1f8d24c6046814101c224c406292710b060a442e1828706460c5406f893501920c6249ac58d0d6e162408985510aa603dc1ae81b30f6219244e5812d1e0124c61ab91b10b1a49c404682870d6e0a4419183150282038406f8589022a23dc48789070d3a24c418c855101ee03cc0c089010366189c2f28a490f62090c5a049318522241c14388f724e2243c34e80c3073924ae7ee88372536218a439c11502262a8c68388fa811b21cc0a080e101be0234495872102062a842688553063124ae04691b101be021c268846e917b068c478486d90da21f442e8a1d1111023604688b301550236459808c901b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e46dc802f02ed07b604680df0b12044c30f861d262a0cac8378ce1085229ec412819683d706946dc41c5811a037c0e2854911820c620e6c1a51bb90716034859f059a0b648ca827501be0454089805b036e20440e289cb1b8e376c6f681cd1096065c316832303b62f441318e27048a20fc4bf8a2311ed073616685f50071071603482cd232a023406f85830a960c640e2843d0b7a17d44258888838b037c2c4808d059a1bdc3af854b06321be413a805b036e204403482d9232a0df421881cd062a2d3c0e241cd811a152c3ca856f23322224412884a838b0dcc1be835b0b3e044c1919271032e0bac2ea90af0f862a2c31a4069859a0b648ca8275011a037c2c6858902261b9c03481db02ca058c1428197001a0c54938866105220a2c2fa835b0656029c02d8af51802187c40881cd0d6a152c37c86f70632104c1ba87c30c6a258c0e287f50fe507362c4861f022607348dd89ca839b38746e38ddb1b66320c7134069859a465404680df0b1a162408a811300d207340f683151096175439085f50dca419c211832b0a9200a428b840d05e60be40db83010e1e29640208401100a4abc2538d990896341c3a481eb1516265a206c029094a0c54372851704ea04540898059081a229c29986f905fa06a43df8d07127207ac49b442384ea0234089805b0eee06dc014842313961c642fb41ed839a01a4166919504ea02343b981ed0eee00a401c899f01a518d608a883d251e1ff45854423811a037c2a5881883db09d402c808d01be0cac2a480290632129421484230c6a07b40d4883b002a24f231ac0590a66145c93892f7101e16943bc89b28a67044c1f78d391a99108e06f808d0a920c6420984a5065609d402c85890dee1d74444875f0d2e229c0dd81a9068a253441d893d129e005413f84c30f990736166919504ea037c2c481cd083e300430f861d118241ba20fc05b080a28120e6c60300d20b348ca8275011a037c2c685890dce0b6c18a874f1096187430d85d50e4217d417982f906561524372870f0d6a494428b8319094e104c22587490846073419488290eea20040368635002a26aa194caf70e7e23a434d88d080d30b3416c919504ea04540898899106e24340e8806903a6065c2ea87210bea0ca447f8603083e306c40080411802428480a82f320ce1e9a034c90d084e074413a88c90dce23c402180690ef641cc3cc88550dee242c2998cae90ab084c57b89148f0f375c0d28e1c86530b348ca890d106e09d4464808d01be17540c68721065223c43b981b7062a010402d86e515160cac45c4329921a20dc06f80431516306c3048901065600a419488b8859b037c43683190bba0b323bbc05b036e044c252878703da0fbc68d81451a390b3606f886d063209d404685830b121b9c458884b00722154214805b1802187c49d927111121ddc4e580290b821294166493b8852162430f811321da22ac0ed866102c517de2b780df025a0cac2fb48b18b06162491f4855811a132c42a48ab825a00a42b780590f0e229c478890d0c122402453c51707dd21b6046858d0b1215049424855811a037c2c685890862267c94283189023207c46d8847008625023f4c31919f24c723dfc8d31082010c49d4787903e06a44a04719903e38743f48dda8bef0454089895d106a3cfc77a45bb8b7634a2252c11310a9103602c8583022a044c01485c10dca04b4109851707de06a449b893d107600546cc43ef83da3492096c5830b8200a408983ef0a2e04b477a43ef8b06170402c88c9106e23c445c871884eb09d4046854d01be129418c8435007a09d4206808d0a9a037c252831908720d5403f881107de163428084a9094e03c42fb86f705b21ad493881b88bef0234252854d081a09d406f831908720d5440885010952028421d84350b0616242fb90c5010912963a0808c81bb286c43680b10f0e411406e88a711560cd4458440d81be02342a68275094a10bc18c88110b12140c206907b09224c4455087bf0c3a4654293803c902309d4046854d01be2044217898b8e820c62408c275011a153406f858d0b061624408870d13160c6421a843b0bee492a4c5c4a5011a153499480a10bd520464088589094a09d41f7808d0a9a037c2c6870f05ea1b744c58319087210ec03f807d06d649c4255498b894a02342c4858d0e1e0bd488a85ea926b0bd4387485d949a2df2252c08d094a1d0626785eb8992021a2ebc741011112ae2c686b50b12188c1aa8583022616f44e581650bae23dc48788b9122a1a6c7ef44a584ea02342a680df00e60c6213ac3ef011a153406f858d10ba09d405084cf063212942558187095e1ad43a385eb118201722f5c569039e0c8c014904e895712940468275099e02841f7854d0b1a17ac5ae86b5095524c6545880f9356277419a89ba900b20f45458964894b0454089808d04ea028442e84cf094a2a8437d92e7005249c406f858d0b12022c33d92f702ba0dac387850108dd12962a68303094a1fbe35584ae894b153406f831924a2061c87484a502011d062c191f724090f1e01388051fba145c91e92ae84eb021401b803901be09d42fa89350c5909d63f7808d0a9a037c2c4811502261b9c4988aa10606021c2648319079210a413a8cd916ba3004993808f0c3e198c8748741101e1a5c5e6427582260f1c214827519b1) (ReplayFast.packedGroup 6 0xb4c2994297a4e20a5a2fac049011a037c2c685890bea1d3c17c82f10e0e18743118533085a1fa22fac08d0c02488c2fa80888c030454015917d15c517d604684c9179e0212211c13d1d5501262fa8049050e108a2fac08d00922d441ee81150bea307405180848beb0124009808d01be16342c185890bea06e417885330e0e1c3c39987e90a0217dc3008355085210b42fd4601933e10dc2fd45f78ae64dd412f84a68beb0124189808d10d6028c211c08507bb02342c68589022a044c9938283266e2c8411886b105ae1c1a024c013009200f20e6c11303aa058418a81b48393068c75741839196010c41c4049811a01242a480df0852262a024c01304ea023406f858d0b06162402481b7097a016c18982f30602244c299870f0e66108c21d93548093004c13a80490306073448b88cd128224e441d82e70a7a106c0e482cd859a03aa0e6c04904ea07340684329995e0b36523879e839b0a6403081cd03d5060e13a80d104ea01840248299055a0b3413692710bea0f7410680a70bee060c0e6c1cd00c2403c0bf418384ea018405385f70026245c466894112720ca44a788690a7a1d940c18bc28bef04540898db91b7607ac4a58da68beb0a6413a80610302012408985f51b7e07ac7fb45f5859a49c4024827500c2004c2d08917119a250449c8329129e49fc161853d0eca0a445e188688b4305fc10481cc87bb09d40308013126e257446789551236259c0f5810505ce14f40df8765195e1e640c1912c859b012413a80610026292c1b581e103ca0b341ee81cd03d608244b2895d12aa22b447a41eb822607ac6e341cd839a38921eec917119a250449c893711e2253408282e70a7a09bc161924f0f3203aa166c115022636ec0bf927f126d012613a9193059a0122194c013122e06f40e381cb06d623c44a6838702be4862024c275119a2504024817a859b09d420088110302004c04680df02261b9c0d482e50bea168446d88cb037e0b34464813504e232447948eaf07b20f740c18f210a620d54476854b0bad0b3600982751196204404686e703c20dac136927105220a2c4748861059a1d9408484c7058644b43e0907310160ca447688bb0df21a5c30088ea8b4306a413a84011022018400985830226012c49285f7139a18b41b592710c6a16840408165087216f22d0d271139e008400e815f1346029c43c85a101223a3a31ac583120216fc09a88351e6918b60d48811022a044c0f0932712020b3409a81191d5d17de13a858308760e1c0f2864906d649c40af85c31202007c09a80a710f2024472645f591a6012c4c645d7899610e418c4533811a16342c4854123f10b3649b895d0096233a009c275011a037c00982cd099610e429945a7848a091c726440191a225cc0258938859b0b3420085a70742419401543ef822a0fba2d3c013059a01f413a808d01be133c299cb8d0631112e37d808a8803004c166807d0b06023406f8115022610042e085bd003a133418c85df10d9100600982cd00fa023406f919510da0c64264906887df2c2c0bf8940859b004c1f78ca3059a01cc046858d0b12045408984010ee60c5442582f30602244c390870f20ce4434045440187de004c65182cd00e6023406f858d0b1210048ca861510da1c14211c319221a4c72200c01300e6023406f85890de2152c4c542cd859a06da1f7c0130b06077413a8589022610041c3808107de0d4c2e0842f06aa187c206893d129a23c42d885a50c6214ca206c1a9094a240402588c8880309d404680df0f1e01842a4898a87df160c0ee817d0b12044c1c38081085e25a41aa861f00d209e449e894120ee0d4c47885c107de052c46143538b06044c0b2879524e216f213cc355038a04b41b18177834a3742096c9ab0c12268a034cd291b8e1ea46ed401384ea023403485730992133426784cb004e004c0bb85d7025907160d28d1c825b066402c811302ca0d4c09683c303521e1a0bbc2750026066402c808d00d2132c26780270b0613340bb85c3125609e40e283c78346349213cc08d00d2133c265802702ee24ac2c184cd0b8635740e2c3c3011a01a42658583099a133c01381770b8615cc0ef864b0be200e2009c08d00d2132c26780270b0615cc26684c904ea044c0e283c703b605943ca90af0b7a0c548ca8647061625442ea883b127a25144348937002609e21e3c0270b1a160c08985c3125610046a6800b081a074c3b981b70c92212c17c83010082175435a83c68803160c2e181ed03a619241e1c5171171071604680690996133c01384cd04ea05dc1e18401038a07b428b861700b60b32200c3c3011a01a426784cb004e05dc4958583099a170c264827502263534005840d0802010402d83fd0c2e360c88f83ab076624c43a44401811a01a426584cf004e05dc4958583099a170c0898d4d00161002206c5830b8624ac013805908031db469243c3811a01a42658583099a133c01381770b8609d41e6805b059a23c440f81ed07dd0b362c685891802244c3a791950c3507b649e894f0b4e23c20e2c90111e2185c45c4177899613342c1811302ca1e549bb85bd06360f0a034c17d04ea023406f858d0b06162408982cd232a0b6403481c5083e07b40cc81d318020c040cb84ff05e61c8419585490e1e1704277813f02ee04e408a88031e56309c78541778226)) (q (ReplayFast.packedGroup 6 0x12c21a88d8849309d4009803f016601dc06f831912ee079c13f8199049220440d48435136a176c0d18f3a849309d4009803f016601dc06f831912ee079c13f81990f1e092421a89b50bb637640d28e2084930d54046803f03ce18948d98113049109fe1aa81990f1e232c4908925009618247038e211bf609fc21a883906c60d8464b427f8766248a0f3c27500ee037c18c803f002625dc05981e704fe0a5c161c43b00750a5e0cc878f11ce24b414b8113139a012c0f581bf06aa0dcc1ba816484ff06643c78a5d086610c421a89cd125a0d54408826f837e07aa0f3c03f0026037c18c808d0b12044c1fb875f03ce10cc9a1826e83cf162414b83a480ef00fc009808d01be162403b81e707ee1d7c27b831904fe261c4a6427f81be0c642c4875f04fe25049a18297885e00ea13fc62501be0c642c48113079a0e94137c431086a0d54124c4a709522f4c1ac816483cf1c140098077122e02cc01f827501be0c644bb878f03ce10e421a843b085e24fc4a6894106aa176c11cc23904923eac1ef8f9084930f841ec8fc28473044c0df8dc483cf1e3c48b811300762974218894110220d540df8dc71b7e0f5c6de41bf837e06146fc41bf830a046e6538e2080ef02cc01f8275011a037c2c685830b12044c0db81d5039a06d418a82f31226058c299872106324dbc0c38077004e016c84c9030816709d404680df0b12044c08d81bf0a920c64059842f085a18740ea90a1213e058c195803f011a49440138bd3206106fe08d827501be06fc0e5c705063106fe2c4861b0c46037c08980b3255642842f3411b84ea023406f854b0e9e1d1c92e83190236075436181b311364dbc0c38291014e12ba08dc0df011a152c18c85890226046c30f92ad086e10ec33085e68237037c046854b06321d1c1f68b07236600fa075c1050212218205bc1e70cd219944b340b387e208e420f404985e6495a01fc03f009209240428013007e0a4436580368093023405b87410b1216343878533007e012413a808d01be044c18c874906260c7418d80b3142a058a05bc2750a6600fc024808d01be1d3c3a3898b01be1624089857301660c8c32081d514ea187c0b2832b07da40c41d040b38ae643bc06f858901660a44053827f24a212ba059c11314ea058a01fc275007e02cc52580d0816700fc137811502260f749938049002609d404680df0b120c541369271051a1c640538b7d016e09fc8fb80eb0166247447b897110de49f41968d6b1aba353408d91708167041400982e7052e23ec477890f10c6130c3b2809101661e340df831105960af448886f911f106fe0e581bf121a18544784297822a044c1968f750122341c4438875048e090c52b40eb851a029c46480eb11a109fe19584cb0bae0c6402d8437202d03ae146886123ee235c19680171ee902de01f826f01be02341468b7d04ea0f74053804924e21c6413686030dce03ac2ac827f119223a447688d110c21a6c29d82e90e7e236c413832b0f1202dc46b427f851a037c29e853f13ae24544c2888d065602448fb929681d700fc13780df011a012418a811502264c9c2c480eb008206cc30e8623085a262a075c6e70092180c01f83dd04da49c414680eb007e0a3413a83dd009209b430180130dce232c46488ed11a221840e382e9021214c4164888e81d709fc0758b8905ce261213fc79d0f421e244158af7141e26144468091098e02ca137c113022a4c9c024860304ea023406f85890dce14ac2a485410a9621b4299814f0c46455437d92d105e606cc2f6804100f30a5c46c89c1257a2bda01fc0490c06004c13a808d01be162437380790656132c13785650a5615042a5886d0a6618040a786230e660bcc0ec92cb0bda06e40d9803f04da010414b827f12b50a5e161829701d61e7c3d087d910561d0c4eb889713fd0b0e46d88e50a16225c1c788330fa90a5e082830705de0b9c4eb8a0f13fe261420a8629050e131c446427f91b2248c4e088ff020a0b0c17789f284df023403c84cb01be004c18c82418bae21120f3c66b0cd101e6024808d01be090418e807903ce18ec399886d1315079e03c8049011a037c2c4898b029f15242a5861a80f3090419183170bea0124301801304ea104c2b992b50d62190403c92510dca0f0c534871903ce06640a7826f04fe25544ac883d002a48f213fc11502260b0c6cc89e3124109be47a82c311dd053e2f7814f11ee23d447d88c9121e20dc44c826f05ce4bd20a7c3c31266053a120c241052e18d404684cf0092037c300831924a217d495a85770e32129c13a850101b1090631a831b06d5053e0a7827104fe26020a7c5ef022a044c9648633100e1de4821814f084648f4439823f04823ce2211c91d023225520a7cebd029e108a3bcc1131772316a358c0290fce01dc5344635811a0a5c267804901be162431a81b90e9e1de418c85490d611de6024874f0b121d24179861d0ebb10b431146358bea0a5c05d86348e93012400980df0b1a160c2c487070e6618e430d84290bf518d6024808d099e494431a92710e321c1425747198b1a3272382c275171a023231ac049011a162431a81b90a92152c358c53305e6188a14bc5f5009209d40468589014e0a5c04384c90c6a15242a585330c024b3c31146358092023406f858d24a20c6425792b50c5b1d1c52c460190da) (q (ReplayFast.packedGroup 6 0x25ca3d0c5830b7a0454089802702ca0f0c4958d6a8f3f48ac18c479d93ea0d1c4d94799927e251419a893c8f1b25044a3834712791e2608a862704ce0ffc310897c8ef3162431183ee8edf02e468b476988ba19c23afc0f306311d263598b870d751cfe17b875a87f710ac83743eb87d60fea392c1a9034a374a38ec43b00b91c6669181a31ab11c5e3e587d68e23014c013470d88620e02384c2f3056d1c1608981648e0716a45d180a68def2d7407443778b1641320b7cbaf06ee0d5a091c13902de048a375c1fd059e07e2364c2d50115083e2e9820f0d910f063ac81b30c450ef61e083bd06310ed657893090eb2187c18b83b48dbf002c0048d4a8d93052c2d646c39a3e068c6aa44a186aa42ac25092e086ef0ddc18c422b845606e2140d0a504dd02d614080b48d5f193c392868c88d3076c97f41e788d2079a351c711184511460a2810e851304f41e691c483cf15fc22885990b2a07ec0f382888d1f11c45b44673a066461c1d743ad84322f02184c3d9082105c6005800302e2408a163c013189909ee34783ad16be1fb44058817058e1b24184827b0e3a19ca163c6710cda0b1c38e468f8ec61d9433642898cbe113c90d868f05121abc916466b85e64c12330c4350e5918d647988f1000918ce19790a28c630a2c9684629851a047a300c863000917de26284bb14f117d607780d08bdf132c25443a38b8e164c1d145ed806e05f48a245db8d7e1a8a27bc747187e313427b86b484a70aac0dc821504a61c222d8cbad074e0f0418c43fb87f60c622d1c14b18f5168660e90148ab300cc0178de48a97133c544453f85ea016229ec5c322ba16f2299d1390b79149e009832f0c9e31e2292c36702961c5a28ac5490edd131e26381be8a131b342ca8bd10b8610dc1c144f78d02335a277c31726bd131e2b2902a898712d4284425184e60942085c10b199512be2359206893f16840f543ef83760fba24ac24d142110fe14992d4816f115405b44238aca17da210ca7712d50676301819c8807196491043f789764b621f6c4f709dd0f76198912486230abc90e430789a61492166ca2103950b2e2a888208587193483f42978b2a4cf213fc02f20a109e617492dc84eb08bc3b4426f8b2a421211cc40306a9079e169937a8397147c9a141bf89a24b8a0c3c5cf22e5060e35b854b0d6903a635d86b519de4dd42a6808d899a0c6203cc435079501de17f82f9014d01a643a887d066a21da01fc27305022602010c1130c6216c2009c08d0e82004c0108069058600fc009806919a200840f38077008209d404680df0b120c642998249016620440f2864680d3008404680df0b1210cc39683190ebe149c436402183ce01dc02080690042004c13a808d01be162408a81130dce01e418c854b10da053c0db88f1119a25044a689cb12a64b2420c8af710522004319859f0b46253c93892f7089501e60f38565030e162430d827501d2034203bc013011a037c0c18069007e004c13a808d00f201dc0c385410a9614cc8ea81bf00c20bcc25e41bf822606dc48b89cb1b8e0614710418780d2008401f801304ea023406f8583063225dc0c38431086a00a42e0805b0eee06dc47841878dbe16241d280df036e245c4a0893f129a176c11c83550bae00ea03bc01301be01dc03c8069007e09d404685650a5615042a591d50842191c466894112a606f40f282ef1076106c166407981be01e40c384330395061e03c802104ea023423880df0b0616240a78b9d0c360c643a78431086a0d5435885c1083e09fc1e18d25210237da03cc02104ea023406f85830b1206fc20f8079029e2e7430d83190bae061c2e084a704de09fc14b86f704f10a5e01f808d0b1a160c2c491290e1909fe93886ea84f3440401f426f807e1c0c880407984ea06fc03081b101be107c28a8603011a1b9c21d8615063214ac2a08601037249c403c41bf811a037c2c481bf063214cc0a780b304930bcc62f41bf80261624161861b0c3e1d3c36e803a80d3004c04680df0b1206640f380690166187c03bc319087610cc01d406984ea06640f3806100ee00fc009808d01be16240f58069063215042a5886d0ebe47540df82491396381c7108185124a1f144914249811a152c01f854123aa339432341bf8e2200fc8ea82750332018400983ab037e272c8a481e5006d06fe0f58be91c4101a613a819903ce018403b81eb004200fc00985830aca25dc0348433086210d42e0835500521ddc477890118d206fa034c1eb022600ec03e8439087609e4710818500d1079e009808d01be060e2a484b1063101de0cc801304ea023406f858900ee02cc18c84b10b12187c21d8810816715242a5862280ef06a4020803f0026023406f8589034601dc2a485410a961d7c8ea8f2904de3cec24f849501fe10fc5ca4077834607240d4803f002609d406f831912ee3cec0c288cb0306012c2178924804300fc0098275011a037c2c480b300ee06640f385650a9215042a5853300c21d7c8ea8299226e272c124881103c20204010835504df07240d18f3b1e523c840c283d9124909260f58e0722ae3882120c18502f1079e04680df0b12079c281875e839306a408981c883cf037c18c80130962037c18c8013011a09040f3827500ee066406f83190f1e00fc009897701660d5413f82490472176c13781991022) (ReplayFast.packedGroup 6 0x1e6c44581a507fa3a62243c113062a0c5c25d4119812610ac06f832b002616340898979023227d42a7861920de4a1c4a384d90d6e231c43f87f517460c5418b9277090e241c25dc16106fe058a243c583027e04d448f85bf1c91046606f809306561cd4243811906ba0fdc943411981be024c19584bb120e121c2c687350d76279c009811301ae27ec693896105a20b4c49389f102321ba478344bb890e12ec04945f789b2008c869455ba4e2423a25dc42b0026037c08980d71a4e034c3f6831d0aa205840b1837f0631121e06f80930856150c18c80e589b2422a049c0df097610a4049831903960fda049c093090e039225dc09324820392243c4db0ab508fe08a82e726c20982072c0e5012620ac06f8365090e0b9c1438833047d121e25d80e51056024c1b280df090e4b9a2aec11507fe3d8c3ea894a897703942c6882b0d76024c1b2835701be160c08985c306ba12ec82787ed10660c6421687fd078621cc77b8f390cea3a4225dc82b012603941b280df090f00a4217847788c60c621b2c58d022a136c359826706ba031c37a40e5812620ac2a780e5043e050211fc31914b6413a0a0c0130b1a1d6c0a088c703430a1c435414181be136c97386b1063103962a780931056004c06f858d022a0a44072906f09b6050413088c68283153c009858d0b06044c18b82fd02c61adc3fa85bc81cb207c049c82b0226024c0728141085e07840b1823f06ca153c17b81a086cb0d94231c54307ef15440694391905a39421b2c23f05ce163441586bb053203940498113028207840b1842f06ae037c2c4831906ca4b9420780490f9a11e430e863706ba3a5471f8db7005e09021b2c0e50126044c0a081e10c5508fe0728093022605040f08161047e0d9438880d086cb20cc410423f8626037c0a0842f10660c64072882b047e13742358115022608c4042423f81be05042178833104d0686009858d022a098446383f70eb105060728093004e03ae3ca803681cb4194049c0eb01ca024c41581a1028249c423b886b05f21e3a0a0c82b01d6039417388330126037c40c81408343039408a809301ea22cc13040eb81ca0b9c419811504ce024c015882b06ae037c2c6858301d6068406c87e901ea098493885c310321acc18c871d09ba0f0c22a8d791a762d0c6c641a19056024c08a80e504ce0b9c419801301be163428283eb07fa11e480940eb8fca24aa072c093008200ac41580df0b1a0e4421780530f9a03ac196886311ee23242fb80e503421aec231906e834320ac48388fb06ae04540d0869d121e11dc1c541a19d220d9c73840eb9056024c1c880530f9a03ac02a842f008200ac1ab8583022a044c2e183f70342200423b84850c4e49b4289862104e612ec61d8e711cc238fc23d823f028623ec46483650aba2b6a242c90710fe005c4d3447781be16343ce879e83431f3469a8d31034249b21fbc0df0b1a1aec369906e834334c43f98d3f11ee24e44bc88d1090a09f40d091f307ed0e46049802b10560f34009858d0b0624ac1c885c30b8211dc02c87cd0332186430b8d410d7634f45738d3e88ef10b406f80f7104d0e464958093008200ac415801301be1634504839100b203d407b87df0d76294424384768fbf24ac01587f311ee24e44b7886f038209f4262842517c10e46049802b1056004c2c6861900ae1dac35d87cd0fe6205c69d4093805620ac009858d0b0620d44958093036e18642d086170d7617043f988171049024e0158835125620ac0098583022a024c21683910fbe170c41c87cd1a66350469889191a3120e606f8551104f11e418c47df872200ac41a892b10560d5c08988250fbe21a43f988f7118625ba3efc92b00561f7c69888bd1a310e46049842d10560d5c06f858d022a099c17388330632103c30984790d65024e0158835125620ac1ab80130b0604542e08827104a49c442a88390ae61b8c430886905ce21ac17d839101261b0c414928290d3163435d8b5d0f992186495802b0fbe4cec69a4855a4e216342b1854f10661b8c41ec2e70d7520e601588351256160c2e08825104e20ac1ab801301be162418c840f0c3a28dc23187f3102d20d641583570026037c2c48115085e328c0408387062e0c7460e82b710660c64207861d08c61d62419c543234920ae06f85490f5e262a414c1150d86044c0d18d190cea346a412c1151a4a35744128d6a904f24ac01585830b861e841e18d251aba20967918d3a90430404068481f8852490240cc5830b8600ac1f8842d085e0f0c495880e902f25bc47b85a512fd203e08a8d5d1ad634ec8678d968e3b004c38e86130c920c5c9244805a502004c6ae899b1b39200693e886e8ffb160c2e180130fe623dc4b8928123e236723f9c1151ae21fcc6aa47f58c261d5a3f9cd71253234c2173c7ed05e221aa072c2e70122039497647ed8026045418a831b056d1fa602b80d28fcb014c0684605921a245430289008e3b10b438e448d8a6a0d1c44887e5091908163b28209040a43023ecc115231a099a3ebc06105f212f23eac1a51f8d024e049887088c7163423147cda4ee0fcc43f40939322024c46a47cb885a18723cec58d1425182e3ce860b0f191f163928e0680ef16240db807724d11f0e2d480a68b4304542d047c180260a9474d43918722251a3dfcdfb1c262e4c6d947a7a4b2)))) (q (q (ReplayFast.packedGroup 6 0x442407f83910aba40bc6ef40ed81be03b418c84cf09b202f4848836481db0c542b1904f01a2034c2a082f10159037606880d316420372072c0f30026045415b826301b203762a080ac816f008c2c491e6816b008c1aa87f30f4e34d2044c0232581015602a867b022a044c2254055822a044c37d801301be1cbc16980d101ae151c33c40238112015408a81130bbe008a036c4cd0d9e1b6a011c06d0112015406f80b700461c7c413402380da02d4044805524e2008c06f858910961ebc18c84cd06ae13b405480ab081e300433e86ad0da6400430e40b7896201b4044805501be209a05ac05501be01b494340218b1218741b783631f4a008410940b18b1218742c185c111f6204c252406d80da008a044c05509b6008c06f87af063201b6079853880d3129423b8d2906de23ea02ac37900aa01b40f28205096615cc0728023011e004c06f858d0b0602d4006802b203601a418d82850516057c05380ab0c9603bc26485d520f61a441e2872f01b901a61028023016a03940158055002601a407880ef249202243a080aa812f02dc04b895e811316343e486b304d501a602a806d03ca008c07280b50056044c0b1859f040a0034259808f002602a405384c90926123c2d490ef0a220b6c06c82cd0112045408993370cc601a405887f70f0a283c83c88e8816b01b402a820500460e1c2f584ec80db081407281130232133c264802700da059407691f7011101b601182050232124c00980550ac61fd407284cf004e12442c184b3011e0f3408985c312561dac0368425016a1eac6a344259aba48f4402813c816b044c9408013118605144d689b31ac6358434d91f080db24ac47d890f10c620dc47880b5084a070c3c5877500d9046602a82050966158c2b980e50046023c2c6835706f2009c27680a90156103c07881190c261acc135867d12561fb414181ed8b06170c2c686b3002604540f68d5d1b3a35ac6cd83a1854a40420f6c115022607b436183a11a36068c6a143a18b06170c1ab801302260e844618145250626221d0c907121e218c47a891504121a645cf4379840a02f40114055840a008c05e837900aa039401184ed084d0de6072837900aa00a41e185830b7a08140118013099e124c3d0892b1b3a48f48f84055840a008c00980550742133c24987028743015410285630046004c1d08af3174602b21d0c0e506ae004c1bc82050ae6008c2c681150d6e404c12f83a1017a2ecc18e81dd056e00f484d80d68743158c011801301be163402984ed07fa48442f94055840a008c2c6805509261aca02ac0e506f20f0c2c185bd040a008c00985890742014c378805524c602f401584ed014e11c411984770426204c0108d9d0d52366a23bc4a51b2e1b047d243a1840a158c2b980e5004616241d084cf01820d5c651861d081d0e8601180e5040a0de406185830b7a158c2b98589022a0e845d98ca3062e1874131840f092202aa061c5730646030c5d943798b0603942de82050ac615cc01180130b12044c0b280c12036009c1d0926f050a029c05580ef0926103c5d1861c840b0394011801301be163410280f101de03cc18c842d085e109c050809f06ae231c35b835d08c60a44011858301ca037c10280f3063210b42de80ef085e109c05083570b1a027c35b80f10026231c1ae837908c7160c2de8113078600a477b8f391f52366c0a186c0884f160c2de8013004e1e8438283c312560f1e6ae8d9d1a4a0f1c1528c50840b08141f9c7ed01a1081610280d086f3039401180ed01720e82102c0df040a15243d7831885c30c5c18e82b6840b008c06f858d015a144435987af20dd039601180df0b1a0cac21580e520de0c6435980f305c220ca0b7c013022a053616782b68233004c2c681150c3242843598262812f02dc334866713bd024e00981151f0e0a947f5402381be008c08a82670b1a024c19582e710664a1c35982fd10d610ac18c84d105061364044402381be024c195858d00461aec35b854f250d008e04980df0656004c01182050ac6135c1ae8759007f2e8c84840238046046406f80930656044c01f82050ac646a404b85f702de0de424a814d0fe5025e0898e511c7e025c0a2837f1d21081606f8093085611da01fc0930856037c01f8477004604fc08c80930ac613648d4837f06f200943138205097604f2102c1190c4e008c06f80930656044c1f9907d00a6051465287dc807f024c21580df007e118c8458318812f044c7288e3f028634fa01fc0930856037c26c80cd06321fb44194023812610ac06f832b012e23dc2ad861706ba18ac01f83190aa220cc3e687ed0046033201fc0df01260cac04b88f70ab6185c1ae862b130a04644c084b9022a044c2b184d92352121c43783f3021200fc080805300ae20fc49c81c305da109c1bc907d13ca08140f7442783861c14922859f12fe181c2138a448c2f10ac00980df0a9e41bc2438758812f0464049842b01be0cac00980970aa22e8c18c86210c2e18ae25d862a8c2f46a426c80df0226025443185f702de0de40b245f7822a24bc31340978232037c049832b0026185c04b86190c4218ac3e685f70f6d025e31a80970ab6253c34e862b8272394230bc5390c2d18861ae869f0ab6245230bc119012610ac06f832b00264a1c18c84d907e612ec1ae869d0eb2121c48744bb9ca2) (q (ReplayFast.packedGroup 6 0x37c855807509b20c6407b808900c2007c0eb808d16d2067c2d58ce301ba034404582d122b600f2046c3f3209d01d602480df00ea023426d80a4811b01d4024858d022a023435b86b3050e0bf42fa8260811b008c082808d01ea0182046c10505f20c04046410580ea0124061808d050e19f43ec408d86ba0232061c0131746496c3ac408d80aa2da40468075009216342c18105132227bc06180830d16276c3328092818727bc2c685830d1a030a082cb6900ea012406f839d014b318c18c408d804642ac4e989f1135e260c0528a0a80eb01d404680e6814b0d1c34e80a480eb01d402480230026037c03082f501ee0c640828205174504163f6858d0d6614445b4836481cf02d401182f30ad212f2046c0750046004c2c68589022a023417386b701ce188c17982b705a20b74011858d00ea023417386b701ce1fb4024805b0d960d948bf904e81cf004c5d18aff01a5023603a80230092037c2c680ef1912067c06986b30a8a499203ac0b50fda010402480550046004c06f811509b60c64295821b01ee1fac03082f3097a185496882b70c060ae4168807505ce14440478697011a1d8c082816f00ee256446b89b311f6039c490416f8046275c46d895d1202039c492410591c227d44b08927120e039e08280e705de09dc0e385b2811b008c4e989af13e201de25b848c80eb01245b4917f25cd012606f8077042601d43f580490436209a024c07701be0124266808d06321534069404982de008c855807700ea1fac2c482130092187c9388113016a058c0f280df05ee0bd4178826b139602a43e683190db23a5a0b7c16f042502d6009811505c101d603b80df104e01d4015802306aa084c03b92710b0616242b182c10a221b8c96185c1016a09241c3892b0fe625cc41f8939008e07146908d2901661e9a05ac21300ee49c41608511258602dc03a802b00460d5406f811501ee034c04684f50f9a02d41c8848507162002160c21300ee49c401180df0b1a03b4160806104360bcc06984bd0c2a0234054883c858301dc93880ed016e01d401582130532008c1608249070e24ac40885ed1a450b0603b927101da01d410980230b0617048da816f00ea00ac1098023062e0bc404087771039086e011858901ee016c03082f301a612f42a286f080eb086c03b84d700ea0e0a0b7c16f010909ae10980230b120bdc17a82f30c46272c1358554843701dc06f84d70632008c65590aa80eb037c03b84d7063249c4011802500ea1b8c95f8a6080eb037c03b84d70632084c011858916fe16d410d80f700c201d417980d3172e06d210dc0770b6a037c26b8319016e084c01180130b12045410d82b705ee0bd417882f30c36272c069826b816e0fbc96180770046037c2c684df011a13d43df86bb0f9a100495180fe8437015406f85830b120b442fc8cb28427035c03b80df01a2151c413408d8a8202320f6c0230226371c0f58dbf1b7a0f5c4a041e580ee49c406f8663010e134c18c81e5010903b624b8023257e163407641e59496318a076c0f301f203dc43586f681872584333809280ef004c06f808500ee0c64631816f13f60bdc07c8541042501de04380850046004c06f858d0b12045408985630e822d6c268846b08ca01dc99b88a501da0c543f691f70516231c06b802b06ba14140f683a501860eac52a40ed8226045499b81ff0026037c2c6823114960c4c06b88c70a0a0d740f680c31d42159c73040c3822a030c7b78f8718ba3d52061c02304860f9c3d38fa080ef045408993270ac6008c00980df0b1a162434b86b322c20bf459082830eb6034406b82610462419c282808f01de4ce430f80770c96167c433821b117d01de0118af480ab004c06f805501da079403b80c306321d640688205010a2d2c04342058b1a045426786b7050e027c1304119920a23ec19a88fe8187154c2a280d280ef01dc06f82050a9a0c6426780c3010d01de061858d00aa01dc35a820501da0794227835d058207b408c80b704d620b208cc2c10186037c18c8119010d0b0603b820501be03cc4528318818701dc10280df0582030c07993670155030e03b8055040a0b041ae80131696163435a80ed03ca045408983571d42398415289572542030c05b888a86af01dc02a820505820d740098b4b0b1a1ad407681e501be09ac645831884d7163408a80b70a8e03dc22981ed0bca0ffc7918f6283db008c8558013022a189c78b8f47054a2642061c0df0b1a160c2578318814b04547388f2504863d5203bc20501da079402a802301be163408a80a5050a0a1c141826b05821acc133808f01e603bc03b83190966134401580c3125607b2160c54d19f102962c6811504c621ac05286b284d7004c06f858d0b060c6c14186910e5d081607680d103cb004c08a82c081db015406f80ed03ca081418c835104d5084e2c6811501521acc133821286a3151417b80d884d7163408a826b05e203642a080a9113d09ae5c682138b1a060c96180b70f9a0d741c8420581be004c189872f08d603b404341e581da037c07c8319211601540f280df00260c4c07c831901da0db439741e581f203b467c808681db037c076830301f203c418c84cf023313641b240ed81be015407680c7063202dc06f801306261cc418b83150046163405c835101a2034c14c866b05e20bdc2a086b706ba) (ReplayFast.packedGroup 6 0x160c2e0861b0026159498486ab07860f1c3d040e19aba24646ce40a9807e004c3e180a8807f02e401f40b58b0617040118075016a27344d189010b4a0b143c340b580ea160c2e0802306aa012405a88fb11920d8402580b6816b06dc0118355016a235c096804b1bb605140f640b586c2169405b804b11cd01d60db85830b82008c1aa8941129a24f447885a500931ecc0248fbf07b23e92024c3e107be3e3a01fc03f003e1594011801301be1624024807508660e9405a849d0be503760118777023102d60118589003e10cc1d280b50876016c21b85650026037431c86410782212c01d40dd804616241d2805b06aa06dc1f7881103da03940118589074a06dc3cc80c380460d543e280b70186071205ac01f0aca004c06f8b1701a501d606e8075036e00fc011801f01d610d4408857301be12842188565016a036463480e0816b06dc00f85650046004c2c18113016a1cfc98689cb0b8202c40108d2881d700fc0118589074a034c070c0dd00ea06dc00f857300922f3c01f85650046004c06f8505216a12741f7910b1396038440881ed01cb376c69491ef1c4d038600f80230b0610e4255927107a61b2c2e040dd809200fc00f85650046004c06f85890c36187c1808759093a03748a38435074a17ca06ec0230b12186c30f8301012d012601f801f0aca008c0098589215602b41438049086e037430d8a3708420e1206ec01f086e10c421c936f050e1594009858d022a044c06e930d0aae0c5c65c826281bb008c8558589074a06dc40881ed003e159400980dd0eee16ec2b78a37139503760118811003e104c31a88371202232448381c30a6a0ca2024c0a50091030e1eb8363134502de0bb8dfa80d3008c408805b21561ddc31a928902ee01a2052c793003d012601f80ad0046162402481050c3e097c03a809798021b7401b40758046007c039914680ab0f0c01190ab114e4a246fb4049807e02b41438233003e008c2b2801302261f5c0db820104be1d6c4e580491bb6371c2dd813a8093008c2c188110d96170420684a511e100fe00f8023002603bc04f80f1014242ac05c805506460c3c03a8ba3020a06dc4e58049012e3d04713803f1f61025e2c1835d07a6170436580ea81270d8c87f4049836e008c855801f0b1210c41d2809306ba4b7c2ab87150092376c7908f2906123cba049c0230b12007c21883a506b6389c7d884e51f8d01d600f85650046004c2c685890d761d6c15d861f180200da02ac023014203c404f80ef003e1594009858d0b1206cc02a86bb0eb60aec2ee861e80ab03c407781b30172044c9868023014242ac04f801f00262e8c0b7804900aa377c6ed8de11ba21cdc4e589d7086e182a02ac0ef013e028405c8113261a03c40d98013174605bc0248023215601547a08f2106ba02ec96f81b90e2a08b4797808b08fe453a024c04900aa01d40d18953251a24e203ac1131b423fb47804055804642ac00f8589139603840d484370866254c4a089470f1a0e941ef869f1f2d012601190ab003e162402489cb01c210dc21983a50ef209146ff81a50f19012608a81131a52389c6e38ded0286091447b403f83461e3200fc0df009201d401f8093003e02b4060875e803f00fc00f80490046037c2c480c5018e0c6402a81b72672025c2a982ff0c3607640dc4097803e015499c81b701be00fc02480c70632008c2c480970c360924631405581be00fc02480c7063202dc049802300ea42ac00f858d0b12030c069854509ea1aec31180550c4e271c4a392c511c10156049858d00ea037c01f8049018e0c6406180d30a8a1aec01185890c4613d405292df0cc602dc855801f0ef2137c63180b500aa037462085d50c8e272c07f87bf048a100206ec0231142223c12282430a0d030e06f803f0092031c18c8c63016e0314049802300ea42ac00f80130b1a1624067855301da1ec42298d270ef20ae405292df0cc6030c31380dd00aa0394374850d17c61c6c450881520e609e2072c02300ea42ac2c684530c4e02dc049897d0f12033612282431cf90156049801f00aa260c066895081bb024c00f898512a6033612282430f35030e03a805513e222d44fa89e70dd22f8a052c0b70126008c03a90ab003e0d7407f839101c215742fb819d1bbd025e009811506a242fa049c049050e08fc02480b9007f01d4024858d007e024c97386b30d6e0bf40d0409381be024c05280bd0091024e02480df24ca02d40498075007e16ac07680dd0115024e03a803f0b56007c024801301be045426a831901da318c05680b505e2020415b808985a200da01fc0750092037c01f84d50632039426a904f0fda318a01fc0750092004c08a808904ce4b9c049904f019a158c37a8ff906ba00fc0a040938b06163402a804901124b9c345811504ce01d408983150fda0a3414880c3012e0d746d18f030126206c7a2408980ea012406f808909b20c64072c0f309d202b2044c04901be022418b831d0646039493240898b06007c024805501be1634089930d0102067c04484db25be0c6434980f301b9067e03a801f0046162492f816f8046004c2c480f301e20f02082c0230026162430f861b1746067a044c5830b86008c03a90ab003e012400981b70c9222ac2318ba3013e0d7203ac04901be01d200fc04901be007c03ac4cf19560c6200fc0490046))) (q (ReplayFast.packedGroup 6 0x1fb414682870d6e007c2b2801301be0fa40458b1701ad00860118589002a186c30f8301007e007c2b28021194a1684600804700aa218c42285e8808f008c2c4861f003e186c1808c0101c1008600f8021008e015600f88df0046162400a861b002200fc2c185c1065a4a0402a90b71ab901560118355007e007c2b985650026145c02a87ef146e22144bf809513d501560118355007e007c2b985650026145c2d287ef146e21d44b78095134d011e00f80150082008c2c4861b0c0600fc2b985650826243441b81d1008e325c035877b0fa600e42188355078617643f78906808f007c010c8df1255005600f80230b06005405280210b8210e42188047036e016c07a87730075011e0118589003e00542c180a50042170421883a508720bac04c80b1002200fc2b98565002623c402e92b307de03b44e580470eae1fbc51b881110d23462010c0a5002a02642cf801f039a008421c80b6804300444a6803f003e1594011801301ca20ec02e81010eb6233440889cb147e254a00ac011003e008c2c4811302ca008421b843b08660d541d28055128220ec478893d00ba0054461804880ab007c21d8023036e0c2c07a805a8043044c0b28011007e007c2b985650046004c08a802100aa129431a8837120224340db80e71942010402d80f511f224542b4877305c60c8c60e88ef209e23dc27582bd10c623fc1398431021624ac2d38d6e80ab044c0b28011003e1594011801300aa18d4650860480ab00840898165007e007c2b985650046004c08a8777065a011c2b480e719420c8c60e904f00aa10c41aa892b101e4a0440b82431a864a0c37e89a080ab008c02381b710ca15a2023c03f004608444e5402182260594008801f0046162421c8435074a01cc03a4011803e008c0cc801100e60172008c199007e007c2b2802300260084956817f00d2026405480ed016201540e480b508720044408814325ca3d0c1528046816b026401f801f0aca008c05a80b71022039408040b7803e160c21d81e10b7a49c484640b5803e160c2e0843b1255004601f801f0aca008c2c48439086220441d2810101ca004202ac021015201a40118199003e4ab40f585bb00a902c600f802317ed02a601080690132008c0cc801f255a00fc2b280130352130405489cb16ba1d5c3ad8315062e0bf484687cd0d560baa054c1a900d2008c0cc801f00424ab42c4843708660e940614099807e007c2b9904f25ce0a441754069803e1e4c01081050042160c00f837d0b8204fc2de802316fe0664956803f0ae615940098027015e01a44e581a902ee1d5c3ad87ef0d9a0c4c106849f235d01a60118199003e0084956817f007e159400980551022038c97280470f8201a41528f42808f008c4c68047108101a60118199003e0084956817f0486026202ac0230332007c01092ad02fe00fc26086f31bb500860cc80230b120084034861f00a901a600f8113086e10ec3f380270522179a02ac021003e044c02a8431086a009c01482910f02058a02ac021003e015403e806880ab008c2c483a502fe00840cc803f003e2d744e5808d087a0d6c1ba80a903d6015426040a983463c842728f28811b01f400f4069804616241d2817f0042066401f801f087a20441ad837503d61f1426080b72646015633a8dda8043066401f801f0046044c0b28055011a01a40108439015220443bb84c1121a24043048ddb0de605fa054c01f004210e40cc805500d2023401f85730aca008c0808b5d062a272c82780ea8043066402a8069011a044c0b2803f003e15cc2b28023004210d4495904f25ce0c5408088aa8043008c1aa819900aa01a4046811302ca00fc2c483a5016a2d7401080b080d302340898165007e007c2b985650026163421b843b086624ac82792e7062a1fb414381010eb6036435a80690d8a0372046c11302ca00fc00f85730046162430f8623086e10ec5ae808d125501560cc801f0046162408a86c300aa03b430f8437086602a2076c03f1a52357c7918d3c8153008c1aa803f104a16241d287191052355c9ad8d1c80ab06a40e2403f803e1e4c01f4011802220da01fc03f003e15cc20980230b1e16240898055015203b421c843506aa0e9408281191912272c03e8165094a11dc05880750c02224c47f890d120224541e184c5021214643b3853b05da49c43718697214d04660768055007e008c0db87610fae029a082c01f0872160c08985c10b7a0784938807d02c103b602a80a9007e007c20980230026162408a82a7228e06dc4e5803701d6167c076843106e60df41d283ef020a0464408801101e2211c41b883b10b620bc4298bf3038214ec176827d0ff6410c83982b90e860adc14e88408233044c6e38d291c0e001c8d04011804600444a088f1256635ec1ec8d868023008c0238879120200440d18d5e820b00fc01b80e501ff0c8404240ed8b06009c1a985c081d706dc011811301d6009c0b284a5125620dc4808635008e34a2075c8df003d039600f8113062a0c5c846932d02c502a600f856500261d6c18180a881c321144954055803e008c2c4861b0c3e0c04054805501de0aec53340558046004c00f85650b12186c30f803f0b06044c2188435228e009c84f85c1125603940558a3707861e84070805481cb007c21a803f0862008c8a381130b12187c013909f1256) (q (ReplayFast.packedGroup 6 0x31aa1c8c1850f510e2e0e7802101320b020e7d1a1039d0dc6188835d993e1c9a0e7c0211ace1a1486381ff044208cc6c4845d18ea04946c2813f158a0d6c86a91e11b0d042e6bb8d6902161a146c781ff039d0d5e0a1812280ab468402a430f81de2994291841e80d313ec07b80d280ab0e2c046805500420d5c034806f00720eac1b880b90cea39ca034c08d00421b9c33a800302e207fc104839100d20d740c28123027e41041ce8c2b01161154187439d81de45f4909835b237901a60b881ff0cea05ac3908103171611541ce81f300d2111c14c91911cf90e7612287211716021405c8e7c87230d4c73d435d86a639da1abc0050b1600fc7ac820f00de00dc01c83ab06e202e40628e57090231741ab8f6106ba289c1b58bbb01ad0e2e046803f00aa00847a4806f00720eac1b880b90cea39921c3c29923210df626f91d486f31a1432e90f3041e01bc27984fb062200dc01c831906420de202ac68503fe01540464379886245fa02ac125027e43cc107917f09e613ec02a4375a18e1a14141934e86e70d8c56a43719a022a221b6c13f01490d9614c905e83cf0eac22c81e707450d760ae8a2886af395c1338f63095a09344bd8004811b002c046406988fe091403486a686ab06941eb8942811b0084046876d234200fc6f986751b5e0d4c691814318f6478c70381cd1c150d4e05c808503fe05c21a8c2930d690cee0848fb6865b0d1430183e1036e06ec4a1432981ae034489984df05fe111c314877e861f2c445818445088e14b428584b7083a217a046c00b01190c2e188826885eb172430786ee85df2eac8058cd085db0eac8ac42df807e3d32046d1a1011a008416f8de508a23d6a16fc0210d0a431c0ff8233212e0ebc70142dd807e3e3a13dc5cd0caa1d1c80f827883db0f6431b859303460da208ac3b104f502368d08021011a14048d8847115be379432d833305ba04540f68f5c822b3d2408a8b0b069d0b7632d849b0932395c3da8f62811b008416f876d1c02379434290c7056a07fc1768125027e0b7486a8c2d06b60bbc0468cf51a0636ba177c68302050bb611991e11c0d0bae12590d485cf10a420442df80421db46f28df30d0a042c0ff82dd839e3812160c03f1e910af61eb839a8577426c99942b9a2021c540eb810d04424a42153c5cd0e8e1d7498a429d8a9218ca140c6cd176909f612f8c3e84f31d1c32a85cd201a1c1c290873281cf039c39d4277868e2b12139d03d03f5042e197810a84d708cc1d7425b82063e52003c143000e048c0014249a1922c441ad845509b908fe23884ec823b07bc08e813a847b02f476080a681330264342423b87c20d2a10dc47f09f9084e32e867284231a8c2fc420f86fe031c544420d8b260502102c3e915ea2bba100c65d04b500662d69203003106ae1f081aa83db06145df41d1806607420f5c6370bf1079e0be8aec8217197408541e580623bca0ebc22103cd008e1e6835b004507461eb8a40839f061409341cd8e8e173409d81390466066461f823b0c4507260d281c587ae0b7a0e0c3d71791068632c937103f9067e01992cd00060cec569419d828a04e20bfc1ff181d05de0d2817a8023004427b416f8022195a0b0c01107b90506008906a825b00443d141198022422208ac01117b5044e008823c82170044831410980223ff2083c0110b21036e0c280da820b0694076c3d7234d03ae9b6879081cf1af433640e588ba472a071c10308aa2c0a070c3d70f55037e2c987470c6e4b2c5ee83cd03320da206ec3b3248e4324627900708be118420b852f207d036e005828108aa491a061c45915fa2f7205bc47f17cd02d61eb81a5006605ec308839a816307fc84b40a9848a4782052c35b22fd02660ff8d5a812b05f41d1408da1aa3c5461640698d7a01a203ac31b20a901ae0a1813b145a356a002c011000901a61a68b91027501561be8318808f00ac96f85c2807f00448434023a31e4b2c35e87b88043004482b401f879a083a00ac4d509a2009a009c6d306fe16f2008c1130b12008c00f84130aca15cc01f8015001a01a42188433086a0d54013802905220044009804100ba016c03581d5039e058c301861b231e167c3f78055192e18bc4218847109a26743fd4013803e159403485730792011c00a801f00d210c421a80290226341401b4011802a007c0348431086a00a421980110026037c2ea806b008e1cc401081d503b61ce2010c0df0baa004c03580470e62005400f8069086210d40138029052210cc00880230b12044c0dc819700421ce2023c015003e01a42188435004e00a4148811306260c7499c81630b3e011a035c015003e01a42188435004e00fc2b980290522008c1aa8433001a159400980df0b12044c020805d00b6075417f81cf02c606e4301861b0b3e43b415c93090fde1b3402a872b0ece325c421884710ae20c4426851b020e036c3cb855e80d300e4046801480ab005400f837d0b3e00342098023135627344f588910e2e0dc2023c023003e10cc2c4861f086a004441d894d002a003401f8565002604043ad88111396325a010c4bf036d005600f8793002a007c01185830b12187c010870503aa423493890ed239216f2010c0230b12005430d861f0602007c010807314d10086009801f0aca008c00a85890c3e186c984803f0ae61634010904f25ce) (ReplayFast.packedGroup 6 0xcc68541c1813602d41c6836f068a3abc05c8087000a10040dd8dc7036e06861ec8750822301dc22240b58826026e0e8809b1c6e08340d08ea919363bbc08b80b51de20f541558201037204441d583b31dd217242c98c9f0c8617ea0d0ce371d76433c754409b83a20dbc1b981c106fa1084010802f090208dc1a281e904ba3a9c7708dbf19363b8c3668379069a06841ad823301362a221b9c1d1082e070601983d723a246843d581c106e638ec0828a30882f105c0108eb88843000c687837c882f0df401090cf1d4d0df60108e3486e70f5c0e087ab1c7108ee64f91c0841b008476c41d183a20dbc0108ea9034a10842128dc083a30dbc20b837300660f5c1c6834523a20df40dd81b70f56074411d820d034a0cb64a18004841b3ab46dc8eab0b9206a4196820c847700cc6e691a108160cdc11d437d817200cc8e883d701de108427693691d5a11c45a88a41046e0e6c75a837d1d6110961968004884303bc2c2936886e7105c1b780331e66102c8d083ab066e08ec80e8372845b08b4042441786de008405c8005010e3a9c0d28401065a36fa200c0b901de40742768ff101a60ae4396436f88020dbc8d08416883b0e0c29944178802104e0108ede881b137c1d5803d23b6035a200c40100660f5c51a8d43034a324c3d58d4f1a9a164c076440180423b646a48363047636fc2008cf51c691006010840121023522200c47116d2161475343ff8662172c2c9903a86cf08cc34742b9886a072c8a3425d84ba0084764425d80423ae476d81091db20d8487f8ee30cb2460463984711c6a303c12e81ff0d6e1af43b482211dc1067615c819c803f0d9c00f834a87d7196433943bd84ba2da21d2c5cb07d60ef41d243f380423a9a031c06300750fbe09c917b177d0f9e0d183268787090c1e143dd85322c221eac0b100aa3b9a1e9c51f20390f1e85985131c8d0f167718edb1d7246fc6a443c3a33e05f440143c18ce63a9a1d8c0b91a910e8e6e980551b7d0e7671a80551c890e461d58af8870b078466f43738016372a1b7c0091aa10d5e00580091a890d4e00585e28683002c6dc433b8012002c68d42e3848a467a08ec24502390b7e098923102650b2e111909c84d304349b28a39055e0a1c134419d8cbe44040ce83ad16250b069ac813284e7055466f4253882a25b211cc7472449004632a801084130c54277410b8002042a103c5cb0b61080e26884c683af172437741cf885614520cec1d719a905960ea8630828f10bc16541178cb20d0202ac11700a90516004801a824b159465e40e380de451a00cc14b06de477400c85d281bf09140f781f31602176c09d820704060b8c29b81470a6102c601f80b081331d1c04c40b180aa3b2c1b080b100aa3b2c06f935b1b81037e02a91a10dbe3b2c03780df1dde46043d58489079a451c71b40dfa3421b7c03780050002167c80e803707564cd42f891d7072d02c69918eea815f06e40d7863b2629026615a865d04e501560058054811b03140134055811a026402a802123420cea046c109004202648d080af1ce6051404680b11b0203bc76093688163008404c91a1007e3e340a28055001a0d9c10440afa2e204240588099015e01547b380211eb2051406f80e11ed629c40e68f6e81632b7c0058055013202c401091a11f6d037e08480df01320e2a06fc35700aa0b7c56f809900aa0492057c1090132015404680af1ece39640a280de815f02bc04c8055004205947398e81028a30c4617836123020d2c6108b0307aa0f3c1d883b3096a2f2c7418cb701c63a1a0b2c16506ae023404c80550066073c6468d8c82cb026402a802106ae3eda057c109033a02bc04c8055011a05947b38f4b1cb23dac0a28e8d04723dbc1ad8cb71eda149c56a8f6882cb02bc8c180991cce026402a8f99028a023400281cf02ca0e1498f88fc839f197405c806f223200941298b7b03b60f345759140833b042404c8055034a0674092c03f1f3102be0848099004200fc7c640998016468404c9171015e000c085c145024502be04c8055004239d40e783531b05026600591a1013202bc02a808d00423d6c00582c1144a1a246b383ab20390266057835718ce0234005810b01321a140ff812505bb04fc89f917e8217015401082dc815f319c08580af068a015404680211cae3d6c0a2836106e608260b2820886e701bc68991468217319c0854357828a3b0486340b181621a12085c0af06ae0d1402a8373070a01540b2814506c2042a1b9cc2107564074046435780aa008473a835719863f021abc09900aa0084046835706ea3efa1abcc7b06da43fa04cc055004202646c1423d98ca4072057cc67015d08261c2810b91fa0012057c08d00420b0415a803f01a203bc732409b815e026a06ec15f19010156084800b011a008402a80dd0216073e1ab80028217319c0854171817a13b2085c6751a6e03bc0b881ff041203446c480d305321bfc8088b8b1b15037e11e81990271037602a808d0042073c08580dd01323d6406f83731ed1037e04c814318f63dac06f8f6f14e2462472c8199047903763738d8117de2fb46b4865d0d0a0aac10a82211b260374188835d1b1d042e0858099071700fc7a541cf98ce073a11ec06901de0164069807309e608f418c41cf839e00841c5836301320e447ae839d158a3d821cec10308aa))))) (q (q (q (ReplayFast.packedGroup 6 0xaec8c286a51c4d0aee71280a91c51068601985c9036e165c0a081a106aa000c15d835f001208cc694819301d50cde7008e0b1c120cdc33743958b2e084c70382ef8f4a31ea082c597020a09ce13982ef006647943528e251c4e46147094273842611f470541058b2e1b9c139810505dd0cb626f800901ae35ec1598b5317a904162cb832d23ca0414712432d8d2e165c82591e5020a384c710811188ba17840888c4e84e7165c19d832d04e50cee1098e08865b165c1968213066f1174700432d8b2e0cb45ea815b238607fc33886bd0b7e47342e1432d842638046048c0d1c0a348c5278445088e0edc1dc847b08e6217a193c213060f11f46ff42ef806647943528dfa8597069487d42bba09647946d940998b9a02620e4ce1b0392387215cc18916a60dac07880d081bf383c70a8c1101bd0a8e09d813904660664182429fa00e0f12140c4590a9e2f7213fc2131bc909ce1098df284d7084c6fa424b833206c40d781b9049629ba0d5cf491ebe06ac7ad42699e92359c00f8f5a8427068c1f741ed84e604ba0e3c31b087505fe32784388147028c134417b83d20f1a0b0c57305710566858812582b20b2a091c51f00c70084282404d8002048a009c013009a04246e0404d80260134031803f1b7a00841d180330136000c19d8d0f22d2369c238847f017229946e580850d061cea031c013009a00fc6de809b1b92461422e90211b96137c07390f31b750136009804d0026067c6e6404d804236fa011c5610249004e0848013093a008c009803f1d49008e01f804d0026008c0318ed100423b2413f845280c7004c01f804d00462f1c75b81610026008476481a30062193c3a38063177e05ec0be829905de00f415d80d680c71b340bf4023978e008c75b404d802600fc0108ec90346013476881bb036e0f7c196404d802600fc031804d02123b4c75b919b1daa19543a3902109be123c18f8477060e05fe56c83ae82c3466c76a4063842601360268013007e3b4c76b8eb7005e068c22e867302f6196414c8ed5075e08cc0fb81ff0ed2308c34e86ed08850136009803f0047246476b40138212004c0118ea9009a008476c83d9006205fa026cea900c62f1c75d4023809a0f64011816108223aca0b0c02300260584026809b0e8e00c41ec8c931d5a040c89891d482c3008c026920d1d6901361f980238046071c0098023009a0f6404d8161177a1d1c26f91d5201a0ad46278ebe82c3004c011804d01362ef426f900d0532457c63781f2809b01349068bc71d8d01361c6804c8047004c010802303d9052e32787470501008e010802323363b8a011c0230042004c0d1864f01361d1c0a582811db5052e01181a30042026c3d58c73079a0e7411c814a8047004c1a28161064e09740118eb90ca60f02011c09b0662008a0b0c01301360d14135825d0b2a05840f6426b809a1db404d81610c9a0a7c8b4847104d61ada14fc67f0d02022a075ccbf198203aa0a5d181027211c40a583b1015507b65e38eb88047173c226821b1d89004e04d81090046004c75480211db20f6401883d5192607b4774417fa45e026c0108ed903da0f52009c02302fe0fcc14f80131d4623146618e2e802705fc01183f307b21eac755809b053e1d1c1c68345021207a481283530546164c31b8bdd2596004c99c847708de15842b6840885471a54756429f86123aca127c45d01cd071e1f6809b03da0fe20bfc17f00620f640018397066e13920bfc023004205fc1098eb882ff008c0108ee108ba05fc3378ee282ff0084770845d0136039e22287c708e2039a011c109004605fc0e38eb51d6211740108ad31d4d071e0118021009905fe754806392323bc2026c02f07ce3b940d18bbf07b20e54026817d0756018a011c3450212008c34b83eb07520e3412e817f1d4631246238ec31d8e068c017813902f62efc14f82a3038e31741d78271049d05fe1ff8659093619cc75a8ead18ba1c4c717817f1845126e3398eb087530ea47638eb909ce408476143eb9d520fac75d43a98cb20f041ec8031148219cc75a402380420424252849f004646141d440238046026c7548ed907b207b43d584a08047026c011849a894b3bbc771920d1e0d127e24f8ee089430c24773449f86123bb2193c02f0346466c1938f06893b00fc765449b861243fc1b08eda893301ec01b449789be43ca24ac547020112462a3850487f30f6418487ab1ded0fb618486951df90ea676c86951dd10e9e2e883ed074e0ea41fc8c68891f0ab4806448d98e631747bb402388fe104401190fe890f2e9463544858b9e041a23bc08709e2022a231c4a90d6d01d60cb8cd900e91186191878288bf07fc0a2440d88aa117420642f58042379213fc3df03520bd40be827e88a70f7c6278ece88a3148c1e5444f80f6112e0e98036887b140c0c080d30aa24ca2200c4011fc510ee27984168873089c406440d82063d4a15ec03307ae0af4206911e884f3e3433b8fa0884b3f4c8e88fd6884319bc7b1425b88aa117412d441786d6035a209c58b0009100651a8d9e811301bc06b808903710df6045851d26050de607b8504838333ec0e043738a3e00e21b7c2b7059e01d2106c51f007907462cd8b550bf507062a1850481633b6477380b11d5102d6060849309d9028e9b28715014628e204dc10901363bac0e08e3d016a) (q (ReplayFast.packedGroup 6 0x4443e7811882231a5c04bc16b012d041e6879170812f412c04b81071f723f446758ce91f9a00cc62783b3200646041e784c3242d041e15e8394812f412c020835f0466025c1ce8033000645a42388b691d2e04447494097a0960af48b182990bea0eda008c00f00220cc40838747058e025c1f48579040a4c540e4864a820f0504008c655001e00442e68747020e4ce413c829905e606cc1918c2914b10046008800f02b237dc6fc8df31bf609be1d981a520a505661d7903304660a640ac8f9d1f1a47a47cd41598caa05620e4d09b19c9025e99c827905e6025a083c7470caa0a9c311907b081215243a44011820e160400781c9039a09bc09e8233002233242bb80848393050400781070afa1954024812b23021eac1b08471023609d409e82330d761cd43068e070392384a13ac1a50596381c0e4d1531c4904ae0e48e02809300bc08783af03461db48198bbf027e08cc1218009053205f4095903d0e6a48a4024918126b611c473c87911b0d01260248fbf19263f62137c13f033204d498a82a703de40048b341078caa003c08387470473059414c818783e207cc0ff823302620d4452c414b839a04fc5cd8130820f19540078107027e04c409781ff04462d4c3a58a9f14b1041e0078655027608cc0c381070312054a083cab50caa041c09982290295041e32a810716a5061e09d823302720b2c0ac829903e207fc09882df0116021405d905882b3035c26f8447089211542389321010d052e0dc81078e962962076c23314b1003e007810701d9044e0d880fb00b1041e84a8155045e04941b585f502b6049482a40ed801e32d40c9800f012a03b41988113212a04fc65a817d177e478c63d8e2681db003c04a859701da0c9a04ad09502aa056c117864f024a165c13786cd012a11ac39d86af0e8e06e435a825f04ea2eec1cf40ed801e42540ad813f196a05f4076810723c62efc6968e0b0fb6388a083c5cd0c9e1d1c366814b05861ad40cc80b304720a9c20440ed801e42540ad8155027e32d40be822f024a165c04a8bbf23c6389c15e8e0a812b193c13786cd08d61abc0dc874b05861ad4211841c801f04942cb80ed0b9a0254007833107fa0ac40838701030e188c31f81b10659003e0768095020a003c140842701da003c04a81050502165c23e8105024a3e5c7d98fad1466137c62783cd0342056406b41a18b9a187c31f84168223117411b904b0576324a04ac095001e165c08c8326812b003c07681111bea3e340d1919b1f421d1c14092cb17ba0564806909b012a200a088c0ed024a04440d08159058213fc17c907b05d6403461f84df1539044600780ed0b2e0a04193400f81da04440078021020a04942cb904b0496074413d91e3027e04bc18283cd06960d6c2e192df08f21b82182c5cd0c461d3c5a9427b9fa63eec744913b189d07462cb81d102c9003e0888597001e04642cb827b048a165c1af427b8426385a007c11101da180c092859704f6003c0d082c109fe41ec175c6e1185a463c0ad842b0705003e1098e111c02003c70b427b8b9a165c32a82c70e8e0a049658bdd03320564387854316ca0baa088c0ed0222165c13d847d024a165c825835f0466092c19b83cd19fe0d2c1a7835b08e20da431f861307520dac07a8304875304942cb832c86d3165c2e085bd02b64b7c2768d3e866f173409285970c3e188c31f874f065b06e41148b530265044601080ed024a165c08886370342066416084ff079a0da2160c59716aa4d440d9411181da180c2cb828108fa412c1098e23066e044471442bb80ee1782082c1250b2e04143a78b55025e04cc0aa935884f704942cb8747020a09ea140c1250b2e09ee0b2815903a34c5431f836a834318dc2e68bdd050211643a7840908520742082c10517b905963a386550b9a40f413d813282b304942cb82f302b2059442c812e820b04942cb81b1035e2d5416040ed8b2e041407681a11f3a00840d38f8c834300840d08faf1f2600cc19682bb1f550cb622e812514660cb48e54307a042071626f90ba8343071401081a0838b00cc2cb86a482ef40841c381768343165c7ca90212096137c85d8e6481db04142cb80ed038a0684177847d1fad06860d0916305320af401083b8838b165c0e283071fae3f44010809d1f710c1e13b8021072909de01980a9084907162cb81c50343412c1af847d1d3208cc0d08fe8838b07140108276838b06942cb81c5078644ac2008e9502b61dba076c1050b2e0464076830705de3ee4019904b1d0a03bc8258e8506be000c119800926d23642183c59702320c1c1d443b98bea412c1dbce7b0763454481040ed8b2e0464076904b07523f447dc8e85076600cc077857107310ea62cb904b02321954092835f04660e740198003001245a423886bb0e962da469e83a396a647021cecfc5034239e2076c597034a0c1c0768395a09639cc8b1835581de464a183c1a50b2e03b413bc59722c60a640d2904b234e1a9400085f51cf609dc11b41a18d1e08da082c105028317442818181175a0fdc2074105836e165c0dd8105072a06840a091e5060d05062e485970d2e05041aa8df51bf630146fe8c03034a117411b83c32042250c270838f0f760cf21aac0330346250c1ef82bb800600248908d7a834304141ca81bb0b2e06848f282bb1c2e02a470942bb8066) (ReplayFast.packedGroup 6 0x25412581d11efa46147bf40959ef63e0c627845d01ca31748c285e100ee45a200fc09501be3d3c6f18033003d037e019809d07b237ac0008de8813b1eac6498f72812b04942cb803323ca1a946f58ded2006324c6b684df079a06640d040498042003c04a80ed02323d24088809d01be012204ecf5b06c20d3467a847108fe395c7b18c3f04ae027208cc105004204461778f5e81db04dc0764107827e0442076c00f012a166c13f409582d603b4007809500423d247ad918118e61eac2388e57079a00142c38107156a02e43c88fff1a2e092c51541079eb6359c13485a31ebd02560768021001e3d240839095012a056c7b180931acd041e0928f6108ba317472b81071ebe092c0e88420820f04940d28c7b234e04fc1e6909d01de297c2fa40ed801e03b42be859d0b2e00847a48f5d1bca3d6c8c0848d03560ebc2388e5721d609a2076c00f04260bd206fc7470caa172465a822f0e42062c5ec87070da20daa054c2131c01007e0d18d6c801f0484007401196a604ba000c361264a46040008106801f003c008859b003e037c02480a91f423e647cf82450af643c46bb8e67017209ac11f8b008153003c00880df0092007c2cd80ed0232412c73880a91cdd04668258e6881db003c00880df0092007c2cd80ed0042046401991e522ee04ac0a28c4b03fe0d540f841459afe02a46be412b9bfe37f4054c24520220a64054411983d23e547cb857b1aea08dc55a80b908e24802076c59b1f4e3ea409b8f8f23ca404481083871bed037e00f801101da43c4733801f01da00442cd80211f1a00cc13580ef22ee037c6bb40ed8caa00442e480ed196a42541178721031606445ec86d108d21d2c53140ed803e00442cd80ed023200cc8258e6f049e1a94736411b9702064c5fd80370446468c03781688233166c82580211cc903b600f80110b36003c08c811b006647940768145156a312c06f822901f604aa0a2d1771afa11741278c3d02ee35ea076cdfd08ba08dc61e847101da3482095cb5502a606e208dc137001e004400f81190b36084c6f9825b01de30f406f8d7482333e9c2cd80211f1e00cc12782131f4a05dc6fb40df9896037c9b440ed98961e4406fc1ff153d02762cd8111013a04fc12f8b55025d027632a862c803f0044007801f013a166c109904b03fe175423e81f103de0a6414d82a1046608d406f87ab06c21e9409c8c7b0b5e16b40cc819b0eca10643fc88071df2307c9a98c3881bf3a442fa8e1e813b166c2ea8131026604fc0be8bbf209604ec09c8c7b046608d4122819901be1eac1b091810a6a16bc2d684b908321fe43fd87ff0fa61f8440583e30916046436340498b36193c84a822f0e42040c5ec846b02ae10fa00fc0110b36003c32a8b8103fe08bc111904b0426007c34b859b0b92175409d813918f607341198235033201243d58361230214d42d785ad08e21af425c862508321fe435c87fb0ffe1d2c3f0880b16aa122c10886c6803f04fc0978b550e9603b41af4011813a004465a9095027e05f4117859d0c9e2efc63d904b023612bc1d380110b3a32d40be809d001e007c84a813f177e412c63d811b0b9a193c193812b006605040bc83551cd5050601987bd20060d940bc412b9f2e39941aa9010803f425409f8cb502fa16745df904b18f6046c00f8138823737ec73680210bea17f47c9409d8022003c04e4111827608cc61f84712301027684a813f196a05f4117859d0c9e198c5df809d0276412c09c8c7b046608d4122819901be1eac1b091810b5e051423886bd0d22115490b81111b2a1e44744411188e61b1c40487d3199a111a06fce1f26a63a4204eccb502fa425409f8bbf0b3a027409d904b027231ec11981cd03323a149a98e12813b1a5c65a817d212a04fc5df822f0b3a193c331813b209604e463d8233046a07340cc80490f560d848c085af08e61af43638691101211543e98447199a485a024ce1d26a63a3a00fc199262a0a9c8004011803e00440248fa11f36008404e8f8c809344d402440a988ba1afc81085db0cda137c38540499f663eb422e9021046e01240108f968093137c6638cc500660ecc2f0839709c21eec1ee80d6803f008400f8041001e004402486030152037c122816b06bd037e7dd8fcf19e23f4c679803307661eac8c09003242e0f3c261816b209502a608880a90f560d848c0847301be00cc0838fe50233408422e838f242d041e2f084412005037e66d8cdd1f9211748108253242d02a67ed8fe11f82313c22e8237068e178200fc021001e004402485cd0c061b9c00f80a92336037a054ce171f761a547e9401f820e044405487ab06c2460400f8a4908e204642728e2322a638a208cce0b1b1643ac1d740a99c3e3f6c34a8fc0812f088c05d80848093003c00880490042025c05487ab06c20f3408c8fbb04ee3f5a08cc245182a04f48f091c51d0902a67e780a91f99025e04b8111848a404487f866f027a05cc19c800280930504007801104e615f42bf804902561eac1b09181023609d4238813d0ba608cc12182451a5a1e4452440118022003c0b58118802300840078111002219540a58f9d1f1a3e6c1378f98829705ac825814b006605647358e6d034a35b20acc0ef0bea034c14c8bf1030d052e7ca83071cc904663a3865504710446008800f022205ac0a581648223))) (q (ReplayFast.packedGroup 6 0x33b2049c77300d7162c18a82f905fe0c04088805b14b21aec367829c809b00fc010804d0032024c7a4404d8042026400c8093009a194c03586731aea37cc11e80a388aa0fd2049cc6701310136084800b1de6319c02680931f2a3e3409f8143158a02946ba4099801e006475b81091d9605d40078ec901463b4c79e80988147026424b90208133003c76b90cb1da600cc76b84e720063b3c0018653001202646a34093806600bc6f940198032024c08480210146319c0038ef31eb2359c026812f00de04a472b8135228e0f3407640a38ab23bca049c019001e026c04980a31d72097419885cf0242165409686511d8a086c75d40a3801e006404980330006004c0848ebb01360d5c687901d00de38c491a830e8127003c00c80131d86042475d902118ba137c85d8e308033008400780190126028c0578ef3005e042c026813f06ee002c08680c307562c4419f845508ba0d6c045917f04423822086cd231b0604346c482210b2a12bc045850908aa19bc6c5410d88ba08dc62e866f08e234dc1de8d8a815f028c0078ef3005e013409f8377001602bc04c80c307562c4419f845506b6022c8bf81ff1c0a061481140c3813200f401c807b028102be54d8d808147050c1b1845f1ab502660a28215018a0212049cc670033003c009809b0126006432985990132097431b93650442043425782f1014602bc39081d723fa327a057c00f013608cc06181990279028e0868221022e2e2c05181af0cd502669b2800f0466026c04c811b00660494001800f002604a409540a38c6e11645ee829707f62f4a04cc59902de028a00cc093001e0424057825d001e3b64770845d168638d404d8013013203bc00c813924263522057c0930276003c009809b015e197434290c706ea085418540af8556045c10080ae82770424007811b024a04ec78190cb1e0d04ee8c280b71e0904ae8b4847f21bd04960078eef025600142c581248257003c04d8d4b0dbe0d8c67f8525067e0f340f38ee6824b003c009809b025201bc119824d024a38da08dc01301331964188811a8127003c00980990ca606740958ed904ba16549b28221046604ec09f8129095e352428480931dc504ae007812b1dd2043479e82991dfe00cc0bc82ed259904ae00780130f5a1f6c6a5812b26c90266007809b0026042404c8ed91dba3b8462e8e3506ea003c0098ee118ba38d47728d0d03fe053e00280ef06fa034a04cc00f0136053c7748efb230a432c77e80991dfd053e00787ad0fb6352c62783cd0066004c67b8d6c82973ffc80e808b07e211420a2c3ad062206e464f8498827318dc2e381388283065c66c82d103f504e69bb814f094d049609281fc826f0f4c0828504825f0b74026412b846604a2092c6eb024904a609d813f027a45fc0cc835b07110496094914b017e0492094c1b10a7d04960dc81af22e904862ca84848237045c1d6835c8233475417b8baa82230be465d410f844a16745a9801102660554115410796a6054c0da401980320d9c840410580de101496040ed86960db409c40e381ea0162054c2f3009306e45a98152803f0abc0fe4019851233fa007c1090042006406a800f003232d42ce809502fa08bc00f80330091007e00f80190b3a02a200fc01f003101260bc829901160394068846d0921007e117859d001e0254045913101c900660b58019043a04c40248132803300640718033003e025400781051ed2064c0764105820a400a00cc0e3003200cc1528c2481db03941c8803c81c7007c054cf59012a003c054904b1ce600fc2fa80ed1f19007e00c819f00320254007801f06763d8401f91f120963e541198e7b0bea1c249a9401f88ba025400781068033003c00f8fbd1ee2038c7ea800f1ee2025487891e51d16386400c85f501db0adc17882f326a5038e019800f209647948018e8b038a386200fc11101c62fec09f8b8103fe064c5688095001e03b47c490f11d3e00dc0f081ef021e06e417182331c56007c7f540ed8326003c22e91e5023237c401f80ed007a3d5c6b983ab06c60cf208ccb8103fe111c39181f081c70444019800f02323e247f38c9322ee479482583cd1b4a38ac0718e9e823300cc007811902f205f409981ff03e23e0401f87ad1ead046614c83b08223003c7e5800f1eca003c109904b204238340e28e7e820f111c082c4df01cb47ec06b40958452063c099404986ee04a200fc00501f632fc2c380a7015a1cbc05e84a3079217fa00cc03f1f45003e0848c87004205ac00f800f1eb20e2c00f800f034e3dac0248f670f5647941e68de7012a35a40048018812b2ad41258ffe8093007c00781a71ed600cc0928049020a3da43ed8c930496304c6b44049a3ca379a00fc03f190e003c024801f0b360254206803323ca378c0728f4d187a3594076c193238103962cd81050d4a3d4204ac01f0b360124007803323ca1a9404a811b1bd237b468a8bfb020e37ba04ac125012a2e040c991a30452037e0dc836b013b03d406840958b36064c5ea81ec803f0124007801f012a3d3c01991771aca00142c3858b028205f48e04095801e025401987ad013a3dcc1e683d7230231cc68a8f7b08e239740028f7f16d232242c08257049502560078597024a00cc35287ad012a3dec65a909503122d4c09f836b01ea1d3c15140958f5a165c01986a50082) (q (ReplayFast.packedGroup 6 0xcbc2568033226a3952019c47f01ce25ec02a92b8806303b4199801904ce0cbc2568003006200cc7aa8ed50486406402a897b1f5203340af80c51a2d00ce198848112f6090c76283931ec500c600c8333065e0cc47d08fbb1ede3bbc1218ef3025200c470b400380320ccc1978093095a099c0198003014a03b40888fa11ede090c094411180320cbc0888f551f6a090c8f84111890225ec121804c81db0cc43f140a58006006419980930066099c19784ad013602940738e551c66091411e8ba703dd039e198847f12f6091472b80b71cc5029600180190666024c1978e670a2604a204dc333065e09344bd848909063b2c33a8f4a8007006419980930066099c19784ad002602944bd80030136039c24484831e95039e199832f066236ac72b80e71cb1000e1978331019a047408880ed08fe000c73280311b5903b61998db101da3a2a088c11d06660cbc198848909063e348128df4819b0ccc19880cd0222385c0f28fba82230cbc19884811bfe07947cb40cd86660cbc1988e711b6e3a84744920d1cf90296199832f0662033412280a4819b0ccc1978331019a09348db85131cae039e1848e54819b0ccc19783311ede3d547c58def241a3d8a052c0cd048605ec7388db7241a3a8204dc333065e27947304033825a00cc159809c806704b402a91c1066601bc02086e7065e024c2568331001a327c019805d01ce074c08f80a5032e180c80e81c705b2026c218843322fe058c981859f0cc609945f188b7115e0d1c4544033825a00cc081c429203900ce09691c1193e0cbc198809b006633ec1e5901c81370cc418e901d038e0f2a019c603025a470464f806f00821b9c00c809304ce0cbc2c38331001a06e40d781db03be345c8bf861d203a052c063803304621c3437c86630b3e09945f1889d112a04d4451409380320ccc2c5832f0662026c088801300de3ffc02c80f504c203a40818747012647ac64f8cc082070064130806f0205044604d801900aa0444037805901ea0984081c115020601bc00c8261022a0392088c01902224d8c130411180aa0ccc2c5832f0dee044408c81b900f6034c08ac3730666162c198811482330ccc2c5833101a2034c168803d0a3e045628290f70a821aea088c3330b160cbc37b805500320c4c06882f70d6a1aec2668bbb01c9022600c8333065e0cc4088806f0111026e00c809b025a044699c8709020b06dc082810f8366300424c41058666162c19782f90eaa0bfc08886bb01b213345dd409b80320ccc197833100de026c044c0890126041411d80f500b6070406c410585e6214415b408986660cc40d781b1026e0222081c5292381026e00c83330b160cbc02a80e701361d1c0d781b106d6098407480d081cf01bc00c832f1d6e38cc12181f305320cbc1998ecb065200da070c287050a345a06dc06f059e0354968853f03710356146828b1a2d030e17c82fb00b102be199832f066206ec96989428033006400580a38002007e69c8012803300640f4833100de3ffc1e6801f203a468c1d581db00520d6c0268051a23e4324753403386460cc406b901d2346147c2148c9f0795007e00c806f00b203d42c5801f03f62e840dc82d52381007e00c806f00b203d47ff855122ea162c2c38333065e0cc415a82a9037240748e08429032e101c1e485f10c3a032c5d18a8904aa1b5c2f786b68033162c2c383330662006400f832306362e840d981b5056a041409b8033032e407406983c90be203bc9b580cb0c36345c9848217050a48ca019c58b00320c8c8e081b2803f162c00c844f036606e415493192381006617c801e800f01446524001821237545fe80211ba600042ea80191b9e00cc6f080a3000e00fc22e8dd10cde377c11b80e708f611cc6ed8c770816038408a40a380663784000810308aa04246ea80a3225e0462051c0af021e028a057c0331bc200040818455021237540108dd3068240a2051c03f1ba200cc6f08001020611546eb80af141a004a019c1091baa00840cf8dd2803300846e981091baa0064003803321963782019c001024204ea00cc02101aa374a000c0011b9e04246ea80211ba6376400c80071466139c24b8de0803300046e780191bb200846e980a3239500066ec80211ba604246ea80330186375c0008138818704f400980211ba6030c06d8de10292377a09ec1390042374c1d98a4f238e3472019cdd902d604246ea80211ba60ecc003803f08ba28cc6e8866f09be139c6ef8de1027600cc8e88a4f1bb63474247900d156a0acc024413b8042374c1a091a0827300fc6e840af9bae04246ea8139000e117490b87ab20420e3c0574139821237540108dd30002445c6ec40d5a342006606a8340801707a40264007800e00fc6fe40079bba003c009800b025a38ac1a2801922e2159c0038db503fe312c695412f885e0d62096c00f00aa004a095c1dd22e9049e146829102610496141921e8243166c271411b80de03bc20f811787a6034a086c3a10099042e8b7800281fb345478b40ed92320132061c2a522ad02be0108dd28133061409381ff090d024e010806f012602e468b8a89013201647ff842b01fa101a04cc1d50131024e0378093041e407401b80a51ffe016467d8551268102960e9809980de06d418982ff032e016c04c9140812701bc80e8005006e024c7ff809999f6) (ReplayFast.packedGroup 6 0x342014c019008a00543a3875500ce0c6c15b809b005200ac012807b0b0e0144019861f0ea6162c35b85d701ce18dc0cb820d01ad019e014802b004a01ec00a80450ea61d5400c81b9045a02140439067019900a6012807d002a161c02880330c3e01143aa8331005218dc033856b07960214190803c80cf011400a8755004a01ec014815f0e8e0064036806704c101b602280150eaa009403d80290ea6161c02880330c3e16dc3a3858b0d6e18cc033c0ff01b900a600a858700a200cc30f90650bcd009600a858700a200cc30f80450b160cbc014843700ce0354012838114c2179c26582850d6d00a600a858700a200cc30f80450eaa0cc4636808d0052058c01c863d0c6e0f2c29180370642022a033c0150b0e0144019861f008a1d4c197843709b20e0431b863f007206fc01b86c9032d00ce00a80450eaa000c020810e80070144001800100de451c00a80511ffe06c4037805b008a0064199858b065e00cc13080e90e8e0222022c051002a180c001801906660cbc0068045008201bc7ff806d041612b41338627139225ec427841b00ce1dec83987d3015627dc30a89ed192e02dc78482471e4902de05b8c73216502de07e8f0c815714ec17487450e860f8c1f28247016e3c32036c06d0089029617e80a5015a030458340a586060bf40534045808a031400c80a501560c0c17e9368815702e4199832f01b600ac1bf8b07015622cc13140db86660cbc0708741160d035601385b900490116062800306660004028832f095a189c5ae89c911c6012c0228949109e0c0403d81b2818b014400a85870c46186c0ec81b305e64d7202bc32f0662128c0e7812f0811014602b8051028e031a032c333065e12b4313884f12f6070c03282e5035a1dea028c05701b6016407a803700a2327c06280d480a3036c80e83ab006e015c02c80f5079a0054001833102960c848bf835b00a1036e02b8015065e161c19880c700721ec417340c7865e0cc40698543018e01f456b40c7865e00e402c909a80af005419983310062015c20283f1035e407406880d3022e0f2c09180db03961cf498140578062424c0874031865e0cc417f814700ae154460089e10811005600180150172082c076806f022200c41e6805b05fe112c0da4031822a000c00a80b9018e082c076811100de01040628019001a016c42482ff036a09840de81d5006225d403289030b3e09c40a8877c822b000c00a80b9041603b406381150396407208ac0150172000c10580ed02224dac069411180de0cbc1988fff00b21544081c103080d03b61978331000206ec0db810d015e250c04988c5016b06a479040938e4a3ca200ac00300320cbc1988093002a01ec0378001016a03b4086c10d1e320f7c790410d87c20f6479440ed80260cbc19881bb134a0c941d58335138a021401e906719b2198c34385d501f102d600a806f00260d6c05a803d075603b207cc8af18822752076d0c9002502d60be88230109005600a8093065e009c01280b502c61c3462140b580720094013815d01260054043845506b60ccc0df852308de08b40dc808501f2082402c8b030025005605a8015010d02d6037801301260064043845508d602148338c650079024e05a80850516024a05ac0d5252602d206ac0d5010902d6832833300260c8c1978581004a4cac03e85bf0c8e021404381ff044e11bc65f801f82fa408a001c0ed003e01bc001917501de02d408d80b926d228ac68b40ed803e000c036c01900d903ae199832f00b602b42a484a680db01bc199832f0172345c54480e1099649ec25391d900b5007e001801900da02e4199812d00260cbc198801f01d603b47aa8f6f1ec648347c540ed86660cbc19881e51e923d643bf866e81d70ccc19783311bca378c6f38df1016e37ba00fc06d066203b400f80eb1c1503b6633801281d7000c05c824508ea07ba073c32f200a4caa052c01906660cbc05c80a501c2039c9358b63050a436a073c333065e2dc491b911a81c31e449139212814b02e4197932f0127422c015406d800600642c5832f00da0c4c18a831704be024c118879126d2124c18186b50d9a058c99740939896000a036c003189601b4049812d000603840dc82d5014903860368093025a000c00c858b04ae02fc04d828b0156060c35a857516fa42e431b8cd9007a053439440dd8032162c62580a50372095c04d822701ba060c23b80cd837e00f2052c0b90666162c2c08587066208b416b8087006e00f403e852308de0f2c2b186d3092607ac65c406d825a000c036832f0b02161c19880b9010a021c01b803d169601f429183cb01d617e412b85e7235600aa036c06d012604b400183330b160cbc19880a50372058c16880d118c6035c282856b0dca4cac04f91150d6d0296001858b065e0292036c0930006162c197806d0372029612b80bf01361adc2499065265501b60018093025a00642c5832f0b020c6c16a819502c630dc036932e8127000c03d849903b645e201dc50501c900c6197807b03a600a4386803a8007000c01881e30126026e1978293052a1b5c36a932a81270ccc2c5832f0d6e060c67784a9099e132442e40338666162c197803301c21adc0c184a90bde152a019c293052a345a018c01906660cbc25682670062026c01883330032099c0198e3700aa043474540338666)))) (q (q (ReplayFast.packedGroup 6 0x4ca428183cb03262fec1c28036805f008c0178033812e0ae401b8cb122223182017c10907a24ca428e846f045e4254042829120a9008e08485610ac613ec06980f30aa20f440c0846f222e008a016c10901ae034428e8378805715ac29183d080530094001810901a217d407883db037215b42b980bb044e0d2200fc46100e9004644180d680170084008800b001100462098011003e02141d6831103f20a1c0dc4011803e022c01283ab08aa002c008800306a60d0a00fc2150432104c18881b9004a0c5c084802b071a007c2b585730ac602f40148101234606341e540298ac615ac85e85f2803f00ac041802901a6007c00180ef07a1007e0058215044200ac041838d005243cc06980d703ea086414c83170022004c88a8027000600fc079904d0792161c2c0830d003e15b4204802d005e18fc980861e805f1cfc29e84030dc100b61c68409000200bc2bb86b7076a09048178f3a803f0f2400981ff00f2007c01b4029871a00ac08480290aca147c26f83170756002c10a83cb193e468c000802f073100a628f8505079200a4863402b84320854043802b0cbe119418881b9004a00b41e4816709ea034a016c219042a00ac32f8311037200941d5808708ce1154005838d00220f2c03f8431006e076c01683531622472c756402b810e00cc001802a8067086410a80110a46104c01e80250622327c0cb402b810e086410a838d0056104c1b8822104320854209846f062215cc0dc803187960092015c087044211bc2b983db0756021c26984c9002209240094029810607d406b80d10a3e027c1e58573004f000c1e840258072077401e401b8036039200ec1951e3e022c22a8021248e002200dc31b06262d4c114906c80332994669808a802b4d8c1bd4009807e3c640018d5906c6002463f8c7d02123c9c00a8b0319fe0cfc22d8457082a0d3423d87f10fa202641dd40159d4e04247938d5906c600547958009158900566ac836300124254117813f0035004610e816b02620214099829116a60abc9b181f68007000c002400d81ae125406840038b02000c55a8003001e0ccc19785870662004400c8025095a189c0068001002a2d7417f801d03761544014401d865e161c19889c90c46043200ac003001e0ccc0068001065e00440128627095a238c00a89c90096252401980d0802b00341978331002a102403e88c0802b0cbc198800d03760ccc0088025095a000c007862711c6000400c8317145e16042c385650a86153c06c803305e2252430e897b008602444278881262600745fd9095008e192a006c019001a0bfc17980150e9a0cbc00c800d036200541988102801b01bc00c80c300820cbc00883330006003c0128627095a00344a480650c060442012c019004a01bc071802500de006406180110006162c197833103620c0403580150d76056c67d832b22fd0096008802500660412012c019043e000c0078019004a0cc40008011145e0cbc013810d015e2f2405a40278b0e0cbc19886230c3a10b420487b1018d00962c58587004a1d5431180270aa215242a190c30d750096000832f066206ec012402780020cbc2c38331004e06ec014c7cb0811009e19785870662188c012c10d128500662c08025000500462c08003004a0044001800f001a0b6c00c802705fe0bec18187910002023c199832f0b0e0cc45b980a124f6188c25984cd021a27444ec897510f61a6c128402780220ccc19780a50056009c001800f002200649b48331000200bc189808f065e161c12c8ce305e2188c08680af0052250c46e89d9131e02d408592668057004400c8b732425009e001800f00220064000832f0b0e0cc401380ad05f20bf4178802b03761874216874d081100ae19785870662188c0154027802200c406084cb004d00c65b98003001e0ccc000832f0b0e0cc4253854101b200cc059802b821a250c424804311b9006603780fb018602b407584cf014d0046008806f0032044c1d180028033004403780030b02006402c80fb00490066008801500de00c400c80c326d100662c0810700050056037858100063ffc02d82ff00490046001800f065e0cc40008011002a06ec0db810d015e250c04980b5241a06a47a14015802a000c2c08019004b2d4c8b580488033162c2c3825f0eaa1aec02b8622802b000c2c0933900920bfc00a40118b16161c0088747004a00cc00c870e804b00443a38003065e16042c38331004a0a9c311900d063e102416980b304fa0122008c003001e00042c085870b160cbc19881bb036e0434015894309be02d43d582c502b6004412f874b126a4da2019c58100064ce4054401989be160400180190056009499c82ff009100ae198800f000200bc19781bb036e00aa00cc4df0662000c0078001005e0cbc00c8025037600ae08689430736024a014c32f06623c2c78483d91e2606a44a14025865e161c1988747054e188c2a184088033160400193390092005612f93688007161c00a80510006010400c86230c3607640d9901505fe4da40288019008a000c0208587002a188c30d81d903660bcc082401980060104022801500321d543a38753004a01ec014802b0372019c130803280cf02e4014403396ba0462015c3330b160cbc05f80cb01360a1c2314029802a01143a387550006010400c806706360adc014825716ba) (q (ReplayFast.packedGroup 5 0x6c0be800b01a2034c14c82d1056e140c00fc12d005d006e00f82d5003603bc09281b9023e04aa00dc01b01a6000c00580d106de13cc084801f03fe05f4012902300450096001857300e60f4401c846f0852089c08f805e8047006c0698003001603441b784f300d2140c26f8109001e007c85782d5063200b464f873d051e11dc22a84d1195200c200dc109001e002c00a8003003e42bc16a803f02fa03dc014856b0ada00ac67780270072009422a851d00a6065c0dc8383040e0394002828f0b02314c2e1801b00aa008a014c0f70212007c0148027063201cc2378039044e10a408f805c805300a40108109001e002c00a8003003e42bc16a81ff007e05f42b984b30e8200b464f873d04da0a3c146847708aa1344019803900a600142c08c530b86008c02a8b110036189c0678993116e242444089a90a320afc00bc0170ee1008e084800f001600c426f80d700360a640114033804200fc0be8109001e002c1d585f10b8a00cc26f80d705322c440f88ebb1d6e12347184033a04600c622380b0805b003c0188cd8805303dc084800b003e0b5403180e4803f000c007800b01160214322801f08da00a482a92e706460c6c0cb859902fe0adc068802d01ee0e92014c08b003e11b43228085001617d407780bb05a20adc069836b00d200940b08318803f053c001817d001e0424005801f032a00a40158c94805300e4039808500064b9c04590590212003c00580150c8a00fc1c1846f0ac2147467780d701a6081c072829900a600142c08c530b86006c02a8023a28a0f1200dc0090c4e27a44dc838f1391003e00d800f01a603d40118b53044602140b581268047003c06b801b01a603d4001800b01de0dbc1568109007a468c65a802b0372088c64a400f8042006c01180290ac2151c2a180d1001e00f482e813315a2297a007c0290a8e034414c8021001e05f4017d145001100a626f80210036000c0078033007a063c017856b0a3a021c04583d1051a00a40778a5f079a010e5b38008805f00cc01e801b005e01c401180210212141418c864504460dac04e8b528067006c017807100460084084851f20ba00d4282809515a2037a017c023004200dc01c81930a3e0f2a011c01b000604242b6857300e600e40b0842907a2008c237808520b24252011c0370036088c5a980f50412017a00dc1090016008c00d80370072063c072802f0a3e15941df8504805f006c01c800b004600dc0c780e50a3e064c01083ca8037008401780230016006c28f843507962fec0019110805f008c084800b007a00940c780e5000602042b6856500c5008e0018023005e15ac2b983db0066) (ReplayFast.packedGroup 4 0x3601f80d3001a004e0008cb1007a00dc04580850c8a148c001831901ee03cc0408323209d0036006800f0026028a00bc00319bd004e00680d705660ab40698001196200f4084800300d2468c077802b000a0c640dc804f1642162c259874109a209b4064828b22c2189c4f48929116e242444089a90a1e0b2400b400d81ae0a640698001196200f4096800300d203bc0158319003a1912000c00b00020c4c00680d705660392006c02102fa00342a380d1053200bc00e800f001a151c0688019075600041798543006a017c04584551622004a00cc001001a151c06882f30a8615940308018801b137c000800d0ad615b428e851f0116082400d800307a232241ed401da1f2013200dc08b03fe00040068021079a006c07a80d10532010c0f8804c803715b401f8408801b0084007800106260c5c0cb8027056617240688303001a193c5a4400d862a0c4c0078109001608c464a40018016006c000800d05a20adc21e80010036002c0be800d05320b4400f82b68033000c1ed4001801e006c0098109000600fc01180f3004a0b44669801901ae339c26f80210a0a04b40048001177a0072012c00f0036004c0be88230049009e084800b0075009601180f300060424007801b0026002c0458ce700420094096803a804b00240f280008047))) (q (ReplayFast.packedGroup 3 0x32c401e80370212002c004851f059a0c642a380d1029a0c5c104800300c20202006c109000e000401e85630c8a048c004c00700160042003c001196200f4006851f09f60c643a0801702e2003c0848001196200f4006851f09f60c6432280170006468c8f685030796137c1d5800708aa06fc2698ca9006201548038008800f0424007800b002a0004658803d001a147c27d83190a060f2c39e80172346000c01f86450e82137c1d58037010e11dc26c84db261a0b3c0688007000a16042e18c530032015414f40198c4e264c494816d1291005e000803d001e00342818cb10a3e13ec18c864500160f2c39e9327002d) (q (ReplayFast.packedGroup 2 0x1c00480130006034406982cd05c2020400282f300c10016004808b000200f40018037001a004c06986611962002c00380d105c2020410180410a460c6427c8109059a0adc1b7831b05a6023c5b4800519120f2c2378263036a175433186970c0603e400780770d41003e4548c411361002600680070002) (ReplayFast.packedGroup 0 0xb0212000401b803d1962)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39187 : (runProg 6 (evenMask 217) (s39187,get4 s39187 0) p39187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h83 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u78 := (R u77 (R u74 (R u70 Z702 70) 74) 77)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s39187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1309,Z4710,Z1309,Z1309⟩,⟨Z2021,(R Z6120 u83 83),Z2021,Z2021⟩,⟨Z2786,Z7145,Z2786,Z2786⟩⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5383,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R Z6420 u83 83),Z2204,Z2204⟩,⟨Z2987,Z7377,Z2987,Z2987⟩⟩,⟨⟨Z775,Z4282,Z775,Z775⟩,⟨(R u96 Z1607 96),Z5565,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2340 77),Z6672,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3143,Z7562,Z3143,Z3143⟩⟩,⟨⟨(R u21 Z1099 21),Z4502,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1865 u98 98),Z5757,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2509 113),Z6856,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,Z7726,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,⟨(R u74 Z1343 74),Z4980,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2045 48),Z6168,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2838 u115 115),Z7163,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z545,(R Z4142 u78 78),Z545,Z545⟩,⟨(R u21 Z1477 21),Z5427,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2233,Z6504,Z2233,Z2233⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7397,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4330,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1651 96),Z5606,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6739,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3189,(R Z7601 u83 83),Z3189,Z3189⟩⟩,⟨⟨(R u21 Z1159 21),Z4556,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1905,Z5785,Z1905,Z1905⟩,⟨Z2645,Z6879,Z2645,Z2645⟩,⟨Z3465,Z7780,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z300,Z4006,Z300,Z300⟩,⟨Z1373,Z5056,Z1373,Z1373⟩,⟨Z2084,(R Z6349 u83 83),Z2084,Z2084⟩,⟨Z2876,(R Z7321 u83 83),Z2876,Z2876⟩⟩,⟨⟨Z600,(R Z4182 u78 78),Z600,Z600⟩,⟨(R u32 Z1523 32),Z5475,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6588,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3060,Z7518,Z3060,Z3060⟩⟩,⟨⟨Z990,Z4390,Z990,Z990⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),Z5681,(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),Z6778,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3234,(R Z7628 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R u32 Z1206 32),Z4618,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1958,Z5848,Z1958,Z1958⟩,⟨(R Z2677 u115 115),Z7088,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3616,Z7806,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4054,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1407 u83 83),Z5343,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u34 Z2153 34),Z6385,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2942,Z7351,Z2942,Z2942⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4230,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1575 32),Z5524,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,Z6628,Z2300,Z2300⟩,⟨Z3101,Z7543,Z3101,Z3101⟩⟩,⟨⟨(R Z1036 u83 83),Z4446,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u34 Z1821 34),Z5724,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2472 112),(R Z6816 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7709,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u96 Z1244 96),Z4666,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1996,Z5934,Z1996,Z1996⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7106 u83 83),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3716,Z7840,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3858,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1316,Z4720,Z1316,Z1316⟩,⟨Z2025,Z6137,Z2025,Z2025⟩,⟨Z2797,Z7149,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4114,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5393,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,(R Z6428 u83 83),Z2209,Z2209⟩,⟨Z2992,Z7381,Z2992,Z2992⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4292,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5576,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),Z6688,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3154,(R Z7579 u83 83),Z3154,Z3154⟩⟩,⟨⟨(R u70 Z1133 70),Z4514,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,Z5767,Z1869,Z1869⟩,⟨(R u113 Z2517 113),Z6860,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,Z7731,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3884,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z4985,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2058 112),Z6252,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2852,Z7170,Z2852,Z2852⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z4152 u78 78),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u77 Z1498 77),Z5437,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2237,Z6520,Z2237,Z2237⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7494 u83 83),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z920,Z4348,Z920,Z920⟩,⟨(R u96 Z1655 96),Z5624,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2399 u78 78),Z6744,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3201,(R Z7608 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u21 Z1164 21),Z4568,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1923 u69 69),Z5800,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7055 u83 83),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3536,Z7785,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z315,Z4020,Z315,Z315⟩,⟨Z1377,(R Z5176 u78 78),Z1377,Z1377⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6359,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2891,(R Z7326 u83 83),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z607 74),Z4190,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1533 32),Z5488,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6596,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,Z7531,Z3077,Z3077⟩⟩,⟨⟨Z997,Z4400,Z997,Z997⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5703,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2432 112),Z6798,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3249,Z7697,Z3249,Z3249⟩⟩,⟨⟨(R u32 Z1215 32),Z4628,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u70 Z1970 70),Z5856,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2712 113),Z7092,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3620,Z7815,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4066,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1411 u83 83),Z5353,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u74 Z2172 74),Z6393,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2962,Z7364,Z2962,Z2962⟩⟩,⟨⟨(R Z747 u13 13),Z4242,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1579 32),Z5534,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2318 u13 13),Z6637,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3108,Z7547,Z3108,Z3108⟩⟩,⟨⟨(R Z1040 u83 83),Z4462,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u34 Z1831 34),Z5731,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u112 Z2476 112),Z6832,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7713,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1254,Z4676,Z1254,Z1254⟩,⟨Z2006,Z5998,Z2006,Z2006⟩,⟨Z2768,Z7122,Z2768,Z2768⟩,⟨Z3735,Z7849,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨(R Z1333 u10 10),Z4730,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2029,Z6141,Z2029,Z2029⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7153,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z518,(R Z4124 u78 78),Z518,Z518⟩,⟨(R u96 Z1456 96),Z5399,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,(R Z6433 u83 83),Z2224,Z2224⟩,⟨Z2996,Z7386,Z2996,Z2996⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4306,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5581,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6701,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3158,(R Z7583 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z1139,Z4530,Z1139,Z1139⟩,⟨Z1880,Z5773,Z1880,Z1880⟩,⟨(R (R u113 Z2521 113) u115 115),Z6865,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3452,Z7771,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3978 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1355,Z4997,Z1355,Z1355⟩,⟨(R u112 Z2067 112),Z6267,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,Z7309,Z2864,Z2864⟩⟩,⟨⟨(R Z587 u10 10),(R Z4162 u78 78),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1505,Z5454,Z1505,Z1505⟩,⟨Z2241,Z6532,Z2241,Z2241⟩,⟨Z3044,(R Z7498 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R Z933 u66 66),Z4362,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5654,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6766 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3208,(R Z7616 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z1194,Z4584,Z1194,Z1194⟩,⟨(R u34 Z1929 34),Z5814,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2665,Z7061,Z2665,Z2665⟩,⟨Z3566,Z7792,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z334,Z4030,Z334,Z334⟩,⟨Z1385,Z5281,Z1385,Z1385⟩,⟨(R Z2134 u73 73),Z6368,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2927 113),(R Z7330 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),Z4206,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78)⟩,⟨(R u96 Z1547 96),Z5496,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6606,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3082,Z7535,Z3082,Z3082⟩⟩,⟨⟨Z1014,Z4414,Z1014,Z1014⟩,⟨Z1796,Z5713,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6802,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3253,Z7701,Z3253,Z3253⟩⟩,⟨⟨(R u32 Z1221 32),Z4640,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1980,Z5864,Z1980,Z1980⟩,⟨(R u113 Z2724 113),(R Z7098 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3675,Z7823,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u70 Z382 70),Z4078,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u32 Z1418 32),Z5371,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,(R Z6405 u83 83),Z2189,Z2189⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7368,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u77 Z762 77),Z4258,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1599 96),Z5541,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2330 77),Z6645,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7551,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1050 21),Z4478,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1843,Z5742,Z1843,Z1843⟩,⟨(R u112 Z2480 112),Z6837,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3331,Z7717,Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z4686,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2013,Z6005,Z2013,Z2013⟩,⟨Z2776,Z7127,Z2776,Z2776⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u132 132),Z3875,(R (R Z164 u3 3) u132 132),(R (R Z164 u3 3) u132 132)⟩,⟨(R u74 Z1339 74),Z4946,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2038 48),Z6155,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,Z7157,Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z4132 u78 78),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1466,Z5411,Z1466,Z1466⟩,⟨Z2229,(R Z6441 u83 83),Z2229,Z2229⟩,⟨Z3005,Z7393,Z3005,Z3005⟩⟩,⟨⟨Z894,Z4316,Z894,Z894⟩,⟨(R u96 Z1647 96),Z5587,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6732,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3179,(R Z7597 u83 83),Z3179,Z3179⟩⟩,⟨⟨Z1148,Z4542,Z1148,Z1148⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z5778,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,Z7776,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),Z3990,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨Z1368,Z5014,Z1368,Z1368⟩,⟨(R u112 Z2074 112),Z6285,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2869,Z7314,Z2869,Z2869⟩⟩,⟨⟨(R u74 Z593 74),(R Z4170 u78 78),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1519,Z5467,Z1519,Z1519⟩,⟨(R u48 Z2248 48),Z6577,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3050 u115 115),Z7514,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4374,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1727 34),Z5666,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2408 48),Z6772,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3223,(R Z7621 u83 83),Z3223,Z3223⟩⟩,⟨⟨(R Z1198 u85 85),Z4600,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u34 Z1941 34),Z5831,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2673,(R Z7082 u83 83),Z2673,Z2673⟩,⟨Z3593,Z7799,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4044,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1398,Z5335,Z1398,Z1398⟩,⟨Z2139,Z6376,Z2139,Z2139⟩,⟨(R u113 Z2934 113),Z7346,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4218,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1560 96),Z5506,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z6620,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3092,Z7539,Z3092,Z3092⟩⟩,⟨⟨Z1030,Z4430,Z1030,Z1030⟩,⟨(R (R Z1817 u67 67) u115 115),Z5719,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z6810 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,Z7705,Z3260,Z3260⟩⟩,⟨⟨(R u96 Z1236 96),Z4648,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,Z5870,Z1990,Z1990⟩,⟨Z2749,(R Z7102 u83 83),Z2749,Z2749⟩,⟨Z3684,Z7833,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z389,Z4090,Z389,Z389⟩,⟨(R u32 Z1425 32),Z5376,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2199,(R Z6415 u83 83),Z2199,Z2199⟩,⟨Z2983,Z7373,Z2983,Z2983⟩⟩,⟨⟨(R u77 Z766 77),Z4270,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1603 96),Z5550,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2336 77),Z6660,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3135,Z7557,Z3135,Z3135⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z4490,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1853,Z5747,Z1853,Z1853⟩,⟨(R u112 Z2485 112),Z6850,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3339,Z7721,Z3339,Z3339⟩⟩,⟨⟨(R Z1304 u73 73),Z4694,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨Z2017,Z6115,Z2017,Z2017⟩,⟨Z2782,Z7140,Z2782,Z2782⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3830,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨Z1311,Z4714,Z1311,Z1311⟩,⟨Z2022,Z6133,Z2022,Z2022⟩,⟨Z2787,Z7146,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z501 74),Z4102,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z5384,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R Z6424 u83 83),Z2205,Z2205⟩,⟨Z2988,Z7378,Z2988,Z2988⟩⟩,⟨⟨Z777,Z4284,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5569,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2341 77),Z6676,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3147,Z7564,Z3147,Z3147⟩⟩,⟨⟨(R u21 Z1100 21),Z4506,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1866 u98 98),Z5759,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,Z7727,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,⟨(R u74 Z1347 74),Z4981,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2047 48),(R Z6241 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2839 u115 115),Z7165,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z548,(R Z4144 u78 78),Z548,Z548⟩,⟨(R u21 Z1481 21),Z5429,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2234,Z6508,Z2234,Z2234⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7490 u83 83),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z4334,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),Z5611,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6740,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3190,(R Z7602 u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u21 Z1160 21),Z4558,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1911,Z5786,Z1911,Z1911⟩,⟨Z2646,Z6881,Z2646,Z2646⟩,⟨Z3467,Z7781,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z308,Z4010,Z308,Z308⟩,⟨Z1374,(R Z5158 u78 78),Z1374,Z1374⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6351 u83 83),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2879,(R Z7323 u83 83),Z2879,Z2879⟩⟩,⟨⟨Z601,(R Z4184 u78 78),Z601,Z601⟩,⟨(R u32 Z1530 32),Z5476,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6592,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3061,Z7519,Z3061,Z3061⟩⟩,⟨⟨Z992,Z4392,Z992,Z992⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),Z5684,(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),(R Z6793 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3235,(R Z7629 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R u32 Z1209 32),Z4620,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u70 Z1959 70),Z5850,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2678 u115 115),Z7089,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3617,Z7808,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z353,Z4058,Z353,Z353⟩,⟨(R Z1408 u83 83),Z5347,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R Z2159 u10 10),Z6386,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2946,Z7352,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5526,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,Z6629,Z2306,Z2306⟩,⟨Z3103,Z7544,Z3103,Z3103⟩⟩,⟨⟨(R Z1037 u83 83),Z4450,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u34 Z1822 34),Z5727,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2473 112),(R Z6817 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7710,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u96 Z1245 96),Z4668,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2001,Z5938,Z2001,Z2001⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7119,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3719,Z7844,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3860,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1328 u10 10),Z4722,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨Z2807,Z7150,Z2807,Z2807⟩⟩,⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),Z4116,(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78)⟩,⟨(R u96 Z1450 96),Z5394,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,(R Z6429 u83 83),Z2212,Z2212⟩,⟨Z2993,Z7382,Z2993,Z2993⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4294,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1634 32),Z5577,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2350 48),Z6692,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3155,(R Z7580 u83 83),Z3155,Z3155⟩⟩,⟨⟨Z1134,Z4518,Z1134,Z1134⟩,⟨(R Z1870 u98 98),Z5770,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2518 113),Z6861,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3436,Z7732,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3885,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1351,Z4990,Z1351,Z1351⟩,⟨(R u112 Z2061 112),Z6261,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2853,Z7171,Z2853,Z2853⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4154 u78 78),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1499,Z5444,Z1499,Z1499⟩,⟨Z2238,Z6524,Z2238,Z2238⟩,⟨Z3031,(R Z7495 u83 83),Z3031,Z3031⟩⟩,⟨⟨(R Z930 u66 66),Z4350,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u96 Z1656 96),Z5637,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,⟨Z3205,(R Z7609 u83 83),Z3205,Z3205⟩⟩,⟨⟨Z1167,Z4574,Z1167,Z1167⟩,⟨Z1924,Z5803,Z1924,Z1924⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7057,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3539,Z7787,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z320,Z4022,Z320,Z320⟩,⟨Z1378,(R Z5181 u78 78),Z1378,Z1378⟩,⟨Z2110,Z6360,Z2110,Z2110⟩,⟨Z2892,(R Z7327 u83 83),Z2892,Z2892⟩⟩,⟨⟨Z611,Z4194,Z611,Z611⟩,⟨(R u32 Z1534 32),Z5489,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6597,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,Z7532,Z3078,Z3078⟩⟩,⟨⟨Z999,Z4402,Z999,Z999⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5709,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z6799,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3250,Z7698,Z3250,Z3250⟩⟩,⟨⟨(R u32 Z1216 32),Z4630,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1971 u98 98),Z5858,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2713 113),Z7093,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3654,Z7816,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z378,Z4068,Z378,Z378⟩,⟨(R Z1412 u83 83),Z5357,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u74 Z2178 74),Z6396,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2965,Z7365,Z2965,Z2965⟩⟩,⟨⟨(R Z748 u13 13),Z4246,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1580 32),Z5537,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2319 u13 13),Z6639,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3109,Z7548,Z3109,Z3109⟩⟩,⟨⟨Z1041,Z4466,Z1041,Z1041⟩,⟨(R u34 Z1832 34),Z5737,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u112 Z2477 112),Z6833,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7714,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1255,Z4678,Z1255,Z1255⟩,⟨Z2007,Z6000,Z2007,Z2007⟩,⟨Z2771,Z7123,Z2771,Z2771⟩,⟨Z3737,Z7852,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨Z1335,Z4732,Z1335,Z1335⟩,⟨Z2030,Z6143,Z2030,Z2030⟩,⟨Z2821,Z7154,Z2821,Z2821⟩⟩,⟨⟨Z519,(R Z4126 u78 78),Z519,Z519⟩,⟨(R u96 Z1457 96),Z5402,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,(R Z6435 u83 83),Z2225,Z2225⟩,⟨Z2997,Z7388,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4308,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1643 96),Z5582,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6704,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3163,(R Z7584 u83 83),Z3163,Z3163⟩⟩,⟨⟨(R u70 Z1140 70),Z4532,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1886,Z5774,Z1886,Z1886⟩,⟨(R u113 Z2549 113),Z6866,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,Z7772,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R Z3980 u78 78),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z6269,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,Z7311,Z2865,Z2865⟩⟩,⟨⟨(R Z588 u10 10),(R Z4164 u78 78),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u77 Z1508 77),Z5455,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2242,Z6572,Z2242,Z2242⟩,⟨(R Z3046 u115 115),(R Z7499 u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z934 u66 66),Z4364,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z6768,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3210,(R Z7618 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4586,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u34 Z1930 34),Z5825,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2666,Z7064,Z2666,Z2666⟩,⟨Z3572,Z7794,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z335,Z4034,Z335,Z335⟩,⟨Z1389,Z5321,Z1389,Z1389⟩,⟨(R Z2135 u73 73),Z6370,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2928 113),(R Z7331 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),Z4210,(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78)⟩,⟨(R u96 Z1549 96),Z5498,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),Z6608,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3086,Z7536,Z3086,Z3086⟩⟩,⟨⟨Z1027,Z4418,Z1027,Z1027⟩,⟨(R Z1812 u115 115),Z5714,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),Z6804,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3254,Z7702,Z3254,Z3254⟩⟩,⟨⟨(R u96 Z1229 96),Z4642,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,Z5866,Z1981,Z1981⟩,⟨(R Z2731 u85 85),(R Z7099 u83 83),(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3680,Z7825,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u70 Z383 70),Z4080,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u32 Z1419 32),Z5372,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,(R Z6408 u83 83),Z2191,Z2191⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7370,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u77 Z763 77),Z4260,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1600 96),Z5543,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2331 77),Z6647,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7552,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1056 21),Z4482,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1850,Z5743,Z1850,Z1850⟩,⟨(R u112 Z2481 112),Z6838,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3333,Z7718,Z3333,Z3333⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z4688,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2014,Z6008,Z2014,Z2014⟩,⟨Z2779,Z7137,Z2779,Z2779⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u3 3) u132 132),Z3876,(R (R Z165 u3 3) u132 132),(R (R Z165 u3 3) u132 132)⟩,⟨Z1340,Z4951,Z1340,Z1340⟩,⟨(R u48 Z2039 48),Z6156,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2834 u115 115),Z7158,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R Z4134 u78 78),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1471 21),Z5414,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2230,(R Z6444 u83 83),Z2230,Z2230⟩,⟨Z3006,Z7394,Z3006,Z3006⟩⟩,⟨⟨Z895,Z4318,Z895,Z895⟩,⟨(R u96 Z1648 96),Z5588,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6734,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,(R Z7598 u83 83),Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1149 21),Z4546,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z5781,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2555 113),Z6872,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7777,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3994,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1369,Z5015,Z1369,Z1369⟩,⟨(R u112 Z2076 112),Z6287,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2870,Z7315,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z594 74),(R Z4172 u78 78),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1520 32),Z5468,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z6579,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3051 u115 115),Z7515,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4378,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1730 34),Z5667,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u48 Z2409 48),Z6773,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3229,(R Z7623 u83 83),Z3229,Z3229⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4606,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z1948 u6 6),Z5832,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2674,Z7084,Z2674,Z2674⟩,⟨Z3596,Z7801,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4046,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1399,Z5338,Z1399,Z1399⟩,⟨(R u34 Z2141 34),Z6377,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2936 113),Z7347,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z692 u6 6) u10 10) u13 13),Z4222,(R (R (R Z692 u6 6) u10 10) u13 13),(R (R (R Z692 u6 6) u10 10) u13 13)⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z6621,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3094,Z7540,Z3094,Z3094⟩⟩,⟨⟨Z1031,Z4434,Z1031,Z1031⟩,⟨Z1818,Z5721,Z1818,Z1818⟩,⟨(R u48 Z2458 48),(R Z6811 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3261,Z7706,Z3261,Z3261⟩⟩,⟨⟨(R u96 Z1238 96),Z4650,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1991,Z5871,Z1991,Z1991⟩,⟨Z2750,(R Z7103 u83 83),Z2750,Z2750⟩,⟨Z3688,Z7835,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u70 Z391 70),Z4092,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u32 Z1426 32),Z5377,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z6416 u83 83),Z2200,Z2200⟩,⟨Z2984,Z7374,Z2984,Z2984⟩⟩,⟨⟨Z767,Z4274,Z767,Z767⟩,⟨(R u96 Z1604 96),Z5562,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2337 77),Z6664,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3137,Z7558,Z3137,Z3137⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z4492,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1854,Z5748,Z1854,Z1854⟩,⟨(R u112 Z2487 112),Z6852,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3392,Z7723,Z3392,Z3392⟩⟩,⟨⟨(R Z1305 u73 73),Z4698,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z2018,Z6116,Z2018,Z2018⟩,⟨Z2783,Z7141,Z2783,Z2783⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3831,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1312,Z4716,Z1312,Z1312⟩,⟨Z2023,Z6135,Z2023,Z2023⟩,⟨Z2795,Z7147,Z2795,Z2795⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),Z4106,(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78)⟩,⟨(R u96 Z1444 96),Z5385,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,(R Z6425 u83 83),Z2206,Z2206⟩,⟨Z2990,Z7379,Z2990,Z2990⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4286,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1624,Z5570,Z1624,Z1624⟩,⟨Z2342,Z6680,Z2342,Z2342⟩,⟨Z3152,Z7565,Z3152,Z3152⟩⟩,⟨⟨(R u21 Z1102 21),Z4510,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1867 u98 98),Z5764,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2515 113),Z6858,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,Z7728,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3882,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1348,Z4982,Z1348,Z1348⟩,⟨(R u48 Z2048 48),(R Z6243 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z7167,Z2840,Z2840⟩⟩,⟨⟨Z557,(R Z4146 u78 78),Z557,Z557⟩,⟨(R u21 Z1484 21),Z5433,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2235,Z6512,Z2235,Z2235⟩,⟨(R (R Z3022 u57 57) u187 187),(R Z7492 u83 83),(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z4338,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1653 96),Z5616,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6742,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3191,(R Z7603 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R u21 Z1161 21),Z4560,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1920 u69 69),Z5787,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2647,Z6882,Z2647,Z2647⟩,⟨Z3510,Z7783,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z309,Z4014,Z309,Z309⟩,⟨Z1375,(R Z5161 u78 78),Z1375,Z1375⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6352 u83 83),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2887,(R Z7324 u83 83),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z605 74),(R Z4186 u78 78),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1531 32),Z5478,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6593,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3066,Z7520,Z3066,Z3066⟩⟩,⟨⟨Z993,Z4394,Z993,Z993⟩,⟨Z1765,Z5692,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z6795,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3236,(R Z7630 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R u32 Z1210 32),Z4624,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u70 Z1960 70),Z5852,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2679 u115 115),Z7090,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3618,Z7812,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z374 u6 6),Z4062,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1409,Z5351,Z1409,Z1409⟩,⟨(R u74 Z2166 74),Z6388,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2958,Z7362,Z2958,Z2958⟩⟩,⟨⟨(R Z745 u13 13),Z4234,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1577 32),Z5528,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2309,Z6632,Z2309,Z2309⟩,⟨Z3104,Z7545,Z3104,Z3104⟩⟩,⟨⟨(R Z1038 u83 83),Z4454,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1825,Z5728,Z1825,Z1825⟩,⟨(R u112 Z2474 112),Z6830,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7711,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u96 Z1247 96),Z4670,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2002,(R Z5977 u83 83),Z2002,Z2002⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7120,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3721,Z7846,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1329,Z4724,Z1329,Z1329⟩,⟨Z2027,Z6139,Z2027,Z2027⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7151,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),Z4118,(R (R u74 (R Z511 u66 66) 74) u78 78),(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨(R u96 Z1451 96),Z5397,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2214,(R Z6431 u83 83),Z2214,Z2214⟩,⟨Z2994,Z7383,Z2994,Z2994⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4298,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1638 32),Z5579,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),Z6696,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3156,(R Z7581 u83 83),Z3156,Z3156⟩⟩,⟨⟨(R u70 Z1137 70),Z4522,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1871,Z5771,Z1871,Z1871⟩,⟨(R u113 Z2519 113),Z6863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3437,Z7769,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3886,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1352 74),Z4995,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2064 112),Z6264,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2856,Z7172,Z2856,Z2856⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4158 u78 78),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u77 Z1502 77),Z5445,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2239,Z6525,Z2239,Z2239⟩,⟨Z3032,(R Z7496 u83 83),Z3032,Z3032⟩⟩,⟨⟨Z931,Z4354,Z931,Z931⟩,⟨(R u96 Z1658 96),Z5638,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z6746,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3206,(R Z7612 u83 83),Z3206,Z3206⟩⟩,⟨⟨Z1173,Z4578,Z1173,Z1173⟩,⟨(R u34 Z1925 34),Z5807,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7059,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3540,Z7789,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4026,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨Z1380,(R Z5183 u78 78),Z1380,Z1380⟩,⟨Z2115,Z6365,Z2115,Z2115⟩,⟨(R u113 Z2921 113),(R Z7328 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z616,Z4198,Z616,Z616⟩,⟨(R u32 Z1535 32),Z5493,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6600,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3080,Z7533,Z3080,Z3080⟩⟩,⟨⟨Z1005,Z4406,Z1005,Z1005⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5711,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),Z6800,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3251,Z7699,Z3251,Z3251⟩⟩,⟨⟨(R u32 Z1218 32),Z4634,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R u113 Z2718 113),Z7094,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3656,Z7819,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4070,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1413,Z5363,Z1413,Z1413⟩,⟨(R u74 Z2181 74),Z6398,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7366,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z749,Z4250,Z749,Z749⟩,⟨(R u32 Z1581 32),Z5538,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2328 77),Z6640,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3115,Z7549,Z3115,Z3115⟩⟩,⟨⟨(R u21 Z1044 21),Z4470,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u34 Z1833 34),Z5738,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u112 Z2478 112),Z6834,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7715,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z4680,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2009,Z6001,Z2009,Z2009⟩,⟨Z2774,Z7124,Z2774,Z2774⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨(R u74 Z1336 74),Z4768,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2032 48),Z6148,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2822,Z7155,Z2822,Z2822⟩⟩,⟨⟨Z522,(R Z4128 u78 78),Z522,Z522⟩,⟨(R u96 Z1458 96),Z5403,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R Z6436 u83 83),Z2226,Z2226⟩,⟨Z2998,Z7390,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4310,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1644 96),Z5584,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6708,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3166,(R Z7585 u83 83),Z3166,Z3166⟩⟩,⟨⟨(R u70 Z1141 70),Z4534,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5776,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2550 113),Z6867,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,Z7773,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3982,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1362,Z5006,Z1362,Z1362⟩,⟨(R u112 Z2071 112),Z6276,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,Z7312,Z2866,Z2866⟩⟩,⟨⟨Z590,(R Z4166 u78 78),Z590,Z590⟩,⟨(R u77 Z1511 77),Z5462,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2243 48),Z6573,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3047 u115 115),(R Z7500 u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z941,Z4366,Z941,Z941⟩,⟨(R u34 Z1723 34),Z5657,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2406 48),Z6770,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3211,(R Z7619 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4590,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1932,Z5827,Z1932,Z1932⟩,⟨Z2671,Z7065,Z2671,Z2671⟩,⟨Z3589,Z7796,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z336,Z4038,Z336,Z336⟩,⟨Z1390,Z5326,Z1390,Z1390⟩,⟨Z2136,Z6372,Z2136,Z2136⟩,⟨(R u113 Z2930 113),Z7344,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R u77 (R Z667 u73 73) 77) u78 78),Z4212,(R (R u77 (R Z667 u73 73) 77) u78 78),(R (R u77 (R Z667 u73 73) 77) u78 78)⟩,⟨(R u96 Z1556 96),Z5503,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z6612,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3087,Z7537,Z3087,Z3087⟩⟩,⟨⟨Z1028,Z4422,Z1028,Z1028⟩,⟨(R (R Z1814 u67 67) u115 115),Z5715,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2453,(R Z6807 u83 83),Z2453,Z2453⟩,⟨Z3255,Z7703,Z3255,Z3255⟩⟩,⟨⟨(R u96 Z1232 96),Z4644,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,Z5867,Z1988,Z1988⟩,⟨Z2734,(R Z7100 u83 83),Z2734,Z2734⟩,⟨Z3682,Z7826,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z385,Z4082,Z385,Z385⟩,⟨(R u32 Z1420 32),Z5374,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,(R Z6413 u83 83),Z2192,Z2192⟩,⟨Z2973,Z7371,Z2973,Z2973⟩⟩,⟨⟨(R u77 Z764 77),Z4262,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1601 96),Z5547,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2334 77),Z6652,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3132,Z7553,Z3132,Z3132⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z4484,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1851,Z5744,Z1851,Z1851⟩,⟨(R u112 Z2482 112),Z6848,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,Z7719,Z3335,Z3335⟩⟩,⟨⟨Z1281,Z4690,Z1281,Z1281⟩,⟨Z2015,Z6012,Z2015,Z2015⟩,⟨Z2780,Z7138,Z2780,Z2780⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨Z184,Z3878,Z184,Z184⟩,⟨(R u74 Z1341 74),Z4959,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2041 48),Z6160,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2835 u115 115),Z7159,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z4136 u78 78),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1473,Z5416,Z1473,Z1473⟩,⟨Z2231,(R Z6448 u83 83),Z2231,Z2231⟩,⟨Z3009,Z7395,Z3009,Z3009⟩⟩,⟨⟨Z897,Z4322,Z897,Z897⟩,⟨(R u96 Z1649 96),Z5598,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R Z6735 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,(R Z7599 u83 83),Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1151 21),Z4550,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1899,Z5782,Z1899,Z1899⟩,⟨(R u113 Z2557 113),Z6873,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z7778,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z3998,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨Z1370,Z5016,Z1370,Z1370⟩,⟨Z2079,Z6288,Z2079,Z2079⟩,⟨Z2872,Z7316,Z2872,Z2872⟩⟩,⟨⟨(R u74 Z595 74),(R Z4174 u78 78),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1521 32),Z5472,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z6580,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z7516,Z3052,Z3052⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4382,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z5671,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z6775,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3232,(R Z7624 u83 83),Z3232,Z3232⟩⟩,⟨⟨Z1201,Z4610,Z1201,Z1201⟩,⟨Z1953,Z5836,Z1953,Z1953⟩,⟨(R Z2675 u115 115),Z7086,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3614,Z7802,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4050 u78 78),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1402,Z5339,Z1402,Z1402⟩,⟨(R u34 Z2144 34),Z6380,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2937 113),Z7348,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R Z693 u6 6) u10 10) u13 13),Z4224,(R (R (R Z693 u6 6) u10 10) u13 13),(R (R (R Z693 u6 6) u10 10) u13 13)⟩,⟨(R u32 Z1573 32),Z5514,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2292,Z6623,Z2292,Z2292⟩,⟨Z3099,Z7541,Z3099,Z3099⟩⟩,⟨⟨Z1034,Z4438,Z1034,Z1034⟩,⟨(R u34 Z1819 34),Z5722,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2464 48),(R Z6812 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3262,Z7707,Z3262,Z3262⟩⟩,⟨⟨(R u96 Z1241 96),Z4658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1992,Z5872,Z1992,Z1992⟩,⟨Z2754,(R Z7104 u83 83),Z2754,Z2754⟩,⟨Z3707,Z7837,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u70 Z392 70),Z4094,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u32 Z1430 32),Z5381,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,(R Z6417 u83 83),Z2201,Z2201⟩,⟨Z2985,Z7375,Z2985,Z2985⟩⟩,⟨⟨Z768,Z4276,Z768,Z768⟩,⟨(R u96 Z1605 96),Z5563,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,Z6665,Z2338,Z2338⟩,⟨Z3138,Z7559,Z3138,Z3138⟩⟩,⟨⟨Z1095,Z4494,Z1095,Z1095⟩,⟨Z1863,Z5750,Z1863,Z1863⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,Z7724,Z3394,Z3394⟩⟩,⟨⟨(R Z1306 u73 73),Z4702,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2019,(R Z6117 u83 83),Z2019,Z2019⟩,⟨Z2784,Z7142,Z2784,Z2784⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1314,Z4718,Z1314,Z1314⟩,⟨Z2024,Z6136,Z2024,Z2024⟩,⟨Z2796,Z7148,Z2796,Z2796⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),Z4110,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78)⟩,⟨(R u96 Z1445 96),Z5389,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,(R Z6427 u83 83),Z2208,Z2208⟩,⟨Z2991,Z7380,Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4290,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1631 32),Z5574,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2348,Z6684,Z2348,Z2348⟩,⟨Z3153,Z7566,Z3153,Z3153⟩⟩,⟨⟨(R u21 Z1104 21),Z4512,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1868 u98 98),Z5765,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2516 113),Z6859,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z7730,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3883,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z4984,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2050 48),(R Z6244 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2841,Z7168,Z2841,Z2841⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4150 u78 78),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1489 u13 13),Z5434,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2236,Z6516,Z2236,Z2236⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7493 u83 83),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z4346,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1654 96),Z5619,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z6743,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3193,(R Z7605 u83 83),Z3193,Z3193⟩⟩,⟨⟨(R u21 Z1163 21),Z4566,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1922 u69 69),Z5788,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2648,Z7054,Z2648,Z2648⟩,⟨Z3515,Z7784,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z310,Z4018,Z310,Z310⟩,⟨Z1376,(R Z5163 u78 78),Z1376,Z1376⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6357,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2890,(R Z7325 u83 83),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z606 74),(R Z4188 u78 78),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1532 32),Z5480,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6595,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,Z7521,Z3075,Z3075⟩⟩,⟨⟨Z996,Z4398,Z996,Z996⟩,⟨Z1770,Z5693,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z6797,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3248,(R Z7632 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R u32 Z1212 32),Z4626,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u70 Z1966 70),Z5855,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2708 113),Z7091,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3619,Z7813,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z375 u6 6),Z4064,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R Z1410 u83 83),Z5352,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u74 Z2169 74),Z6392,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2959,Z7363,Z2959,Z2959⟩⟩,⟨⟨(R Z746 u13 13),Z4238,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1578 32),Z5529,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6636,Z2312,Z2312⟩,⟨Z3105,Z7546,Z3105,Z3105⟩⟩,⟨⟨(R Z1039 u83 83),Z4458,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1828,Z5730,Z1828,Z1828⟩,⟨(R u112 Z2475 112),Z6831,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7712,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1250,Z4674,Z1250,Z1250⟩,⟨Z2004,Z5996,Z2004,Z2004⟩,⟨Z2762,Z7121,Z2762,Z2762⟩,⟨Z3733,Z7847,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3862,Z156,Z156⟩,⟨(R Z1330 u10 10),Z4726,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7152,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z512,(R Z4122 u78 78),Z512,Z512⟩,⟨(R u96 Z1452 96),Z5398,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,(R Z6432 u83 83),Z2219,Z2219⟩,⟨Z2995,Z7384,Z2995,Z2995⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4302,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1639 32),Z5580,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),Z6700,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3157,(R Z7582 u83 83),Z3157,Z3157⟩⟩,⟨⟨(R u70 Z1138 70),Z4524,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨(R u113 Z2520 113),Z6864,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3439,Z7770,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3974,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1353 74),Z4996,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2065 112),Z6265,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2861,(R Z7307 u83 83),Z2861,Z2861⟩⟩,⟨⟨Z565,(R Z4160 u78 78),Z565,Z565⟩,⟨(R u77 Z1504 77),Z5447,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2240,Z6528,Z2240,Z2240⟩,⟨Z3035,(R Z7497 u83 83),Z3035,Z3035⟩⟩,⟨⟨(R Z932 u66 66),Z4358,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5653,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6765,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3207,(R Z7614 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z1184,Z4582,Z1184,Z1184⟩,⟨Z1927,Z5811,Z1927,Z1927⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7060,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3564,Z7791,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z324 u135 135),Z4028,(R Z324 u135 135),(R Z324 u135 135)⟩,⟨Z1383,(R Z5188 u78 78),Z1383,Z1383⟩,⟨(R Z2133 u73 73),Z6367,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2924 113),(R Z7329 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 Z660 77),Z4202,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1546 96),Z5494,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6604,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3081,Z7534,Z3081,Z3081⟩⟩,⟨⟨Z1011,Z4410,Z1011,Z1011⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5712,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z6801,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3252,Z7700,Z3252,Z3252⟩⟩,⟨⟨(R u32 Z1219 32),Z4638,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1978,Z5862,Z1978,Z1978⟩,⟨(R u113 Z2719 113),(R Z7096 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3660,Z7821,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u70 Z380 70),Z4074,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2183 u98 98),Z6400,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7367,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u77 Z761 77),Z4254,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u32 Z1582 32),Z5540,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,Z6644,Z2329,Z2329⟩,⟨Z3121,Z7550,Z3121,Z3121⟩⟩,⟨⟨(R u21 Z1045 21),Z4474,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u34 Z1834 34),Z5741,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2479 112),Z6835,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7716,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z4682,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2010,Z6003,Z2010,Z2010⟩,⟨Z2775,Z7126,Z2775,Z2775⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨Z161,Z3874,Z161,Z161⟩,⟨Z1337,Z4940,Z1337,Z1337⟩,⟨(R u48 Z2035 48),Z6153,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2823,Z7156,Z2823,Z2823⟩⟩,⟨⟨Z531,(R Z4130 u78 78),Z531,Z531⟩,⟨Z1463,Z5410,Z1463,Z1463⟩,⟨Z2227,(R Z6440 u83 83),Z2227,Z2227⟩,⟨Z2999,Z7392,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5585,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6712,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3167,(R Z7586 u83 83),Z3167,Z3167⟩⟩,⟨⟨(R Z1143 u85 85),Z4538,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z5777,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,Z7774,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),Z3986,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨Z1364,Z5011,Z1364,Z1364⟩,⟨(R u112 Z2073 112),Z6280,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2867,Z7313,Z2867,Z2867⟩⟩,⟨⟨(R Z591 u10 10),(R Z4168 u78 78),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1514 u85 85),Z5466,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2247 48),Z6575,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3049 u115 115),Z7513,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4370,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1725 34),Z5665,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2407 48),Z6771,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3222,(R Z7620 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4598,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u34 Z1936 34),Z5830,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2672,Z7066,Z2672,Z2672⟩,⟨Z3591,Z7797,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z346,Z4042,Z346,Z346⟩,⟨Z1396,Z5331,Z1396,Z1396⟩,⟨(R u34 Z2138 34),Z6373,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u113 Z2933 113),Z7345,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),Z4214,(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78)⟩,⟨(R u96 Z1558 96),Z5505,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6616,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3088,Z7538,Z3088,Z3088⟩⟩,⟨⟨Z1029,Z4426,Z1029,Z1029⟩,⟨(R (R Z1815 u67 67) u115 115),Z5716,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),(R Z6809 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3258,Z7704,Z3258,Z3258⟩⟩,⟨⟨(R u96 Z1235 96),Z4646,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1989,Z5869,Z1989,Z1989⟩,⟨Z2748,(R Z7101 u83 83),Z2748,Z2748⟩,⟨Z3683,Z7828,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z386,Z4086,Z386,Z386⟩,⟨(R u32 Z1424 32),Z5375,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2197,(R Z6414 u83 83),Z2197,Z2197⟩,⟨Z2982,Z7372,Z2982,Z2982⟩⟩,⟨⟨(R u77 Z765 77),Z4266,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1602 96),Z5548,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,Z6656,Z2335,Z2335⟩,⟨Z3134,Z7555,Z3134,Z3134⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z4486,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1852,Z5745,Z1852,Z1852⟩,⟨(R u112 Z2484 112),Z6849,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3337,Z7720,Z3337,Z3337⟩⟩,⟨⟨(R Z1301 u73 73),Z4692,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2016,Z6113,Z2016,Z2016⟩,⟨Z2781,Z7139,Z2781,Z2781⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨Z185,Z3879,Z185,Z185⟩,⟨Z1342,Z4960,Z1342,Z1342⟩,⟨(R u48 Z2044 48),Z6161,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2836 u115 115),Z7161,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z544,(R Z4138 u78 78),Z544,Z544⟩,⟨(R u21 Z1475 21),Z5417,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2232,Z6500,Z2232,Z2232⟩,⟨Z3018,Z7396,Z3018,Z3018⟩⟩,⟨⟨(R (R Z904 u17 17) u146 146),Z4326,(R (R Z904 u17 17) u146 146),(R (R Z904 u17 17) u146 146)⟩,⟨(R u96 Z1650 96),Z5602,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6737,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3184,(R Z7600 u83 83),Z3184,Z3184⟩⟩,⟨⟨(R u21 Z1152 21),Z4554,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1900,Z5784,Z1900,Z1900⟩,⟨Z2628,Z6876,Z2628,Z2628⟩,⟨Z3464,Z7779,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z299 u66 66) 70) u78 78),Z4002,(R (R u70 (R Z299 u66 66) 70) u78 78),(R (R u70 (R Z299 u66 66) 70) u78 78)⟩,⟨Z1371,Z5053,Z1371,Z1371⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨Z2873,Z7318,Z2873,Z2873⟩⟩,⟨⟨Z599,(R Z4178 u78 78),Z599,Z599⟩,⟨(R u32 Z1522 32),Z5474,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6584,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z7517,Z3054,Z3054⟩⟩,⟨⟨Z989,Z4386,Z989,Z989⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),Z5679,(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),Z6777,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3233,(R Z7627 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R u32 Z1203 32),Z4614,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u70 Z1954 70),Z5847,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R Z2676 u115 115),Z7087,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3615,Z7804,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z4052 u78 78),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1405,Z5342,Z1405,Z1405⟩,⟨(R u34 Z2150 34),Z6384,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u113 Z2939 113),Z7350,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4226,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1574 32),Z5518,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6624,Z2295,Z2295⟩,⟨Z3100,Z7542,Z3100,Z3100⟩⟩,⟨⟨Z1035,Z4442,Z1035,Z1035⟩,⟨(R u34 Z1820 34),Z5723,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2471 48),(R Z6814 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3264,Z7708,Z3264,Z3264⟩⟩,⟨⟨(R u96 Z1242 96),Z4662,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1993,Z5922,Z1993,Z1993⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7105 u83 83),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3710,Z7838,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 Z395 70),Z4098,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u32 Z1431 32),Z5382,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R Z6419 u83 83),Z2203,Z2203⟩,⟨Z2986,Z7376,Z2986,Z2986⟩⟩,⟨⟨Z769,Z4278,Z769,Z769⟩,⟨(R u96 Z1606 96),Z5564,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2339 77),Z6668,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3141,Z7560,Z3141,Z3141⟩⟩,⟨⟨(R u21 Z1096 21),Z4498,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1864,Z5751,Z1864,Z1864⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,Z7725,Z3395,Z3395⟩⟩,⟨⟨Z1307,Z4706,Z1307,Z1307⟩,⟨Z2020,(R Z6119 u83 83),Z2020,Z2020⟩,⟨Z2785,Z7143,Z2785,Z2785⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39187 ok39187)
