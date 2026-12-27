import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s44451 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1126027464285159506) (lf 1106053)) (node (lf 1035927981531652230) (lf 9298140893534214635566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 945863682545041476) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579047833768) (lf 8560199055398266290190) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112710479093899) (lf 9297861658262689251352) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780697969049742) (lf 9372062992111659581512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 1044909887320145928) (lf 7583965257) (lf 7583965257)) (node (lf 69826975260759) (lf 1044946171204288532) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 221207) (lf 8855220868584682405918) (lf 221207) (lf 221207)) (node (lf 16711622837) (lf 1157540562082611208) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 747674506507747340) (lf 8120901717) (lf 8120901717)) (node (lf 8523800671) (lf 1108019656671526934) (lf 8523800671) (lf 8523800671))) (node (node (lf 990895282853224602) (lf 7527082324569524437036) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630403) (lf 141300398063638) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 1126015364959453196) (lf 8523604055) (lf 8523604055)) (node (lf 3227943) (lf 7748515307749944885286) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 8855419039062914973748) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314784459) (lf 141304023040074) (lf 129207314784459) (lf 129207314784459)) (node (lf 201219084517454) (lf 107756703105044) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 7527046286980775231620) (lf 9298077831044803428376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 9372026965513663807564) (lf 11879686289) (lf 11879686289)) (node (lf 119860996235458) (lf 7305658325498614562824) (lf 119860996235458) (lf 119860996235458)) (node (lf 1144050661371592886) (lf 882790193923571734) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 5838725143) (lf 6420241649148895789096) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 1157532865769537548) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1044912086343401484) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 1125991176642805786) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 9371864818334892130348) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 1157532866709061658) (lf 117111747289221) (lf 117111747289221)) (node (lf 778321) (lf 693632409685639182) (lf 778321) (lf 778321)) (node (lf 3440955) (lf 9076897053841562697766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110510650499205) (lf 3416479) (lf 110510650499205) (lf 110510650499205)) (node (lf 19998818348) (lf 9371909859828724056118) (lf 19998818348) (lf 19998818348)) (node (lf 5167947789) (lf 7748263089678137262088) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867123) (lf 1107970178647539732) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113811198713999) (lf 6420241642551826022428) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136852) (lf 9298239993616737894484) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704738771141) (lf 9076689871766028861448) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 137449959620630) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959660571) (lf 7379535391378320605224) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 882794047180668942) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 7305649320498383061004) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 1126015365898977306) (lf 3178765) (lf 3178765))) (node (node (lf 160532187643941) (lf 9298276000423524368428) (lf 160532187643941) (lf 160532187643941)) (node (lf 113812943986823) (lf 1157533966891794468) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 8559982882616152113166) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 9076743947946906239044) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624254603) (lf 9371657637358869921808) (lf 13624254603) (lf 13624254603)) (node (lf 103365905588364) (lf 9298077857433082495048) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989319) (lf 693629111150739464) (lf 6375989319) (lf 6375989319)) (node (lf 139104664461493) (lf 1107976775717404692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361882121) (lf 8855355975473992138780) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577454263) (lf 9372081032898448162936) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 639588114242846732) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663447770) (lf 909835981346619414) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 981871590655615114) (lf 9150548923247225389096) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325151) (lf 91270269943828) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 8560172032700990390284) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 8560172045895129923620) (lf 3490073) (lf 3490073))) (node (node (lf 1324087980348211239) (lf 8855355985369596788782) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729796874311) (lf 945847186716147745) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108013067185733798) (lf 9076545759876487626766) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490133) (lf 1126027463479853126) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 9076897090125446414440) (lf 1597575)) (node (lf 57727112241161) (lf 9372026949020989390894) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 1157560357318737988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389533773) (lf 9002956941965119864846) (lf 8389533773) (lf 8389533773))) (node (node (lf 112709673787525) (lf 7527046284777389129752) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 9150512914241415659596) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 6125012661583527231496) (lf 50033618231379) (lf 50033618231379)) (node (lf 13798732086666477846614) (lf 1044950569250865172) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 5704458261) (lf 8043618172535514284062) (lf 5704458261) (lf 5704458261)) (node (lf 4094124059) (lf 141304022499336) (lf 4094124059) (lf 4094124059)) (node (lf 8120901657) (lf 945832893064839180) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 7231862351899992031258) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 17044242358287) (lf 8855256905078282829868) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 141301337702422) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 78066802130958) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 1126007670122774566) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 9372080995515052818484) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 141304023105618) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 127550328324116) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 9371927857734559154200) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 8855392031758801862734) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 9076545756577952743432) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 1044919782924828694) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210772) (lf 9297933724652820332584) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 1157540562351046668) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 6051225687487578062860) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 9002893898167406329882) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 9298086849239174463532) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 1157552657918656538) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827033) (lf 891790796242731022) (lf 1827033) (lf 1827033)) (node (lf 3408193) (lf 7748524331441874059332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 401453) (lf 9372080996614564446262) (lf 401453) (lf 401453)) (node (lf 121509793800333) (lf 639585915219591176) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329415221) (lf 891802890870751252) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96217938911367) (lf 9297933718055750565916) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058213) (lf 9298239994716249522262) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716114) (lf 9002920909869565952008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302812229816) (lf 945847186716147734) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107160603) (lf 7600959370658021179432) (lf 6107160603) (lf 6107160603)) (node (lf 4228243487) (lf 1157540562485264398) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 1125990076191637516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 9076897047244492931098) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063557) (lf 9150404811357684154414) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 1157540563961659428) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 6125057700878335901710) (lf 15638241477) (lf 15638241477)) (node (lf 3457353) (lf 1126027463345635396) (lf 3457353) (lf 3457353)))) (node (node (node (lf 909811796654784651) (lf 9371720687753653223440) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 401455) (lf 9298086864632337252424) (lf 401455) (lf 401455)) (node (lf 122609439694991) (lf 891787497707831304) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982748852) (lf 945863679390810132) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 82209907429036952849055752) (lf 9150666010240467468316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 141303753916449) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 6124958620587021942796) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052309766652090) (lf 137452241600534) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1286173) (lf 9150666016837537234984) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 141300800765972) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 7748524300655548481548) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 7748524313849688014884) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 8043708253324154880046) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 1098969576328445985) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 7748515294555805351950) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539291) (lf 8560235117180634153034) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 9371765743541136310324) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033081294923) (lf 1157552660871446598) (lf 50033081294923) (lf 50033081294923)) (node (lf 200119438671948) (lf 9076842997451894620174) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 95118293049477) (lf 9371720692151699734552) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670225) (lf 9298113888429124780108) (lf 3288670225) (lf 3288670225)) (node (lf 63228026216531) (lf 8559982879317617229832) (lf 63228026216531) (lf 63228026216531)) (node (lf 140204444672183) (lf 1099005860212703252) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190542357) (lf 9371864810638310735902) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 141296639590412) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 137448348876812) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 9076536759274302636058) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431767) (lf 8855337969871575646252) (lf 52231030431767) (lf 52231030431767)) (node (lf 178126521466949) (lf 141303753916438) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 882783596853755918) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 9076689888258703278118) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 8855355989767643299894) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1157560360539963508) (lf 1679437) (lf 1679437)) (node (lf 7584161841) (lf 738675003700232212) (lf 7584161841) (lf 7584161841))) (node (node (lf 1216014783430656015) (lf 9298275989428408090648) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12483739828) (lf 9371909873022863589454) (lf 12483739828) (lf 12483739828)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 747687700647411734) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118757994471560) (lf 8855220874082240544808) (lf 118757994471560) (lf 118757994471560)) (node (lf 16980091067) (lf 141304022532108) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 7453178237092054122508) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 8560181047596826542106) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 9371900847131911159852) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 1157560354500165658) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1098956382188781582) (lf 2105561) (lf 2105561)) (node (lf 3522881) (lf 1126008771647684676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 6198790635083801870468) (lf 1144026468625399884) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 368653) (lf 8855364999165921312826) (lf 368653) (lf 368653)) (node (lf 120960038027404) (lf 7305550239107557474312) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528305913909) (lf 1107975676205760532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6420178585566483398790) (lf 9371729701549977747484) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 9372081014206750490710) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 9002956938666584981512) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204713140411) (lf 137450093854742) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120407194837147) (lf 9371846801737359360040) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 141304022548494) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 7748380185467472363532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408145) (lf 7305658340891777351716) (lf 3408145) (lf 3408145))) (node (node (lf 125906229502117) (lf 9371783754641110941742) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1098968477689872420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 8560027918612425900046) (lf 15369543845) (lf 15369543845)) (node (lf 3195211) (lf 8560199086184591867974) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217707533) (lf 9298077826646756917264) (lf 42334217707533) (lf 42334217707533)) (node (lf 385039) (lf 8855401035659521736776) (lf 385039) (lf 385039)) (node (lf 113813011087502) (lf 137448080441352) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298276040562678857908) (lf 137452107366420) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97316510998665) (lf 6420241643651337650206) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 141296371138568) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 7748272099076415275020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245789) (lf 1107996566926999574) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 9372062974519473537064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 141303619682324) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1126008767889588236) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 1126008769500200996) (lf 3522847) (lf 3522847))) (node (node (lf 127005875314855) (lf 9371873826633658515502) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 1157560355305472038) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551554600) (lf 1126007668512161806) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473761) (lf 9003056054142271029322) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 882795696314450053) (lf 3244399) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168335525) (lf 9298077846437966217268) (lf 101716168335525) (lf 101716168335525)) (node (lf 181425459019851) (lf 1157540566511796298) (lf 181425459019851) (lf 181425459019851)) (node (lf 8523751503) (lf 1126035156303265806) (lf 8523751503) (lf 8523751503))) (node (node (lf 6346382602072256233604) (lf 7527172385566955733016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 8855419052257054507084) (lf 11879702697) (lf 11879702697)) (node (lf 12470512453668972429395) (lf 7231862342004387381256) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140204310192311) (lf 137455328985108) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5838675991) (lf 9150666011339979096094) (lf 5838675991) (lf 5838675991)) (node (lf 16845856923) (lf 1157515273583230988) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 882782497342144524) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 7748380193164053757978) (lf 1056881) (lf 1056881))) (node (node (lf 105014032031887) (lf 8043699245025388494892) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 1157515274522755098) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 1044913185855012878) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 9002956955159259398182) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 9150512902146787754038) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241755211) (lf 630578716099051528) (lf 6241755211) (lf 6241755211)) (node (lf 7986913395) (lf 909811792090447892) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365063) (lf 6862900449926877265948) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 9298276019115222040654) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 7453376393276635529224) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955257345633878072) (lf 945846087204503574) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 7379517376979811090472) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 738678859104550926) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 9076491715581447454732) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178761) (lf 7748542322750639390746) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 9298140892434703007788) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167279687) (lf 747687706754334756) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892581) (lf 6125012664882062114830) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 9076707919149887209540) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7379454317793767399558) (lf 7895891089861657165840) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 9372080998813587701818) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 9002650693891923230728) (lf 5302214727) (lf 5302214727)) (node (lf 13724918087124272185396) (lf 909818389160312852) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7600842271574581174406) (lf 7527172387765978988572) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11437260579666835849238) (lf 9372081016405773746266) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 47834326425623) (lf 1126027459319103496) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578791643) (lf 1044942872669356054) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102815008776331) (lf 8855364989270316662824) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 141297579147284) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1125991175703281676) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 9076545771971115532324) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682362613892) (lf 9298059828740921819182) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453701) (lf 141304022728740) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 7305658328797149446158) (lf 15638257831) (lf 15638257831)) (node (lf 3277139) (lf 8560235114981610897478) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1207006484530167821) (lf 9372026932528314974224) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 855780697969049742) (lf 9150666034429723279432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 882780298318888968) (lf 5436465169) (lf 5436465169)) (node (lf 66528440377399) (lf 1098987168514752532) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 792721505079361672) (lf 8855211861385427648542) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416639129) (lf 1157516372826439688) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101254) (lf 1125977981563551756) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153060609606975676) (lf 1108000964973576214) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506572230797) (lf 8043564137036567134252) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 88521021014038) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 1126010966912876556) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 1126034058268016676) (lf 3309861) (lf 3309861))) (node (node (lf 819750800968704134) (lf 8855401021365870575662) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 110514274869385) (lf 891820487016497220) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 9002902898769591320590) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162467) (lf 1126034060818153546) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 1138821) (lf 3342691) (lf 9076897078030818508882) (lf 1138821)) (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1157540566109143108) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 9002920913168100835342) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112711552835723) (lf 9371648634557661675544) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465350049934) (lf 9372081006510169096264) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436416017) (lf 1098953083653898248) (lf 5436416017) (lf 5436416017)) (node (lf 69826975260727) (lf 1098989367538040852) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 679959) (lf 9297942726354516951070) (lf 679959) (lf 679959)) (node (lf 16711622825) (lf 1157552656710696968) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 882782497342128140) (lf 5973385241) (lf 5973385241)) (node (lf 8523800639) (lf 137455328985110) (lf 8523800639) (lf 8523800639))) (node (node (lf 8117414157133615939724) (lf 7822230229749414133804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 141300532297750) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 1126027459587538956) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 8560172046994641551398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 9150666023434607001652) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410282221707) (lf 1157552661676752978) (lf 120410282221707) (lf 120410282221707)) (node (lf 201219084517422) (lf 108856348950548) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 7527046286980976582788) (lf 9371864807339775852568) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 9298276018015710412876) (lf 16174686381) (lf 16174686381)) (node (lf 119861130453186) (lf 7748380183268449107976) (lf 119861130453186) (lf 119861130453186)) (node (lf 1117028512710705334) (lf 891797393312530454) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1253401) (lf 7527046293573482151976) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 1157533965281181708) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 1098955282677153804) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 7305793443383040573466) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609742) (lf 7896134299634698403884) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907840311429) (lf 1157533966220705818) (lf 125907840311429) (lf 125907840311429)) (node (lf 729121) (lf 738668406630432782) (lf 729121) (lf 729121)) (node (lf 3506491) (lf 1126034058402234406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 19998916652) (lf 9150666024534118629430) (lf 19998916652) (lf 19998916652)) (node (lf 121509793849541) (lf 8559919828922833928200) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306159701) (lf 137449288450068) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 96217938911371) (lf 7527046286976412385308) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 9372026969911710318676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 1126008767621152776) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 882796790993436694) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 8855274917277769089064) (lf 6107144219) (lf 6107144219)) (node (lf 4228309039) (lf 1157532865903755278) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 7453223273088327909388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 9003056027753991962650) (lf 3244301) (lf 3244301))) (node (node (lf 160532187676709) (lf 9372080991117006307372) (lf 160532187676709) (lf 160532187676709)) (node (lf 127008023060679) (lf 1157536165915082788) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 9002704740385986658318) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 1126015368717549636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403045515) (lf 8855193839290336739344) (lf 10403045515) (lf 10403045515)) (node (lf 103365704188044) (lf 9371864833728054919240) (lf 103365704188044) (lf 103365704188044)) (node (lf 5302181903) (lf 738665108095533064) (lf 5302181903) (lf 5302181903)) (node (lf 139104664330421) (lf 137450093854740) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82208726765350394861289480) (lf 9298077833243826683932) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16577388711) (lf 141300398063649) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151126) (lf 639588114377064460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663447738) (lf 945864778902454294) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 981886983952629915) (lf 9371909852132142661672) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 141298384551956) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 9076680866765797359628) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 9002893903664964468772) (lf 3391773) (lf 3391773))) (node (node (lf 161631296618535) (lf 9298077843139431333934) (lf 161631296618535) (lf 161631296618535)) (node (lf 57730333745223) (lf 945847189870624806) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1125991175837499406) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 9076897071433748742214) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 106661890015364) (lf 3309929) (lf 1126034062831419496) (lf 106661890015364)) (node (lf 57727649128485) (lf 9298276001523035996206) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874296258696) (lf 141304022990916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389533741) (lf 9076743918260092289038) (lf 8389533741) (lf 8389533741))) (node (node (lf 95118293082253) (lf 7895981166252251250712) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703087) (lf 9298086866831360507980) (lf 7583703087) (lf 7583703087)) (node (lf 63227757764691) (lf 7231817306008113594376) (lf 63227757764691) (lf 63227757764691)) (node (lf 13798732086666477846582) (lf 1098993765584617492) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 5704491029) (lf 9371846796239801221150) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371881811994) (lf 639588115115261964) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384981) (lf 1044912086343385100) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118619838) (lf 7305649328194964455450) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 52228882915343) (lf 9371765739143089799212) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 127554154201110) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 693632409685622798) (lf 14967070935) (lf 14967070935)) (node (lf 3506473) (lf 7748524314949199642662) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541666230281) (lf 3277175) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 8855337975369133785142) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634004080183119200394) (lf 1157559260223012968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 925801) (lf 134148203397140) (lf 925801) (lf 925801))) (node (node (lf 43433863553039) (lf 9150666008041444212760) (lf 43433863553039) (lf 43433863553039)) (node (lf 8855234388183685070992) (lf 8855401038958056620110) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135158293) (lf 7305793433487435923464) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393817) (lf 1098962979258581014) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107210760) (lf 7379481348182792060968) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 1157552656979132428) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287955625000986) (lf 6125012663782550487052) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3350935) (lf 9076680874462378754074) (lf 3350935) (lf 3350935))) (node (node (lf 270361) (lf 9371873825534146887724) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 1157559254988521498) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 909805195020648462) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 3473791) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 8855355991966666555450) (lf 3020201997) (lf 3020201997)) (node (lf 120960038027460) (lf 639585915353808904) (lf 120960038027460) (lf 120960038027460)) (node (lf 64329148440629) (lf 909817289648668692) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 113810124955783) (lf 9371720694350722990108) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443220149) (lf 9372026971011221946454) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269854716100) (lf 9076707886164538376200) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302006923448) (lf 1044926379994693654) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738740763) (lf 7822320299542938452008) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 1157552657113350158) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 7231871351402665394188) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244303) (lf 1126034057596928026) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 7600896323561772761134) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151111) (lf 1044925280483049505) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445)) (node (lf 3490121) (lf 1126034060415500356) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155085) (lf 7600842263873569800208) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 9371873840927309676616) (lf 3154436111) (lf 3154436111)) (node (lf 122609439662223) (lf 945830694041583624) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135043461982617780) (lf 1044942872669356052) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 79724190736521) (lf 9298239962830412316700) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 17249026081) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 7231763265011608305676) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 945866977925742614) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 9298239969427482083368) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 115459526115348) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 8560181039900245147660) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8560181053094384680996) (lf 3522845) (lf 3522845))) (node (node (lf 96218610196615) (lf 8855364992568851546158) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745161) (lf 1157559255793827878) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 8560172033800502018062) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 9002956974950468698186) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 7527172400960118521908) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360290627659) (lf 1157559257941311558) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 200119438671916) (lf 1126027459721756686) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 112710479093893) (lf 7600842268271616311320) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703081) (lf 9371900864724097204300) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 9002704737087451774984) (lf 6107619411) (lf 6107619411)) (node (lf 136905775440055) (lf 1108013059601661972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 46732801155093) (lf 8855364983772758523934) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325083) (lf 1157509776025010188) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 693631310174011404) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 1125990077131161626) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798358) (lf 9150485875051465343020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 16778534934) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 891790796242714638) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 8560199068592405823526) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989885655154697) (lf 3449251) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 128104984289417) (lf 9298077847537477845046) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436448843) (lf 141304023384180) (lf 5436448843) (lf 5436448843)) (node (lf 17181843688) (lf 747682203089190932) (lf 17181843688) (lf 17181843688))) (node (node (lf 1216014783430770703) (lf 9372080980121890029592) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1491124) (lf 9150666037728258162766) (lf 1491124) (lf 1491124)) (node (lf 102762974726248130400632852) (lf 9002893888271801679880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943288) (lf 882795691481792534) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118759605141657) (lf 9150368779262130241576) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058221) (lf 141296773791758) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 7748326142271943819276) (lf 138003542139083) (lf 138003542139083)) (node (lf 3514795) (lf 9002902905366661087258) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 8855401020266358947884) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 141304022646810) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 1107963581577740302) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 7748542345840383574084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 1117010368419266646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094009381) (lf 9298086856935755857978) (lf 4094009381) (lf 4094009381)) (node (lf 120960037978252) (lf 7453124191697502322696) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727329169461) (lf 137449959620628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600770206283894702214) (lf 7527082315773431414812) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424767508519) (lf 9150666044325327929434) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 9076743914961557405704) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067163867) (lf 891820483057057814) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 102814874558603) (lf 8855355982071061905448) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 10804707348) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 8560036924712169029644) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 7453232293481722200100) (lf 3440913) (lf 3440913))) (node (node (lf 810742502202318980) (lf 7600959373956556062766) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 1157559255659610148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099005867796758692) (lf 9076536752677232869390) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3244363) (lf 9002920943954426413126) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42334217805837) (lf 9371864802941729341456) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154436111) (lf 9150548940839411433544) (lf 3154436111) (lf 3154436111)) (node (lf 122059683872910) (lf 693629111150755848) (lf 122059683872910) (lf 122059683872910)) (node (lf 2023543) (lf 909835981346619412) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 6862963501421172195358) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639513) (lf 141296371154952) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962176198) (lf 8559928838321111941132) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067245757) (lf 137452510068758) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 9372080988917983051816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 141303753916436) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 8560199054298754662412) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 8560235096289913225252) (lf 3178789) (lf 3178789))) (node (node (lf 127004935774343) (lf 8855392014166615818286) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485861384) (lf 141304022745126) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361843598065704) (lf 7453376396575170412558) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490145) (lf 9076843030437243453514) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 9371864822732938641460) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 1157552661139882058) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751471) (lf 84664140349460) (lf 8523751471) (lf 8523751471))) (node (node (lf 7526974222789667537028) (lf 7896107267041817853976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 9298140910026889052236) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 8560027915313891016712) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805189939383) (lf 137455463219220) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650343447) (lf 9298239963929923944478) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 1157516373094875148) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 891789696731103244) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 8560036932408750424090) (lf 2105599) (lf 2105599))) (node (node (lf 122606218076303) (lf 8855355984270085161004) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 1157516374034399258) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 1098956382188765198) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 9076743931454231822374) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 9371900852629469298742) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5167996941) (lf 5682227753418909384712) (lf 5167996941) (lf 5167996941)) (node (lf 7852679251) (lf 945840589646282772) (lf 7852679251) (lf 7852679251))) (node (node (lf 96216999387271) (lf 8043492070646436053020) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 9372062995410194464846) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 7748524298456525225992) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554793) (lf 1044925280483049494) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080612379) (lf 8855256902879259574312) (lf 2080612379) (lf 2080612379)) (node (lf 16980091053) (lf 1157515273717448718) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 1125984578633416716) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 8560235090792355086362) (lf 3211529) (lf 3211529))) (node (node (lf 1315079681447624741) (lf 9150666019036560490540) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 1157516374705487908) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925349) (lf 7231817309306648477710) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 1126010970670972996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7379454317793767399556) (lf 9371630615761105649680) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 7896125307828606435400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 9076437670186895654920) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781667380) (lf 945847186716147732) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7600842271574514024582) (lf 7822338307344378200092) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639143) (lf 9298276037806919712880) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003799) (lf 9076897037348888281096) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578791611) (lf 1098986069003108374) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 120409073901723) (lf 9150512894450206359592) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 90162369667092) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 7305793435686459179020) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1125991177313894436) (lf 3408153) (lf 3408153))) (node (node (lf 1026919682631049348) (lf 9371846805035894243374) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 1157532867514368038) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 7748380186566983991310) (lf 16577781959) (lf 16577781959)) (node (lf 3293523) (lf 1126015368851767366) (lf 3293523) (lf 3293523)))) (node (node (node (lf 95117487743115) (lf 9298275985030361579536) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465417232550) (lf 9298239987019668127816) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436448841) (lf 891787497707847688) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 1107994367903711252) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 188437) (lf 9297933719155262193694) (lf 188437) (lf 188437)) (node (lf 16711622839) (lf 1157532865501102088) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951430) (lf 76967290503180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606779068) (lf 137453047005206) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730843) (lf 8855220876281263800364) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105505) (lf 141297579147286) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 8560235083095773691916) (lf 6376087631) (lf 6376087631)) (node (lf 3326245) (lf 1126035157779660836) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981531660455) (lf 9150548926545760272430) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107668906183) (lf 1157533969039278148) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063144) (lf 9076689875064563744782) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195235) (lf 1126035160329797706) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 1597573) (lf 3178857) (lf 1126034061355024466) (lf 1597573)) (node (lf 22542605918217) (lf 9150666020136072118318) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 1157552660737228868) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846250187) (lf 1126010967047094286) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 9371657641756916432920) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719405) (lf 8043708269816829296716) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 1107960283042856968) (lf 7583965201) (lf 7583965201)) (node (lf 65428660084791) (lf 1107996566926999572) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 679963) (lf 9371729702649489375262) (lf 679963) (lf 679963)) (node (lf 16711622809) (lf 1157559253780561928) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 891789696731086860) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 137455463219222) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 990895282853224588) (lf 8855247897879028072492) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728707) (lf 141300800765974) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 1126034056657403916) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 9002893904764476096550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 9298239976024551850036) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 1157559258746617938) (lf 120410416439435) (lf 120410416439435)) (node (lf 201218144714798) (lf 111055640641556) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 1171471) (lf 7896134288639582126104) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 9372062994310682837068) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 1144050110474928310) (lf 909811792090447894) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 13745439023113) (lf 7895981175048344272936) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 1157536164304470028) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 1107962482066112524) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 7748515301152875118618) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 8855364991469339918380) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 1157536165243994138) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 747675606019391502) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 1126035157913878566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 19998916654) (lf 9372026953419035902006) (lf 19998916654) (lf 19998916654)) (node (lf 112713566560397) (lf 9076428662987640897544) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528306159669) (lf 747687700647411732) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113810124955787) (lf 7895981168451274506268) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9372081013107238862932) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406084) (lf 7748542312855034740744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360920) (lf 891803990382395414) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738724379) (lf 9150422822457658785832) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 1157533965415399438) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 7748371178268217606156) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293453) (lf 9076843004048964386842) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 7600878309163263246382) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 945846087204503585) (lf 118210990497927) (lf 118210990497927)) (node (lf 128658297356482) (lf 9076491716680959082510) (lf 128658297356482) (lf 128658297356482)) (node (lf 3293511) (lf 9003056050843736145988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624270987) (lf 7527046280379342618640) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 8855365006862502707272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 747672307484491784) (lf 122609439695047) (lf 122609439695047)) (node (lf 134705544077493) (lf 891820483057057812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 82209907429036952849072140) (lf 9371864809538799108124) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 141300800765985) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 5682236762817187397644) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 1044943972181000214) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983818403978) (lf 8855419032465845207080) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 141300398063636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1126007668377944076) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 9076680879959936892964) (lf 3440925) (lf 3440925))) (node (node (lf 161631833489447) (lf 9371864819434403758126) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259986953) (lf 1157540564095877158) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 7305793436785970806798) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539287) (lf 1126034060549718086) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 9463472261) (lf 3342697) (lf 1126035162343063656) (lf 9463472261)) (node (lf 57728185999397) (lf 9372062977818008420398) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296242312) (lf 1157536168196784198) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7583932461) (lf 1126015365093670926) (lf 7583932461) (lf 7583932461))) (node (node (lf 112710479126669) (lf 8855211858086892765208) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703017) (lf 9371873843126332932172) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 13798705064518622036022) (lf 1108000964973576212) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 5704687637) (lf 8855355976573503766558) (lf 5704687637) (lf 5704687637)) (node (lf 12685107355) (lf 1157503178955145228) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 1098955282677137420) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118423230) (lf 7748371185964799000602) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 34636696838159) (lf 7527109346167288709164) (lf 34636696838159) (lf 34636696838159)) (node (lf 178125984563269) (lf 141302814277654) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 738668406630416398) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 8560181054193896308774) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 9150485880549023481910) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058123378647646346) (lf 1157560359734657128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 925777) (lf 135247849242644) (lf 925777) (lf 925777))) (node (node (lf 43433863667727) (lf 9298239960631389061144) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550856885) (lf 9150548944137946316878) (lf 12550856885) (lf 12550856885)) (node (lf 64327672045637) (lf 7453367386077380771848) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295513) (lf 1107970178647539734) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252200188107194376) (lf 7600842277067709333544) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 1157559254048997388) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 7231817308207136849932) (lf 121510733439179) (lf 121510733439179)) (node (lf 3416479) (lf 1126007669317468186) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 7896161321232462676012) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 1107970178647597082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810649) (lf 945833992576483342) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 9002902928456405270596) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 368677) (lf 9298077849736501100602) (lf 368677) (lf 368677)) (node (lf 990904631520952460) (lf 6051171642093026263048) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867093) (lf 945846087204503572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198697607) (lf 7600842270470639566876) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154597) (lf 9298276023513268551766) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 1126010966644441096) (lf 1761367) (lf 1761367)) (node (lf 9445854496202495295672) (lf 1098969576328445974) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6107389979) (lf 8043681228427855724584) (lf 6107389979) (lf 6107389979)) (node (lf 8523341855) (lf 1157559254183215118) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 7305658327697637818380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 1126035157108572186) (lf 3293455) (lf 3293455))) (node (node (lf 125905424130181) (lf 8855274920576303972398) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 1157552658589745188) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845)) (node (lf 3539273) (lf 1126035159927144516) (lf 3539273) (lf 3539273)))) (node (node (node (lf 24740957921293) (lf 8855220860888101011472) (lf 24740957921293) (lf 24740957921293)) (node (lf 385063) (lf 8855392028460266979400) (lf 385063) (lf 385063)) (node (lf 122059683872966) (lf 1044909887320129544) (lf 122059683872966) (lf 122059683872966)) (node (lf 1117027413064843444) (lf 1098986069003108372) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 97316511015053) (lf 9372026939125384740892) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 1157502079175065608) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 7305550241306580729868) (lf 135804653068499) (lf 135804653068499)) (node (lf 8389566525) (lf 1044946171204288534) (lf 8389566525) (lf 8389566525))) (node (node (lf 33537051025421) (lf 9372026945722454507560) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 141301337702420) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 9002902897670079692812) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 9002902910864219226148) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 9150512897748741242926) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 1107976775717404705) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361844068098120) (lf 9002893891570336563214) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408225) (lf 9076743951245441122378) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 7822338320538517733428) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181424653697099) (lf 1157560357452955718) (lf 181424653697099) (lf 181424653697099)) (node (lf 200118633070636) (lf 9076897040647423164430) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 112711552835717) (lf 7527082313574408159256) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 8855401037858544992332) (lf 7583703057) (lf 7583703057)) (node (lf 7718232147) (lf 9076491713382424199176) (lf 7718232147) (lf 7718232147)) (node (lf 136905775308983) (lf 137454523580436) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 9371873817837565493278) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845889723) (lf 738667307118895116) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 738667307118805004) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 7231871359099246788634) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798350) (lf 9371846803936382615596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907840344261) (lf 17249026070) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 909805195020632078) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 1126010968657707046) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188989886728896521) (lf 3473785) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 6789194545579406164104) (lf 9371864823832450269238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996997) (lf 141304023400566) (lf 5167996997) (lf 5167996997)) (node (lf 140753663492272) (lf 882790193923571732) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 96216999387275) (lf 6346391615862070296604) (lf 96216999387275) (lf 96216999387275)) (node (lf 1523892) (lf 9298239990318203011150) (lf 1523892) (lf 1523892)) (node (lf 102762974726248130400518164) (lf 9076680864566774104072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 891802890870751254) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320454280) (lf 9297942731852075089960) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 141296773808142) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139035) (lf 8559982881516640485388) (lf 138003542139035) (lf 138003542139035)) (node (lf 3547567) (lf 9076689881661633511450) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 9371909854331165917228) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 747687700647411745) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1153043565163249824) (lf 137448483110926) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3178821) (lf 8560199085085080240196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454313395251101828) (lf 1144046259834699888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020201997) (lf 9150666026733141884986) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 7748272096877392019464) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681428) (lf 882796790993436692) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7600842263877932630150) (lf 9371765730346996776988) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65425170161703) (lf 9298239996915272777818) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470487) (lf 1126015364691017736) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067163835) (lf 909834881834975254) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 120407060603019) (lf 9298077839840896450600) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 17247158292) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 9002758782482003574796) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 7748380198661611896868) (lf 3457297) (lf 3457297))) (node (node (lf 1026919682631073957) (lf 8855337970971087274030) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489704943750) (lf 1157560355171254308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 1125990076325855246) (lf 16577798375) (lf 16577798375)) (node (lf 3293515) (lf 9076707920249398837318) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1206988891270283277) (lf 8855364976076177129488) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 97318524477583) (lf 9371909869724328706120) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059683840142) (lf 738665108095549448) (lf 122059683840142) (lf 122059683840142)) (node (lf 69827109511283) (lf 945864778902454292) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 792721505079378060) (lf 7527046288075924013086) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416639157) (lf 747672307484598280) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101266) (lf 9002650696090946486284) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104664395965) (lf 1044950569250865174) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736230924) (lf 7527055302971760164908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 16778534932) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 9002920912068589207564) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 9003056033251550101540) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 9150539919346505515054) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 891820483057057825) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 7748524301755060109326) (lf 128108608430249) (lf 128108608430249)) (node (lf 3514795) (lf 1126027463748288586) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 8855364995867386429492) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206509478091) (lf 1157559258209747018) (lf 129206509478091) (lf 129206509478091)) (node (lf 7583948847) (lf 90162369576980) (lf 7583948847) (lf 7583948847))) (node (node (lf 7527046280383705464964) (lf 7822338305145354944536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 9150666036628746534988) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739748034) (lf 1125990075923202056) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050661371723990) (lf 738675003700232214) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 47830836387863) (lf 9372026940224896368670) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 882782497342234636) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 909804095509020684) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 9002758790178584969242) (lf 2105597) (lf 2105597))) (node (node (lf 855771900802187406) (lf 9150503889449974857772) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907571875973) (lf 882790193923629082) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587295) (lf 1107963581577723918) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 1126015366704283686) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959808045) (lf 8855401025763917086774) (lf 3959808045) (lf 3959808045)) (node (lf 5436448837) (lf 6051162634893771505672) (lf 5436448837) (lf 5436448837)) (node (lf 7986896979) (lf 1044919782924828692) (lf 7986896979) (lf 7986896979))) (node (node (lf 113809185431687) (lf 9371657643955939688476) (lf 113809185431687) (lf 113809185431687)) (node (lf 11363464596172608667668) (lf 9372081009808703979598) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 134705007206611) (lf 8560181037701221892104) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554777) (lf 1098968476816801814) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 32437673631771) (lf 9150404808059149271080) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 747686058359308302) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 6125057699778824273932) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293449) (lf 9002956948562189631514) (lf 3293449) (lf 3293449))) (node (node (lf 1315079681447624741) (lf 9298239971626505338924) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 882795697723179044) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 7305604285601620901902) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 8560235113882099269700) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 6346382602065745772560) (lf 9597722763) (lf 9597722763)) (node (lf 103365905588388) (lf 8855355999663247949896) (lf 103365905588388) (lf 103365905588388)) (node (lf 6375989323) (lf 1125977981295116296) (lf 6375989323) (lf 6375989323)) (node (lf 136905641074869) (lf 1044926379994693652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187857) (lf 7896125283639350624284) (lf 1187857) (lf 1187857)) (node (lf 16577405111) (lf 9372063014101892137072) (lf 16577405111) (lf 16577405111)) (node (lf 52232641372183) (lf 1126034056388968456) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204578660539) (lf 1107993268392067094) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073868939) (lf 8855392010868080934952) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819226783) (lf 90170758299668) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 7453367388276404027404) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 7600977388355065577518) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1157533967026012198) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8560036925811680657422) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 9003056051943247773766) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112709673787531) (lf 9372080975723843518480) (lf 112709673787531) (lf 112709673787531)) (node (lf 96768768655502) (lf 9372026963314640552008) (lf 96768768655502) (lf 96768768655502)) (node (lf 7583965261) (lf 909801896485765128) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 137452241600532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 221205) (lf 9371720695450234617886) (lf 221205) (lf 221205)) (node (lf 12416622761) (lf 1157533965012746248) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 693631310173995020) (lf 1777753) (lf 1777753)) (node (lf 1153060609204125884) (lf 1108013059601661974) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 846764701413228684) (lf 9297942734051098345516) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 141298250317846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 9002956940865608237068) (lf 8523604059) (lf 8523604059)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583082487942) (lf 9371909855430677545006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 1157536168062566468) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 1126008768023805966) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3228003) (lf 9003056058540317540434) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 1138823) (lf 3211625) (lf 1126035160866668626) (lf 1138823)) (node (lf 57727112241189) (lf 9298239972726016966702) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 1157559257807093828) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16779141322) (lf 8560235084195285319694) (lf 16779141322) (lf 16779141322))) (node (node (lf 95117487743109) (lf 7895963151853741735960) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719401) (lf 8855365009061525962828) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 137448080457736) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 137452510068756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946361877) (lf 9371765731446508404766) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 1157560353292206088) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 909804095509004300) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 6125057707475405668378) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1302559) (lf 7527091331768779194412) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 115459526115350) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1126035156169048076) (lf 6375989279) (lf 6375989279)) (node (lf 3424553) (lf 9076680881059448520742) (lf 3424553) (lf 3424553)))) (node (node (node (lf 891803995215036551) (lf 3211639) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 128104447402121) (lf 9372026952319524274228) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 1157560358258262098) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 201219084238894) (lf 115454224023572) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 25840603766799) (lf 9298086838244058185752) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 9372081008709192351820) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 9002758780282980319240) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 945840589646282774) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 8855211866882985787432) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 945844441829752844) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 137448348893196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 8560172040397571784730) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 9150512896649229615148) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 1157540563290570778) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 882783596853772302) (lf 1827037) (lf 1827037)) (node (lf 3375425) (lf 7453376426261984362564) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1125976881783472136) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329415253) (lf 882795691481792532) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 113811198697611) (lf 8855211860285916020764) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187381) (lf 9150666042126304673878) (lf 16443187381) (lf 16443187381)) (node (lf 990910679573217476) (lf 8560199052099731406856) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854497302812360888) (lf 909818389160312854) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959676955) (lf 7527172394363048755240) (lf 3959676955) (lf 3959676955)) (node (lf 8523341879) (lf 1157536164438687758) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 8560027917512914272268) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326221) (lf 1126027460527063066) (lf 3326221) (lf 3326221))) (node (node (lf 125905692598437) (lf 7896026214343152943150) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 945846090358997028) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 1125984578767634446) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 9076843027138708570180) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624369291) (lf 8855211853688846254096) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 9150512912042392404040) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 882780298318872584) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982748884) (lf 909834881834975252) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907429036952849072136) (lf 9371927859933582409756) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 141303619682337) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 6051171644292049518604) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045110511911098) (lf 1107994367903711254) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 981886983952621706) (lf 9150566937645734903848) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 141300532297748) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 7453376395475658784780) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 1126007669988556836) (lf 3473693) (lf 3473693))) (node (node (lf 161631833538599) (lf 7896134300734210031662) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259970569) (lf 1157552658723962918) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 7453367389375915655182) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359067) (lf 1126035160061362246) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 11074084997) (lf 3178861) (lf 1126035163148370036) (lf 11074084997)) (node (lf 57727112224777) (lf 9372080992216517935150) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1157540566243360838) (lf 1663051) (lf 1663051)) (node (lf 8389238829) (lf 9003056021156922195982) (lf 8389238829) (lf 8389238829))) (node (node (lf 112711552868493) (lf 9297933715856727310360) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 8855392030659290234956) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 7748326140072920563720) (lf 7718215763) (lf 7718215763)) (node (lf 13798732086116386258998) (lf 137453047005204) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 29139004497941) (lf 9298077834343338311710) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845873339) (lf 141296639574028) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 1107962482066096140) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708849987774) (lf 8560027925209495666714) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 52228882882575) (lf 7527172396562072010796) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 141303619682326) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 747675606019375118) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 9002902911963730853926) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 9371846809433940754486) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634058124478159274122) (lf 141304023285864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 925745) (lf 16777396244) (lf 925745) (lf 925745))) (node (node (lf 1215997190170869775) (lf 9372026936926361485336) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12483739828) (lf 9298122896727891165262) (lf 12483739828) (lf 12483739828)) (node (lf 51132995510293) (lf 7748515291257270468616) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 137449288450070) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101165808427144) (lf 7895990182247599030312) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107357) (lf 1157560353560641548) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 7305604284502109274124) (lf 138003542139091) (lf 138003542139091)) (node (lf 3449251) (lf 7748524308352129875994) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 8855392013067104190508) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1107970179386490906) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1044913185855029262) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 9076689904751377694788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261243017) (lf 1144021519950659638) (lf 110512261243017) (lf 110512261243017)) (node (lf 499757) (lf 7896134307331279798330) (lf 499757) (lf 499757)) (node (lf 112713499443340) (lf 7231763262812585050120) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727597867061) (lf 1044925280483049492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 8855220867485170778140) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 9372062999808240975958) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254355) (lf 8560235080896750436360) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204713140459) (lf 1107976775717404694) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 102815008792731) (lf 8855337967672552390696) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 1157560353694859278) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 7453232280287582666764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 7231871364596804927524) (lf 3326223) (lf 3326223))) (node (node (lf 99517413499013) (lf 9297996778346138517550) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 1098968476816801825) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 7748371179367729233934) (lf 16443547813) (lf 16443547813)) (node (lf 3162443) (lf 7748542346939895201862) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42333143965709) (lf 9371765723749927010320) (lf 42333143965709) (lf 42333143965709)) (node (lf 516143) (lf 9150539933640156676168) (lf 516143) (lf 516143)) (node (lf 999912930287337614) (lf 1098953083653881864) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041811574325428) (lf 1107993268392067092) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 97316511015049) (lf 9372080982320913285148) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639541) (lf 1157503178686709768) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 7453124193896525578252) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824769596) (lf 1098989367538040854) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51129237020685) (lf 9298275998224501112872) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548473) (lf 141302814277652) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 9076689873965052117004) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 9076689887159191650340) (lf 3490079) (lf 3490079))) (node (node (lf 100616656707719) (lf 9298086850338686091310) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 1107976776456257574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098088) (lf 9076680867865308987406) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440993) (lf 1126015369120202826) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 8855355988668131672116) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459003467) (lf 141304023007302) (lf 181425459003467) (lf 181425459003467)) (node (lf 200119438377004) (lf 1126034056791621646) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 112711552966797) (lf 9371765728147973521432) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9298122895628379537484) (lf 11879702701) (lf 11879702701)) (node (lf 7718264915) (lf 1125984578364981256) (lf 7718264915) (lf 7718264915)) (node (lf 140204310323415) (lf 1108019656671526932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080579607) (lf 9371900839435329765406) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610971) (lf 738678858970333196) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 747674506507763724) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 7305658335394219212826) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550765582) (lf 7600977387255553949740) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 112713432342661) (lf 738675003700289562) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 945833992576466958) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 8560235097389424853030) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188989886728962057) (lf 3506553) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560118009301034123428) (lf 7896134305132256542774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 630578715964833800) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181843632) (lf 891797393312530452) (lf 17181843632) (lf 17181843632))) (node (node (lf 113809185431691) (lf 6420178592157042720796) (lf 113809185431691) (lf 113809185431691)) (node (lf 1523894) (lf 9372026966613175435342) (lf 1523894) (lf 1523894)) (node (lf 119311307530437) (lf 1126007668109508616) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445145505848) (lf 909817289648668694) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320454280) (lf 9371729708147047514152) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 1157509776159227918) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 9002704739286475030540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 1126008768829112346) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 747687708901818404) (lf 179225630408775) (lf 179225630408775)) (node (lf 2900082) (lf 6051225688587089690638) (lf 2900082) (lf 2900082)) (node (lf 3195205) (lf 9002920942854914785348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454317793297612932) (lf 1144052856904466556) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 9372026955618059157562) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8559928836122088685576) (lf 5436465227) (lf 5436465227)) (node (lf 13724936103172250681396) (lf 891803990382395412) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842271574581174410) (lf 8043618171436002656284) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65424633159703) (lf 9372026973210245202010) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 9003056017858387312648) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 945863679390810134) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073885339) (lf 9371864816135868874792) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 88521021014036) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 9076545758776975998988) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 8560036937906308562980) (lf 3490065) (lf 3490065))) (node (node (lf 1026915284316102788) (lf 9150485876150976970798) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 137449960644644) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7231871352502177021966) (lf 15638257863) (lf 15638257863)) (node (lf 3342667) (lf 1126010970805190726) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1207006484530069517) (lf 9298239956233342550032) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 105015105872015) (lf 8855419050058031251528) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 747672307484508168) (lf 7583965263) (lf 7583965263)) (node (lf 66528440377431) (lf 1044943972181000212) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 792721505079378056) (lf 8043555122140730982430) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416639145) (lf 747672313591545864) (lf 12416639145) (lf 12416639145)) (node (lf 1108004270019068102) (lf 9076437672385918910476) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975708) (lf 1098993765584617494) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 103914386186381) (lf 7600842279266732589100) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 17249026068) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 9076707888363561631756) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 1126027461198151716) (lf 3227941) (lf 3227941))) (node (node (lf 127005875364007) (lf 9298113871936450363438) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 891820489163980868) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 8560181040999756775438) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539297) (lf 9076897073632771997770) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 8855392017465150701620) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455051) (lf 1157560357721391178) (lf 113813212455051) (lf 113813212455051)) (node (lf 8523472943) (lf 91262015422484) (lf 8523472943) (lf 8523472943))) (node (node (lf 7527046286980976582794) (lf 8855355973274968883224) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686313) (lf 9298239989218691383372) (lf 11879686313) (lf 11879686313)) (node (lf 117661972979906) (lf 7231871349203642138632) (lf 117661972979906) (lf 117661972979906)) (node (lf 1144050661371723958) (lf 747682203089190934) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 47832447000599) (lf 9372080983420424912926) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 882794047046451212) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 945832893064855564) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105593) (lf 9076545766473557393434) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609754) (lf 9298077842039919706156) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377247941) (lf 882790198017556506) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 137448483094542) (lf 778329) (lf 778329)) (node (lf 3359035) (lf 9003056034351061729318) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 163831125229612) (lf 9298122883533751631926) (lf 163831125229612) (lf 163831125229612)) (node (lf 6241755205) (lf 7305541231908302716936) (lf 6241755205) (lf 6241755205)) (node (lf 2007157) (lf 1098962979258581012) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 6346436651858344083484) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 9150666041026793046100) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319301) (lf 9002902895471056437256) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456473) (lf 1107975676205760534) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50029859676187) (lf 9371765736944066543656) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 1157516373229092878) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 7231862344203410636812) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326217) (lf 9076743924857162055706) (lf 3326217) (lf 3326217))) (node (node (lf 160531650773029) (lf 9372026947921477763116) (lf 160531650773029) (lf 160531650773029)) (node (lf 127007486189767) (lf 1157532867380150308) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 7748326143371455447054) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10403029131) (lf 9371648630159615164432) (lf 10403029131) (lf 10403029131)) (node (lf 96768634421388) (lf 9150503904843137646664) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302214671) (lf 74768267247624) (lf 5302214671) (lf 5302214671)) (node (lf 139104664461525) (lf 1098969576328445972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9346855575561) (lf 8043699236229295472668) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292327) (lf 9372081028500401651824) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907479) (lf 1126035155900612616) (lf 65427317907479) (lf 65427317907479)) (node (lf 138004481663163) (lf 137452107366422) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 837756402579759242) (lf 8855401018067335692328) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325167) (lf 141298250317844) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 7748515293456293724172) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 7748515306650433257508) (lf 3473689) (lf 3473689))) (node (node (lf 30239724216359) (lf 7896125293534955274286) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1157536166049300518) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9002758783581515202574) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 9076843028238220197958) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95118293049483) (lf 6346382606463792283672) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465417232526) (lf 9298276015816687157320) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448785) (lf 945830694041600008) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 945866977925742612) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679957) (lf 7600842271570151194654) (lf 679957) (lf 679957)) (node (lf 12416622745) (lf 1157536164036034568) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 738667307118788620) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 137454523580438) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489084556) (lf 9371729710346070769708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 141298384551958) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 9076743917160580661260) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 7453367402570055188518) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981128999046) (lf 8855419035764380090414) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906181) (lf 945863679390810145) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 7748542316153569624078) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260771) (lf 9076843034835289964626) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p44451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8438f85f90bf60f5c10183b703c642063e287eb0f0541fe1eb83dd07ca30245838011075140ce008800aa0530e141ee83e518122e8458350158e421c7c2f485eb14852e9e2f485eb158d2e860089058973341fc2db49f390521f4a394c71d0e3640a437090290e3a1c6c3948ba7219a433c4f986e28ef71cac3bd49f3860e27cc0ee901506da0de413d872106ee2e642e385cf184608dc5e4862b040e24c25ccc1dd202a09143c887250efe1c7c38d903321021a7a4f9c1dd06da0de413d83070b5e16ac2a587210b62431c2628b990b9609b40828bab17422ea4253862b13e540961689024973307741b6837904f6434431d85b7020a1ff41368b990e4e09343c9823ea1a30dcc1bc825d04da4154868824d17a54346390871b21a225fa863c5c70b9e04141b9837904ba0ddc0ee82370e422e648638ba8a1a325ec30c8975083625da867cba70b5e16ac394854b070640a42e250cda05216bc2d587290a9643341c18ba70b89433681487290b5e16ac2a58383174e433438e871b0dc60c1c2e485cd219e30ac31d9030a19f17441b9837904ba07741b6827b0b920ddc1bc81dd0ba208dc390871f0c5609b4502893120aa17ac4f0839513a943360ee872106f20ddc1b985c50ba217245e4823704ba308c863c207049a18ac4934ba78e52431c5d350cb8706005422283ac974f2e9c07e8b6ca18f40a438e871b0dc60c1c2dc85af0b561ca42a5871f0b620dec1b990c70cce19a485582b90302131c8668105162609b45cc8251219608fa866c37906e6018400a844504ba0282865c1c3219342743c750c7a18e18ec0828baaa18f0c1c81847db8fd61f6a862c5b70ffe1f6640d87d8a1870fdc2fc50c184da090285fc5b7217b1dfc41d87faa177081c0e050b984e6079a394d0290e3a1c6c2a087290dc542de22c8c14a16b005400550b382262dc2858c5b10b5e005c26550af897e199a84ec8390ee51d0641c8740a0f3428420b5077a0561f4a83ac03b01ed41a6075801b13eb017406a472993ea0c1c2908728a0c71a1c50649358cfe2aea394c72920c61ff2394c5b9126a42ac0ee836d06f209ec83485db0baa09b480f87950e521f5483b901b182241d46095077983a306c83ac62b20e941a62dc8935215607741b6837904f616e483485d720d20e141bc837304da407c83b90790f2a1ca43ea84170832117c21a9055209e0984603909d169941a6834826d203e41e43ca845920f942ae38f871d059a19a283fc80120fb429420c49358b7207741b6837904f609b480f87930e4e1ff483e90790baa42a449a507da03e1e5439487d504da0dcc1bc825d03ba0db413d841720ab1c8438e907d20a941ce3fe904e93eb0db40ee837904f60c1c1c285210b5e17144fa85cb0b92112c83f90ab06e60de412e87210e3a41cc5e150ad882e42341c650aba03e27dc853c795214b1fac3ea507f86e60de412e87210e3a2efc839c26d20e527d60ee836d06f209ec290906f214a09b480f87930f2a1c9c39487fd0faa42a44fb90a70b9a27d483f50a99786081c60d50a7977e081c60250a58a42173c2e8826d203e1e4c3ca87270e521ff43ea89f5183a301c4fbc435082d27d638f871d0e36413c4fa8a0b0b6e41dc321869d093627da4fac71f0e3642942db90770c8e1a7424d89f4a14b19042db50758e421c7c38e9074a1471904850c7d50b6e1ca4400493583ba0db41bc827b0e421c741bb837304ba08dc1368931126a182c490507f97a6081c61550298e3a1c6c302902920fe1b9284fd081056d427600a909b80ba4266011800aa12f116420c90958776424e82487d0a12310d4847c417072242363e7908b90721ed283fd07b03ba0db41bc827b20fd422638f871b09de1a72843c05d01d6035283fc52120fe0ada842c20303c541fe136907f21071c943bf908185a2079a83fc7910fa2090420b907d8e421c74306860f140d41ee5d28101170941e660f87210e3e1c742d7837906e6413c60e86670cd212fc22582cd17860974839c24d12ea41564be860912f540a630285bf0b761c7c38e871b060e40a434f9055183e407c3c787930e461c9c3b987fd209e307433482b9059a41445e150558b760c1c1b685bf0e361c7c814869f03ba0de413d872120aa09b480f906f0f221e4c10187250e4e17ec3bf87fd20ee41cc0f350778e421c7c38e8c31185a18ac83ac5b7140a1904503507385ae413c5c7507188b21892837c26d20db407c835c7910e4a1dfc0f150699826413c60a506785ae0792832c2cf056541562dd83070e3e40a438e8669059a4154831c7270f26407a830c2550876417e0b58078a0bb00342e1905b80ba416600d800aa0af017400550558eee16ec38e871f0cd20ae433385bf0e361a7c82a905117a941563fe87b90eee16dc31e9051094a2f2425f8bbf20a710d41c85051849a070a827c6390b6d41362db83bb20971fec824c83b0f81411e3c98242a08b16dc8168244a08720a43c9502985a20c1c81450418f2640fe31c8727207b1ff42db503b84da409281cc2510876266281bc4f30d3940d6306860f15a940ce6128c270c7240c680f902f8b6e40b63c9902b90521ff2814c26d204f407c812c1e720471e44810c83b0efd407e1368244a03b09b40f3501b88b2106280cc2e3202f177434f501584da2f92809c1e9046d40462d883bd0809) (q (ReplayFast.packedGroup 6 0x28bc014802d22ea21ba51dc23103ad062e035871b0e42291438f8a470ce228bc2f2850509021c4417986b910621cbc0c581ab0ea62354045886f052a03a20c5c06b0e361c84522871f148e19c451785e50a0a1c74524818b0c1221bc0478a349317182c4c549078e3e1c742e686668f132e9c07b46718e361c84522871d1492461438d8721148a19c449f878900521c7452485b106ee182c4c5917510de00ac8ca484f8726132a338c78900521c6c38f8a470e42291438e8a49109e16c42d783770c16465c4c5917510de19c42258453081a101c030806b012a025c2f188d5120e062c3278a1121fe450a483c71b0e3e291c42784ff14820f14005418b8e3a1c6c52483290ac61c845228485052a06b438f8a470e220dec35c882f10621cb439787630ea61fbc0b980e50b4a04e40c580a5227a241a338c71b0e42291438e8a490c16262c8cb878900521c7c52387110b6216bc1bd837706e60e1c1c98a3b0c9a14042ad86710bc61ae4417872d0fba12d409b8897022245f2338c71d0e3629241c98a3b0e3e291c32683950e4229143c480290c16262c1bc837704760714338862b18551e2638d871f148e1c84522871d149216c41bc83770f12178c2f3893f22ba103411d860b0c1217444c58a35038a0e4c50886710c9e2c128aec71b0e42291438e8a49230a1c6c3908a450e3e291c3c485e7127e0134437804f112e011c01e918b2312213c2d7837b06e6460c229845107260e548c3915d131601b446a81832333019c005515d8e361c84522871f148e179c49f871d06f20dcc132915d038a19c28c3c71d0e36292438f8a47147619343908a4506f20dcc596860b0ce2262c0e28264a3071c6c3908a45090a1c7c52385090356213c03580e90ea21d4c3aa872d0e5e1cc43b1875d0f5a1fc4095819111aa45e6040800a83231c7438d8a490e2216ac1bd836d0ac60ca42d2817306ca064409c819f120d1e2638d871f148e1c84522871d149216c42d7837b06ee182c304898b146a465c3c4918708a601ac047809710de23540d682950ac60ca48bf87510e5a1d8c0b9817522f2460a8cbc71b0e3e291c2d8837705e6462c8cad0fb112d464e041800a8f131c6c38f8a4714761c74524864d0f122c0c58285c70ccd1e2638d871f148e28ec280871d1492193438886b9106a1cc43c488310e5e1d4c3908a450c1228d4305898b0b5e0de41b9918922fe114c1328395080606dc61582150ce2071449f517f80d6023c43781ad22fd46461dc918f871e463684587bea3170bc4179893f009e225a8c4c293052a24fc026886ea30f1c6c3908a450e3a29241c991858c1228d28c1c1390e361c7c5238721148a1c7452487110b6216bc1bd83730996060431f88d50d7205ac418860b0c121cbc4c58a350ea6114c047886f23030a548bfc48501d145f646a8097030945ee417883f908220fa8bcc5090266225a8bbd02f048545d61bd8379011e03e28b9d17307211c8e3918773038545ce3de877b038545c687081e4a2df1de43ddc7eb0f7545b62ef85c4908720cc421515d8e3a1c6c524871f148e28ec326915ca2d70e4c3335169807a011c00551678ac60ca40b9516596e61aa45b75163828a2eca8b0c38d0f6b16dc3da915f90721fe28aecb710e360dcc2d7837b030a23548ad8107112d456e2d8837b06ee04ca8acc319056d455e22c8c16a2ab173c855515380c6059a8a8c05f001542b621b90aca29f16c400a800d081945363be873990721ce28a5c71d0e361b842a28728a1a71e1486983b8a2930de41b68025004609e28a3c0630015451615d81c282b30d4c0ac81a0a2870a7c0e28234a2830e041ea513f8b5611d289ec36d0b56068289dc153001544e602f809ca26f06c4197834f06f944d614b826096430e4c2034b1f963e2c841be4b5f8aca159c1d64b5d96be2d741be51338f520d92816c5b7205a0902898c62b0c4944be20d8450a25b08d411d85d9040144ae1bf83aaa253071411d50f9a1f21a7a893c76906161ccc3d1512587020f0400551238c0e1712890c05f0131447e39a87f6a23b1cbc418511b90821f723f9c7330fe61692423c849108d446611c80250815445e28c86ca977b2efc5de837ca22b17241d542b1862a0b7c158511386d60d9c1305111862a443e16f82b6a21b0a7c19981c522172c6458b837c97af2f5c5ec837ca21306cc87d85b106f9441e0ba82c30eca1e6e419879aa20b17642e251038ba2112a097c1b3025d2d865b08b6306f944062b986fca1ff009400550fd882a429e8538242a1f706cc09a419d835e0d4c0ce47498e9220ec3e850f98b8217742ed8027001542f62db90bd03c543de05990f589aa1f0a879c0b30e971e0426ac8290e95134626a84d10b491e7e424879e879b0e041e650f190821d8a877c7150e32184a876c5cf0b8943ae3c7880f9072203a874c7210e3a1c6c55e861b1569439e38e905513c52516390871d0e36283c504860913c9250e1bc8373002e005413249418e421c7c4a289410bca250a840d081076d1f163f587c4a08f1ff4393c727208d43961358244a1c7078c0e090e1a13a1df25d3c05d21691e5e390871f174d1cae3958796a1bf1e5c1c6872b0f79437620c90a70489436e84983b6a1b3079c86bc72b0f0943563c283bb21a71cac3e350d190761d22867c00f03ad433622d8b98a18f) (ReplayFast.packedGroup 6 0xdec1bc83cb003e0f1455b80f714fa21e401680a915dd2eae2d583cb08e92e3e5d58b4d03122e3a8edc5cb0bf1476638d872106f20dec07b88790b6216ac23c848308fe2adc53e82bf08de111420342e98e3a1c6c3908adf0652158c0d4871105d205cc3b48733108a1bba174c3450e361c7c3908add05d21c7456f83290ac61c442d785ab027e2b5c2a787290dde0b6441e88490f39475e2d8837b06ee003409b51d589b22b2a8e9d1cd239e0f748e8c26d17cd473e1368bdca39b09b45ed515d80ca45728d4c5e92351472e6088459183505d61948174a20f0bbc35c493fa20e24fc5fd83e5180946be2fc803d0bf52546390871b12a217948d749518e421c6c4a88a7ca3930de41bb91289343179c4d051c78b4a1d7441987eea38b1cc43aa47e98b6216ac1bd837706da43ec00d81a28e6b1cd43f451c38eda0652421c8430fbd470605b800aa37f04b45228174904f20ec41351bd85a21a3a8ddc05f227946e65089046a36f01ec00551958b9e19a2883c93f07ce441a823c7210e3a1c6c823919515bd46d615c8668a2df018400541bb837645bc1c751b381f221e28d8c7210e3a1c6c56f8a11208d46be2f5896ca35b173c0ec505992e6179482c51ab981210d460f49518bce25428d4c02f1605469e38e871b0e3e2b843908adf0b62103454185e5005a2c0a8d2c71f0e3a1c6c570867f15a1468e38e871b0b560db41bd81a3123e1c7c57087110b6210145a58c0518222e34541818f07b644762d286b9223a1fba8d0c28108ea465a8cfc71d0e361c8456f837b06f203dc8cec0bb017a465e507861d1579465630689c2a3130b9415950478e421c6c823518786f20ddc1b9836d003a4422883c3df182142ce390871f0c021c6c56e88af12da29f42f5905980622c0a823c6090c1e26fa552c7210e3e16c41bc8377046a101c2ec85f89543046c33f8b909527193c8594a3586f60de41bb8039146a08d2420c6b90f3221044174a8d88060ea2531c7210e3e176411385fa9483126c0b34a1b8e6a1d624f2c64f021e2dc24d0c02b16050afe15f8a11232d255e1bb823b046e0074451c00d001521460c48b4a857f1c6c38e8aa70e422a848c39155057d1c9682585b6857f460c123871f0e362a943908aa1057e255c2f3801310a21c7455388a30c821c9461789a1143627941bc836d04f609fc010905694371c7c38d8aa50e422a8415f89570bce099c138826d16962f9c01081fc93431c7438d85bf11cb1b8c3d4c5b7060e411a392c71b0e3e2a9438e8aa71146193454986410f52074439082bf0bf616fc2eb85b70ff61c943e0871b06da46141bc827b13ca1c8438f82bf0c020f5c55091830b6216bc264861d0e3621442d58a8d08da01842168541076e305a451c71f0e362a943908aa1057e255c2f38c2b230a41623d4c71f0e362a943908aa1057e255c2f3918300261c745538a1b03b2193c2e785cb18550afe0db871b0e3e2a9438e8aa70e422a8438887a914c614142f2860b1342071450d864f064a0bbc35c82bf105d21ce38f871d0cd11ea638d871d154e1c8455091890e36239402788a3009a21cc38f8aa50e3a2a9c32787a891cb1c6c38f8aa50e3a2a9c3908aa1232a2392488c37b06f2028c050805d01ed23968c1801300d606dc38f871b154a1c7455385b106f60de41bb891110e603dc02e919d11ca02842b18329038a286c1779107021e2902883c1a9220d46768c1871b0e3a2a9c3908aa10116461a488d183002616bc1bd837301ba24440e280a3013a017c0c049118e3616c41bd8377143629043d4c71f0e362a94177871d154e0c948c18013036e16bc1bd83730a121ea408788e50302017c48882bf8e5a1e6415f49118e3e1c6c55282ef10a21c4441786b90bc6446400547a98e3e1c6c552850905de1c7455383250e422a842428295035a460c03581b70e2216ac1bd836d05861e6439687510eb61ea4072812906ca02940c681a3122144662d8837906ee00f488c519b804a08e28cbc71b0e422a8438e9187154d46563279189a312286a8c5c37b06f2013407c5189838a461e30589a0a30b172c390871f0bb208742fd518386e60de438d872115421c74553860b04c226828bfc6e3185d41de2db9077082945f68aa825aa2eb018c8aec0210015416638d837906da09ec5f5826d13c9291e1c6916f037d29163b188410eb5290609b88a2946b008407b4a2f86f20dcc51781cf001a0992517c37906e6002c50881c500aa01ec1304a1186f20dcc12e498b8e421c7c6158bd304621802301c5d50bb22c1c57c82d715e5180630185b90c0124fe57e8afb07ba2c0a46ac6b907e620d43e4c8210f91225e009800a90df005c338c011047506461bc8377046e08e4007905883171c8438e871b149229144c5871b0e42291438e8a49230a1c6c38f8a4722b6225c17981ab0ce228bc2828721148a1204520818b00d6025c04788d510de0a548bf87510ea61d54396872f0e621d8c3ae87ad0fe20644095418b94821c6c38f8a470e3a29240c5864f1422456c44b82f30e4229143388a2f0bca141424085af06f20dcc2298265070e06dc0e283f3127e1f3414982150f1b1cd43c6418b8e361c7c523915b112e0bcc3908a450ce228bc2f2850509021c7452487110b5e1ae43048835146a1cc43e48a4107e6062c1c3845294831c6c8ad88970ce2))) (q (ReplayFast.packedGroup 6 0x14243888379001a0ddc1b1823b0bc61ae4418872f0f5620b439b879d0b8e21cc142891d032a0774043818b02360d1416c41978e3a1c6c3908adf0e3e2b742d885af06ee0dcc0cb4285852202e438d872110aa002c00a801322b622bc38e8adf0e3e2b742d885af06ee0dcc0cb834922aa18fc38d871f0e422b748ad88af05e6142438885ab06f60de41bb836d001a0d8c11d85e30d7220bc418872d0e5e1d8c3d58087056e067c38d872122b622bc0d5806b0e3a2b7c09c814f22ce23b2043c1950e361c7c3908add22b622bc17981ab0e3a2b7c38882ad03d2295c5048323067e0d94144828510f2021c4df4363802a00348ad87210e3e16c4859914f080e175c2e385fa8693455414880b922b61c8438d88550e3e1c741bc83770cd2171c005800d229e08ec859434391da158c0878175148a04a2148c37b00ba46ea0cac0b90e421c6c42a829100161c8438d837b06f20db402e805f032a09e489e8a09123a029c43c807d00f60b0e82382be85231c6c390915b115e1c7456f871f15ba16c42d7837906ee0dcc009800d002a08d4859914f080e175c2fd85c7032f132c1678ac31526289a0cac05d00be2cfc3948b5081c717242fc40cd970a16bc5c0844b086a0afa064c7210e360de41b680a5019902e638d87210192038c01080bb141202e41368b7e81731c6c39080c922b622bc07180b9123a02f455b8587017628241a48023003600848f085e3014a1c7c56e82f30a1206ac035871d15be1c442d7837b06e6477c08d867303161adc416882f0e6e1cb43b68763032a04e40c088ed0ac604f40ba8a57021e0ab451340e38e361c7c3908add06f60de41b680f7003a00ec01c89510c022d2c5f380cd84f209ac50440c98e361c841bc836d10f20a4406480290036007c00e803d14fa120c06685e301c60a0450440e38e361c842d5836d06f6068c48e871f15ba456c45782f30a1206ac03587110512029c0748b350ea6477c397867310621ada066c7210e36032400e837906da006c43c8291007a29f424182791412007c89f846123a50326148871b0e4221e48ad88af0e66032453e802d019a2bbc57e87210e3616ac23a8463156d033600387210e36215438f837906ee00840c88af3046a477c2e585d50bf1032614882c30e361c8443c871f15ba456c45782f30a1206ac38e8adf0e2216bc1bd837706e644642f19125014a00840668ab708f2065c50480c9123a161c0718363051e26fc8a18a270c9e043c35c88ed105a060439b81392385038e38d871f0e422b748ad88af05e614240d5806b0e220ddc1b680e50ea61cc4397834501c5065e38d871f0e422b748ad88af05e614240d5806b0e220ddc1b6828901ca1d4c398872f0686038e418818b0d6e19cc17240cda24a008405282912232178c38d872122b622bc43c873305861c7c56e82f30a1206ac035871d15be1c442d880cb019a2474504834905121cc407280e30b4211fc09282bf032e2c843b68ac30e6e193441686b88e631c6c38f872115ba0bcc28481ab0e3a2b7c38883770ea61d54397873110621eb435c83650c9e0c9c5139143137d449638d872122b622bc43c82910e6616c420391d9227e1186148871b0e4221e438f8add22b622bc28481ab00d61c7456f8711156e213c50480ab05122d14072846108b21d545a38731088a1fc415f855f0b49213e1bc836d0ebb07ac1404733800e0004390871b0e3e16ac1bd837906ee0db40118025034608e411a891d0bae172c8ee85f91596449408e8ab701522cd2148c71b0e4221e4003800122b622bc0d5806b12da00ac148873321661d74397875301d2038c23c80a5156e44948ec475d852200ac38d871f0e422b74179850903561c442d8875d0f0e20c409588410816178c10986b703ba19cc8ef4841800e0004390871b0b560dec1b6912500462adc57781a301522472399c71b0e4221e44b6829122b622bc015800700021c7c56e82f30a1206ac035871d15be1c442d885af0b560dec1b9836d0036007c00e805b0346247439980e90ea61cbc3ae88310256477c08e811b0ce62b2c0c586b70d6a13cc2f1864d0c9e10145618a270726126c156809b02ce0602399c71b0e4216ac23c8475156d0b0e38d872110f2001c000871f15ba456c45782f30a1206ac38885b10b560b0c420847f08f2120c15f8ab714fa44948f2896d005604b4578876100360074399846f16aa20dc22291df109e10128f2c0010e421c6c00391250e3a2b7c38f8add0b6200f488c8b210bee2b0c326866716e10b0e38d872122b622bc1bc836d05120a441478a0912da26fc0f582c315e2006c13c484f8ce6178c35b48418e361c8443c800700021c7c56e915b115e0bcc284806b0e3a2b7c2d885af06f20ddc8f18029005a00ac53e896d23ce08d4161809d108218fc326884f158521068aa8b70858700a41bb83790e361c84015896d23ce08d40db802d14fa44642f1871f15ba0bcc284871d15be1c448f29143144e193c42082c2a3cf1c8438d85ab06f60db401081eb1666068c50480a71239479638e871b0e422b7c2d7837b06ee0dcc1948325064623b45138a570302450c0a7802103d6247459980a71411478e0d5812d01d21d744198752a3c316c41bc83770472102c85951df8e421c6c2d885ab06ee0db427c82e51596047c0c547e18e661f828eec7210e36) (q (ReplayFast.packedGroup 6 0x1c7c3908add06f20db41b98377221222bc179850906f6021c07c88790e3a2b7c194856303521c442d8864d02220a140b8872d0eca1d6c417872f025a1ae43ef802d0bc612d453e838708190d0e38d872106f20db41b9837701724424457837b010e03e443c858701c22b5c2a1806710aa16c42d583430016167c2d0802b12da446439985f509e61cdc565811d1239168638d872106f20dec04380f910f216c4576884100de2c848c1459f8e361c841bc836d06e60ddc88488af06f6021c07c88790b6216ac53e90b3005a1ccc58084f323aa2bf21a1c71b0e420de41b6837306ee02e488488af06f6021c07c88790b0e038456b8543058229f4016810316010b062d885af0736131a070c58700ce1c7438d872115be0ca40b488550e3e2b7438885b10b560dec1bc837706e60db429080e10b3e16842bd857f0af22adc48e8acb0346029405f80cf0196119c43c8a0909e613e4144867302ca002c25084790686442445791e105e6178c2ea86b70d3e20bc156872d144e1e64327810f05810d0e0d4871b0e3e1c8456e87110b6216bc1bd837700520044073813309961d4c457863f0e5e0bcc41886b481c314842c3806702d20594290858700ce04e405c8169010e1c8438d88550b6216ac1bd837706da05840d1813301c222bc0878111144e2b0c156818b023e2b2c1a1871f0e3616c42d785ab0b7e1a7c27c8467004610a41e8800b0736114a39bc5ab06da0dec0d187210e3e1c6c2d887e90046008445784f30d3a477a1a1c5ab06da0dec2c3806702d205840d180870e421c6c42a85af085a10bc22980cb0686002a070c0870e421c6c2d8837b06ee04cc58788af0e361c7c3908add05e6142438e8adf0652158c0d480870e220dec1bc81710ec61cb43ad87ed025a169401480e12365161e38d87210b620dec1bb873101721c6c390836d0b560dec0cf811712390d8e19485630dde45ec35a43438e421c6c0088397074229f4561834306c503261b9837904b60b0a05cc08716221c6c390808706e60de405c8265137e09545be40b9819202e439687dd0e3a1c6c3908adf0ac6021c38f8add0b6216bc1bd83770b0e114c1c383931586193428084b502221cc609988ae8b0f0afc0438b11010e1c8438d837906e601cc13089be875717441d544618b5e0de41b9806705d309840cac4510585032638d872116aa0ba40648a27021e0652174c7210e361c7c56e89510c022e32064c2e9001e1c6c390808710aa071410d89bf0192006c823918308c2002a064c71b0e42021c1bd837901ea21e40368b1b01922c32230c0870b5e0194228434980ca002a174c7210e3602e4396828515860de41bd808701f221e43b185b106ee118409b88af021e289c1a482e9081a0e4c15f806f208e2bb40e2802b12d90d2638d872106f60ddc2d88137115e043c5138379010e03e443c8a7d21660d240e2806d137d118638d872106f20dec04380f910f21c7456f8563035216bc0ba806f2306114c1c98a7d06c71c6c390837906f6021c07c88790b620ddc09b8af1005a22ba142c71b0e420de41bd808701f221e43ee87630e3a2b7c2b181a90e3e2b742d7864d0a020d0c0ba84b500de0e1c14243438e421c6c2d8837b06ee04441a143498e361c841bc837b010e03e443c85b106ee2bb40168343826e22ba174d1850e361c841bc837b010e03e443c80b90e5a1d8c38e8adf0652158c0d482e907260afc0378173163604e43948b3085d31c6c390837906f6021c07c88790b5e2c44037828588a6460a05cc71d0e361c8456f81a9010e1c7c56e87110b6216bc1bd83790eb620bc05c8a2722b622bc28482f3025604a4014811101f22b0c43c802b005a25b453e82e9038a26fc1a1840d050a132a1a1c3930c1e0afa174c71106f20ddc1b982cf04760a1631f85e30d7102e638d871f0e422b743ad80b9032b456c45740b985de06a4284810f0251021e38e871b0e422b7c38f8add00d6456c45781ab0a120bcc0ca8a27050a0d0c2d7837b06e6060438d8721010e02e442a9150850b1c8438d915b115e0a1448e8195144e021c05c88550b5e0dec1b9800b00ba017c174818111d90ba60878b5903122cca0cac0870e361c84142891d032a02e438f8add22b622bc179850900d61c7456f88550b6216bc2d5837b06e60d8c23c858722aa002c02e805f08c20604476856306520d240888ac305d2047408d8acb031613d424d82ad15ae1b9409f8bb285d31c6c39083730b5e0dec04380b910aa161c005805f030223b4030863f050a247403582e903160ab45bd813d14ad161e043871b0e4202e442a858700161c6c3908285123a017402f8b8e8b0f065423c8363010e1c6c3908285123a02e48ad88af0e3a2b7c42a871f15ba16c42d7837b06e6193456184c90016017c0c088ed0b0e04f409f8a5715ae0ab424d818b15422b2a2c3cba90d522ec223fd16516e111e638f871b20311186390871b06f60de41bb8029047603dc4b6802b10f10d8e0ca837706e6461416781950bb2461438f87210e3a171c3338a630bf20d8c1c9871b0e42021c05c88550b5e0dec1bc837300162e9c02f80f7030209740514363832a461404380b90e361c8442a85af001601848d8844b057d0d260d591be85b31c7c38e90ae832f0dec1bc80c101ed021e38d871f0e422b748ad88af002600540cb863f05e6) (ReplayFast.packedGroup 6 0x469c2f2893f10fa2c0c05580f7006201744b9823b0392002a1ecc4df0e361c7447781a90c7e1c7c5708857010e1c442d8837706da00a439b82f30a120f642f285e7150625cc2028047009a02ac43e806b052a121407487570eaa1fd441088370ebe1ad4095867300160a4448f811d02362b44524901105ca07a48cb44dd8c3a283a1ecc71d0e361c7c57087370a120bcc01488ef035218fc42b87110d7220dc3fa876102560f64006800b0e3a1c6c148805f00ba247c4288ba887b31e2438e871b0e3e2b8439b850905e600a447781a90c7e1c4435c88370fea1d84095883110661fbc26f8c0516de215c2d885ab015617d45958405182205bc54183d90b4a468c26e806303222b4480c84f88f131c7438d873709be301409185af0f122cac2208453154d1e2638e871b10ae0034028800b00f601f43ce89c28e6f1c7438d86b386f616c41bb86b28ac31c7438d85b10b5e131c4578ac489bf1c6c38e863f0e3e2b84043871106f616c41bb838709be2a0c2b080290e5a0bcc359c13311651586043871d0e361c7c57085e510ae0dec2d8837906ee04dc58188b3005a21f43c480f889bf1c6c38e80cd145223bc38f8ae110ae021c1bd85b106ee11f409b840b116602ac00a84d1122247244b989a1236e21f2268c0490e3e1c748b5447d8e3a1c6c38f8ae108fa0bc41798973009e22ca23ec3f900520b6431f871d0e361c7c57080870e2216c42d586b31166142423e85e712e6013443e8295090a134435a867309e22b4426f8aa707262b140888b6d0e6e2d9a26fc1a90ac201bc07487590eaa1ecc41087f70ebe169426f812a89a3021c24282950e3a1c6c38f8ae10a1206a4418883710661fd43a9876101d204b40378111154e0e4c562447d8e3a1c6c38f8ae10d6622cc28483f900520b640d4863f010e1c442d885ab16de308c35c8111106220dc56288330fea0e4c3f78761154e04ac23e856109a213cc56846b387f200a416c81a9009218fc38e871b0e3e2b8404387110096013c43e8973052a12142f38c2318221cdc35988310cce20cc1c98753154e01bc07447378e3a1c6c2d885ab0ce6135c2788ad08e5b12042f2850511a90336024871f0e3a46d2024c71d0e36173c0248a111385012638d871d019a199451485cf0b8e1cb446885cd0e3e2b8442b837b0b6216bc1bc837706e623b4024818100be002c00f801d080a08dc39b48ed8e3a1c6c38f8ae10b620de41bb823b081a1cde4b9895111d9012639685cf0b8e234412385cd0b5e1e74225806101321c7438d88ef019a1994514871f15c2021c48e8a830bca2f345b781b9021e25cc02488b2819b173c2e3872d11a21c7438d8ac50e6e033248ec5cf0b8e1cb4468871d0e361c7c57080870076013406689730cca179c51488ed83722f323cec71d0e36021c3068aa68e5b1734396879c91a31c7438d871f15c2021c1bc8377229e475c0068a83116608ec82c47378b8e173c38e871b11a2007c39b919f10f9234638e871b0e3e2b848ad88b305e606ac2e385cd0c7e021c2d88405150624fc24085e500362dbc60284af234503362e7871d0e3e171c2e6871b15c2215c04385b11422002c4e180cd080a2a0c2f280b8819b234438e871b10ae0ddc38f866b094217342dd837b0b6216bc2d580ab00c20a4402f8133019a247c2a788b302361b8c1568a4891a3171c2e6871d0e361c7c57080870b6216bc2638ac5115e17942f38a8312e61014206804f009a00a4459887d007a011c14a8087090a1c7438d871f15c20bcc280885706f616bc1b980ab00d6478c08888ef119745440c048af96de30142548c2290f330446118b8d09b22b4242fc6a1023d215608f8a489083171c417c5d50b891fa62d584728fbf021c38e871b0b620de41bb823b081625cc3eed1a915051cde38e871b0e3e2b84043837b0b620de41bb8025003e08dc09a8973134222ca05cc24d179902ae05c80ab07020b0c3cc85cd0e3e1c7439b86668f5b0e0400883f907511e7616187998b5e114a16cc5cd05b1047e38e871b234a047c568476d908a1da63fa876887ab0e042d883d5079e1d962eb840c8ec71c8438f876481731cb4055838101721d8c00547658bae17ea3b1c1cf10e5047e08f8b908e6f0e8400547338742114a398c5df0bae18ac5f3472f8c562ea2396c37906e6173c13245f596562ea40b58b6e8b3f16bc22983a305b102ae1bc837322fa02aa0cac14b176502ae0558065032902ae230837906da167c0ca82c3083e09fc2d7837306f6060c043871d0e3602ac477860b119502ae1bd837901ea021c38e871b0bea182c43e8a0f157a01b40558b0c8beb021c38d89ab0b4318744bf41958b5e06522cfc37906e645f22c3c5cd0b8902e61bc837304c901ce38d88d10e36280c8b189d080e301c442f807310d101c603780711195021e390871b0b5e0dec1b9808701720614476434380c64262142c00f001502e605c80870b5e0a142289182850b0dcc043837904c2411a070cba508762c4a05cc71d0e361c8456f83290ac61c7c56e85b106f60ddc2c38139050a00a405c8ac30e6214040d482f3022204b4522817081730a142c387210e36038456b854300ce02e42d885af098e1c8438d88550b6216ac1bd837706da0044005801b003e068c279891d1596047439842858e421c6c2c38139050a0d0c56142858e36)))) (q (q (ReplayFast.packedGroup 6 0xde41b6861d141e0a048c381f5003a00944598a4921f20f62022c71d0e361c7c57080870e2218fc04285e3008a456c45981ab05e6142435c883110661d4c024806b0192048c43e8295090a03a4016802b150625cc0b78abd109e13720b7c5ab078211d2091c7210e3e0dec1bc80f7007600e430040c9809201ac38e871b0e3e2b8431f804522b622cc17980850bc61c4428486b9106220cc3a981ab010e0294025919d10f9012e14a848501c9012638e871b0e3e2b8431f804522b622cc17980850bc61c4428486b9106220cc3a981ab010e0dec2d885af06ee0dcc0c288ef009221f414a848500960324052802300420394073806d00de00b401589c3154e2a0c4b99143164219aa064c71b0e3a0114024887d22b622cc064812301be2ccc0928b3482472c3c0928b1081931c6c38e8045009221f40258087090a0dcc2d7837b030a23bc38f8ae10c7e456c45982f3010a178c38885090d7220dc3fa8761106220cc3f781ab0b560db45778aed15e204ac0b785a5015b068c0c7891e8097021c14a87110e3a1c6c38f8ae10c7e01148ad88b305e602142f185090d7220c441984850ea606ac1bd85ab06f20db4014801f003a006c07381a308ea0a0448f8abd015a283a024c37b06f203e400d80f4808b02142f180490c7e1c7438d871f15c21c84388837b0b6216bc2d5837706e60db41458a63008a03241fe8123030a23bc02588b305e6142435c883110661d4c10a918b0bf6175427c82e510a908560d48029010e1c7438d837906e621f40288295090a08c41ea404b8e3a1c6c1b985af06f6048c0c288ef0352021414580c9080600a42f180490e3e2b841bc804b009e21f44b982f1042a01b44e190ab04b508560438485052a16bc1bc837301d21d5c3fa878b042a06dc13284530585048e042828b019201140248a630052178c38e871b0e3e2b8442b808706f20db403581231166012c027887d12e606b414a848505e203a43ab800b0fea01743c58279042609b4507412380d60a2c01480850bc618fc38e871b0e3e2b84043871103560bcc28486b9106220cc3a98123230221f2091c71d0e361c7c570850905e60a2c01481ab0c7e02142f187110d7220dc3fa8761025603241fe80490e420dec2d885ab06da03ac02681a30bf6247c2ea811d09f22b42064c045009202141458a630e3a1c6c38f80870e4216ac1bc836d0bf2175c064915b00a603ac8d040c98e3a1c6c359808505161c8438f860104621c7438d8a83008a00a431f8ae110ae021c388837b0b5e0de409182f300a61cb407a83870016019422680c8808b0a2c01480850bc6012431f871d0e361c7c5708857010e1c84388837b0b5e0dcc0068873030a23bc0d48045150618042408505008600fc459887d05e60a5435c883110661d4c074806d145e270a022c71d0e360dcc2d7837b001a061447781a9001e00a404285e30c7e1c7c57080870e220de40228041116621f41798509052a121435c883110661d4c1eac0e900da09944e1428b88fa16c41ea828b080e0b061cd890685170f5423e871d0e361c7c570863f06f60ddc2d8813711660bcc04285e30e22142435c883110661eac3f781ab0092021c1bc80ab0ec6004c439823508f2199c1608477023e292415681e914b2283c145833f06ca0c8418f88ef0122270a23bc0870e3a1c6c38883bd09362af456c84770af616942ab855311de024c55343d588fa1c7438d871f15c218fc1bd83770b6204dc45982f3010a178c38885090d7220c441987ef0356012442b80870b5e0dcc3c480ab07ee0f541de8abd08ee199c263849b15b2002c2bd805f0b4a06042ab88ee87ab02143c4847d07ee02ac38d871d10ae16ac1ea800b00c20174239478988fa1c7438d871f0b62012420390ab0cce0e4c8dc8aa68e6f1c7c38d85d50d3911f638f8377010a012439083790c0217e42ec90ab04690f6627c811e819b01f400540858e3a1c6c38f8ae110ae021c1bd85b10b5e0ddc1b980cd0302061402f83d908fa04dc459873715061794581802d10fa021400547378e3a1c6c1bd83d906e616bc06681850302017c42b8561a29e002a23ec3d906e616bc1bd80cd030a060402f871d0e36215c45143d986e616bc1bd80cd030a060402f80490c7e1c7438d871f15c2021c38885ab06da456c45981ab05e60f64014801f0036068c48f847d150612042f2872d16de2e341c3811d023621cc8d1856115a229242578ac5055a290223ec3d9003e1c7438d871f15c2021c2d885ab080a00f416c897309e6179c43c43d98e361c748ad88b30e3e2b84043837b0b620de439b8a832232102c4b98023134203dc43e40cd8e3a1c6c38f8ae1010e0dec1bc80cd22b622cc23e873707b22a0c07c911910fa13464d0897288fb1c7438d871f15c203348ad88b305e6001c477863f010e1c441bd85ab06da00a400f801b0346247c23e8a830bca1cb45b78b8d16960e1c088811d031215845628ad11752126c0b0447d8b6211f420243d98e361c74066915b11660004003837b0b620de41ec87371506102c268802301ee026a39bc71b0e3a456c45983d9070e1c7c57082f30c7e021c38885e50e5a2dbc26fc12517190f6638e871b06f616c41bc840d234e2a0c43e893f004603da066c71b0e3a0334514871f15c2215c043837b0b620de41bb84df07b204dc20688b31506) (q (ReplayFast.packedGroup 6 0xddc01585b1003604d445980210092048c2e487210e3e0db402782d105ca17542fd85f90e6e080c1eb84cd02de085408f8b7f024a2be210acb83024a2bf20b7cb6316ce047e86981e4809f1c6c38e837b06ee00ac2d8801b026a22cc02481230e3e292442f871f0e3616c42d584f90baa1a7a024c71d0e361c7c5708857010e16c4024804f023e17942f38a8312e645a4205411f8e361c7408f804f009200ac42b85b10526005c1d5800b0036102a08fc04f00561c7438d885702de0a4c5b780170016006c8ad811f160505be02780490e3a1c6c38f8ae110ae021c2d885e50bce2a0c4b9840b073600f4005404f809200ac052871d0e361c7c570808706f616c42d7837300ba018c0c188ef035205bc2f285e7150625cc205804d00520a2c027887d11661214179850901ce1d54410875f025a044408783d5158a28a41c981c5058505be38e871b0b5e00ac02e837306f605ba056c451074d0126015871d0e361c7c5708857010e0dec2d78373004602b454185e500922e9c005816f80c6060c2fa88ee8093004400b8048815b0fe41bb871b0e3a1c7c570808702de179c4b9802b0046012400b885706f616c42d78373174e002c031818311de04dc23b88b30222043c56280ad145105be1fc8b030e3a1c6c1bd85b106ee2dbc09b811f89be22ca024c71d0e361c7c570808706f20ddc11d89730bce0a4a015c71d0e361c7c570808706f20ddc0b780490056047c0918b4b0bca179c541897307f208ea091c7210e3e175c071c3f701c5047e022802b169a012410a402b82de0dec2d8837702460f641fe81350e3a1c6c459871b0e3a0de41bd816f02460f641fe80f710fa16ac1bb836d0346247c05380a9141e2af41de8ad10e6e047408f8af3149200ac17281e912e504ae022871d0e360dec2d885af06ee0dcc1678137042a132c51488b302562dc21ecc123009205bc022871d0e361c7c57080870b6216bc1bc837706e60b3c1498a290bce25cc11d823707f2013c1ec84cb116604ae0898ac48247012438e871b0e3e2b840438a830bca048c0958293808a30ac5e6871d0e360ddc1b982928257021c38e871b1506120438f8ae10a0a05bc1d785e507e21f2c3fa883700920114390871106ee0dcc2eb85f90b920b3c10a91071451048e38e871b15060dec2d8837906ee00a407b887d005a04d445940cd969a2d2c3548b4e815b0e4c8e482c2809306dc0b78049008a1c7438d871f15c2215c043872106f60de4056887d01ee03d4007812b150617944c580cd0246175c8ed40cd8ba203341d4412b808a1c7438d871f15c2021c1fc83fd009a048c4b985e7185502b60b780450e3a1c6c38f8ae1010e0dec2d885af06e61184056818511de04ac1fc83fd0996048c5628c2b16e22cb408a85e700da28a44b981c5138504ae38e871b06e616bc1bd8461001e02b40c288ef010e0374024871f15c2215c54180550bca08c422685f4815b00a40438485052a06b40b783af0e3a1c6c38f8ae100d603a43ac87550f6620843fb87cd0ebe02b454185e50a0a0fc2056c02902de011438e871b0e3e2b84043871106f616c42d785ab06da0fe41fe84cb158a140423f8123169a30ac60385e7095e25cc2d2804f11660bcc056812a82471c7438d871f15c201142d885af09962b1423f84ab0246300c60286a9181213462ed908888ff2dc45b2847f094e176c8448b6c88c305bc02480450e3a1c6c42b837b0b6216bc2d58377026e22cc26e806b0026155c541846115e22dc4015897308ee46141fb8b6309962d9456284a716da002c250805f00c21ca42a74477808a1c7438d871f15c20de41bb847f08f208e2230c71d0e3601ac2ab8a8306f60ddc2d88137116603740b78049008a1c7c57080870b5e11dc4778111158a132c1fb846109a1155e38d871d06f60ddc2d881371166011438f8ae1010e00b41f98b0502462bc226ec71b0e3a0dec1bb85b1026e22cc0db816f008a021c2d78373030a13744778111021e2b1451484cb0ba2155c036806f13862a9c0e2839312e61d8c3ee4557870e1c7438d871f15c2021c1bb836d15da0fcc0158a8312e60e4c88682c282df0de41b685ab08ea09fc0b744dd961e2bc406f8b3288fb11645a243f38a12121414a81ad0bca00b407483f30eb21ecc3e644778e3a1c6c42b837b0b5e0dcc4654461808a1c7438d837706e623bc088810f158a28a41c982cf038a028a226c46100150f66022871d0e361c7c570847908fd0f56022871d0e360dec2d7837706e6061416788ef021e28a2149cb6f059e0aec514428b810e1c7438d8293052a25cc026887c8247011438e871b0b6216bc1c384b102450856022871d0e361c7c57085b10b5e0ddc1b982cf099628a43288ac48247132c56240498b560db4024801d003e0de423a828102dd012638e871b00922a0c1bd85b10b560de41bb836d01ee21f40918025026a068c459891f005a2bbc0538281141d048e043871d0e361c7c5708049150617942d58215169630440918c1b08de116c55e421586f20124390871f0b560db430084750eba05be38e871b157a137404341238e361c741bc837b01ee21f4043871f15c2012454185e50002215c5a58b030fbe24fc06f85d107521114595404982de1c7438d8049157903263fa8756810b0dec1bc907480930004003871d0e36021c38f85b10b56) (ReplayFast.packedGroup 6 0x16c42028ba1081505761bb836d00e50566610837306da0c6c390837902b209143ca87eb0faa05742eb85df185e09ec31589cc82bb1c8438e85ab08da455c5298a510c1210520accbb30b5e16ac2a7872106f60de41b681590bae177c617827b0c5627fc0a5819f1201056638f871b0b6216ac1bc836d08da455c0ac862b185e17642ea827b186a27b44f8867b09f2279a0acc7210e3a189423f8ab5102e183c41d8791048103162e085b9002a0ea2039c2e5056d013e2df87210e3a1c6c1bd85ab06f20dcc1b6804f014a09fc03986e30dc205640628061084a108c07a826105850316039815d0e521c6c2df871d0dc60c1c1bc804f014a0db413f80c50e421c7c3f48bdf04e217642ef8245183630343c88463107627ac4f687c10bca0eda039c379009e02941b6827f018a1c842d7807300be019c59287e904e20654228894504a21e720cac73500e70de402780a506da09fc390871d0b560dcc18d81950fba01cc23a841f0bbe1d84138878b009e16ac05281950fba01cc23a85df00c20de41b6827f083e10941b9831b0ec21dc41388455056e0b443c490b880e716bc1b9837b00c2060c052837901ea0db418d827f0e421fbc21182710d6601cc3ce886b119a01b459847ef86f602941bc80f506da44f413f87210e3a0b0e16182710f3a1f343efc9eb0c1627ba3e6c61910da02a4480479d92f618644bb4195809e02941bc8373032a1e743f441958f9a0dcc1b6831b06f6013c052913d06f209fc2d787dd00c2060c3ef86b30bea27a40ca89ca8d6701cc39086b30c3227fa3efc271009d1f760628c208f9b16bc2d5837906e6153c3cec06104c11e2e4e6860b139d1e263c187eb0e9a02cc0ca87210e3a27fc3058a008ee3094458d476197e609ac82a89748c071c6c3c589aa818b1d8402f815d081e03143b887890c051e2e39089a50c3625da3c4c45f009d1dc63b0873580be1cd23b1c27104811d8602780c50b7e1c7438d865f0dc61b8418385210eaf117c20c87d50fd61e54398c2710489197e1bc80a506da09fc1b9831b0cbe117c13889ca8cbf103c2d785ab0a9e0dec052913d04e2117c2fa819513d1013e02780c50cbe018c032875317be1ca439847538b56177c23647318cbe019402780c51841197e02780c50b7e1c7438d8b47084a1b845a840c5800617042dc87210b5e16ac20787e900ba018c062846d0bbe0efc39a84510eae0ea43948bdb16361cc421b8251133501c6525860b1499013e2df87210e3e1c7438d804f00e201740318065164a1d4c128865f0e521b8c5ef83070bb217741218c1b183e1e4c3158829010e26ec3afc7fd0cea16da3a9c06500c601742df85b90e3a1c6c1bc8373048e096c32f87290dc62f7c18385dd048642ac60f8793207e307232fc065184101c602785bf0e421c7438d837b0b5e0de41b9836d04fe2d1c030806701ea2c340c1865f04a201c45a886e108460b0c148899a80e31c8438d807120aa187c30d89a48cbf0dcc030837904c1030e1ee838c809f16fc390871d0e3616bc20787530cbe017422880c30dc61b841838521009e0afc20b87d50fd61e54122861f0ebb186c543404f86f20db4027826704f643742ef84590b4310ec591404f881e168402790550c3e183c87447598436075a2d0c72104861e543f587d50832168430c861f12f5168638d85a1010d030e2d7837306f601740318183081e11442d5836d0636153c3aa87590eba1acc06187568ebb103c3014759857e1c8454c861915091d5e1b9836d06361d5420785af0b56153c2288b31176640e4128898d029623d23aac43b1661197e39087530e3e0de41b6827f0cbe017c5a88729167e17642ef85dd16962d14315845915662694066824d22aa2cea32fc40f0b5e197c2288b0d04da094421d89748ea716e4390871f06f20dcc39a805d00be09743a98729167e17642ef85dd21562d2c5a280cd0c56116455947538e6a01745a8473586f20dcc13046b38d661cb630f861d010d1ace39080730c3227348b188ce8cbf16bc22885ab161a2d1c59f85df087611cc5a284590aad180e59885af08a210ec2ab45f58e421c6c48a89130c3623fa0aec5bf0e3a1c6c371815d0dc116ce54d8a990c1626622bdc5b720960eda2abc2bf0e421c7454382918c32265c3058a8a80f70a44390871d13d6244c55a80a710ea01f403d8a870c1e269226fc9d300b729ac30d8a6480b3016c000805889bb197c2e244af8b6616b419a818489030a8407a447f8c4a105423bd0a5103911862c7870e889b272483189fa87b30e140b384a30b2e068a1eac2a901ed0ba62b385b4852706c40c2428b8542098210ac0110b922a32024c2f9009105be2d38450826f14342c985b4826b064c29587350ee104ae0308428809314440994045803603bc11480548057011401587210e3e1c7438d85b106f20ddc1b680490036008c0108407150624fc300823504f6172c50785f9239a473c2ea83df05ca180c5244049809204ac015805d026904ae022800d002604aa09ac71d0e36215c005404986f20dcc0248261058501263cc804580560114024805d00ca013e2d7837906e60ba2022c0450e3a1c6c38f8ae106f616c42d7837906ee0dcc0088015002e061407c82cf026e23bc43e8a291166043c5b88af10ca200b4562839b1505012638e871b10ae002c38d871d06f6))) (q (ReplayFast.packedGroup 6 0x2fc461a88ef8ec21b8a3eac7d511de24cc2f2892a906320c44b385e51299262e2d885ab09e2016c05285bf0e3a1c6c1bc836d04f211d4138844d05a2262c4b890b90efe20ec3c890e504820c1c37187df132f118c60b47df8e421c743ef498b8b56016c052847512e71c8438d89e713f218644fe497197ba135c5f2496d87762596824879092c7117c2318c0c90a321445ee496183861dce2db915f0ee5257e1cb845292b71ddc0df4951877618944a4c91f0f852516326895c927b005c0eb47978c561e5a49dc7210e36137a49cd08103cd24be3af87c2923f20a440c491590721dcc0df47338b5e1cca46ad0210f6d23463da8390830b475c1bd85af06e60612418c7210e3e29dc56985eb12c91f56390871f11a91d7e41488190c4d19fe33f893b182919fe49788d0832b2aec4f6861b15650576390871b0cfe279a02dc71b0b7e1c740ae86e300b6177418c8729167e17542ee85db032a1c6c2df871d0dc60c643948b9b0bba247a0cac71b0b7e1c7437183190e522f745f386e10a420c1c02785c10e421c7c2d5854108da2f7c0c8819508b2205c41890dc80b705743ea85d90bbe016c3af48af8e3e1c6c0438acf0bca29d23eeca370cfa2ab23e9c7210e3e2b1c33e8a3c80b7177c2d885ab00b613c401085d90e3e06543e988af0fba07dc0f68817109e1a1c48a47dd8bbe1f740f88939125e24ee60784db170524e640b887d0c361e5a497c4d709c22e223cbc7210f2d1f762e0804f001616e438f871d0b6216bc1bc837706e60acc0fc81c90fb9244e2638666915f1c6c2df871d0dc60c642ec8c23020a2ea23e9c71b0b7e1c7437183191762016c0828c2680b71c6c2df871d0dc60c642ef85d90dc2148418385ab0a8211b40ca805b0fa6099c0fb81ed10da205c4278683208921b660d91cb21b91f4e010886c80b716ac38d85bf0e3a1b842a0846d0a421b8c183804f0e42307c61690b7182a40a402d90dc8ebf1c6c2df871d0dc60c6437085ab169e2d2c23a8b45166e1d7c5a38541020a2d223afc71b0b7e1c7437085210e421c7c22c84190fa618ac41480870ebe2aca3fec61915591f5638d85bf0e3a0574371837906da22bc13d87d506321ca45cd8bf1123e1c6c2df871d0dc60c6439485d717ce1b84290804f0b8216e438f854117be064448984550ffa106415687d30cd220a48398bea9227008c436c04f06f616ac1b6886c8ffb1c6c2df871d0dc2148437183070e421c7c22a83bf0792437442788170c361a1c48947d58b7e1c6c38e86e30dc2148418383190e522e6c5f88bdd0faa24bc5ef47d588b210643e987d510521fac3fe8795209e090c5f5824d22aa2eea497c541123f04145f248af8e3616fc38e815d0dc62cfc3b0c3190e510b0e390871f0e3a0b0a0aec7610bb2177c2ee815d03e22d440ca88ae91a3309c26c8b9091671f141dd48af8b5616c427c8721182e30bc61a8b9509c218ac3cbc95f0f2e29c20aec7610bba177c2ec887902ba2d440ca88b303da234446588ae902f1c7c38d808712a2205c2f48a80923b2e340818c22922b19f44b0879714e522be2ee85df0bb21c8438f8c17185e30d44278c2909ae22bc31589138cfa2b1a468c5b10b5613e2459c5c1009e008400582b30bba177c2dc871f0e3a16c42d785ab06f20ddc1b981f909f2072446587dda25a00442638667059d1d8643c815d06f20db413d87dd16a2176c02785c10b7e119c0118761085d1f7643c815d11661f74468490796fe13645f2487d8e421c7c43e47dd8baa06542e0804f03220de41b6827b0fb923be2f385e913ad23b65bf80fb16c11f76390871f0fba30bc31588d5940a24c42f589d491a3013c2e085bf0b5611d421785431692040c59a48b386da0ddc172837906da09ec45948cb8b82150c25148b38b6216ac3ee8c3509f21132457c71f0e36021c56785e712c521f64fd892f0bce27e243ccbb30d6704045ca428584da1aca01ec237047200f4142486d833e036a039c37306360ddc039485f810e00ac42bc609057d21560818b7e8fff1ffc2db485185ae2e0a427c7210e3e213c80a8a2b0bce28b2427c7210e3e24ec49e85e51271207685f81e482bb057461047ef847e1d4e18382b682bb16ac1bc836d02ba17542ee85db04f611b43a9881d0baa17742ed8753009e1704390871f23a206440ca872d0fde20c630d8959156617ac532482192b2256c2f28948902f1c7c38d895112e11f761368bf28ea70de41b6827b0e422d2c59f8b4504da116431589ea82bb2d440ae85d90bbe1d4c3ee882103ee0adc18382450f2220ec40b8c2f22ae44c2410c7530bbe176440ec195185e455c3fd444d8e3e1c6c22647fb8e421c7c4f689eb0bca274a3eec5df0fb91fbe38f871b12a22aea3eec5ab0b6213e4390871b186a305c8ab8b9509c219fe558861b155505761bc836d04f60572226c44d0cfe19f433d89c68cff1c6c38f844d031619fc4fe47c1972203ec5b947938fa2189c3c5c83b102d057638f871b0b562fcc61a826d02ba175c2368c1722ae27b44f8867d0cf61e2686a81e682bb2fcc1368c350b721c7c38e837906ee0dcc1b68c2f02ba0c1c122879310521ddc3fe904f186619a48aa82b921762f5a3b0c04f01b6056c0ae47359862309c16c8c088d6742fc0f34425900616da211c7fb0b6d0b0e56d896b0bd629ea0cac04f0b82) (q (ReplayFast.packedGroup 6 0x1223c3c21306ca1eac4198786939f1bac37347b186ca169488f87b09397136c75847a78f4e0d924e4c3650f661ec24e2c0232281270e02e80eb0139206610381e4850716dc815881884fb09f41b58282932f10d41c64977a30a00f4390871f0bf6298c55243c7878e1cb4226495fa0921dd24a6c43517f524d63b981be8ff31fe42db4905a1421064290890509470e14251492b880a004420547dd8dc214845cc43c7878e1c7c38d87dc920f258c22c8b46920b133482648efa31a0ee2465d09308311fee320864914451fa62d885ab09e51f368c783b68f3346341c64785886210523a7c03d0b891d3600691508beb1c7438d894c8b3f00f438f871b0b6216ac81b43bf87ba0a06253838e84b70f741c541f385a213343c4415d8f4a1d3a0acd0f303cd01ce3f5874c80b713841dd404f8b620e64202403d80e6016c052804f0b8216fc2d5837906ee0dcc01e85d90bbe17740f981ed03e211d400582b3039208ec008800d04b61e64215896302b21e14138895f186905662d580a508ea16c427c892b06f6029489e85f5078e2ec40c48b90807b01cc02785c106f20ddc01e85d7120d00f602d803d12c6232c2cf403d80b609c42d580a508ea0db41bc828102ba01cc02785c10b7e0ddc1df89730f0a05642f1803d0ff51e162df871d0e360c6437143bf80b609c42d580a508ea0db41bc8281077e1f7c4bb43bf86e60db402d8271077e0c6c15a8073038a28421dfc15d0b7e1c7438d86e30dc2452c46583be878f1c7c38d83c7126a062a1e3c67b0d0e28e2039c0730bbe16ac02d80a508ea17642df871d0e36273c1e386e30dc2232c183852112c62084138886c878f01cc4e7837906da016c052827f0bb22714138805a810b1cb4410407380e605742df80850bae1f345f3408580e6057402d80a5009e17042df871d0e3616ac23a808512e605642a286e082b3016c052837906da09e41388963078e17540ac8c34878f24145f341598b56016c052847506ee0db433982e512bd021602d82710b56029423a837906da09e41b981591196021418d85d5056e0b442cf83c71869167e4cb805a878f27245f98789182d056602d827102ba16fc38e871b12c6056437186e122960efe183852121ba2f7a0acc05b04e20562039c0730bc60de41b6805b014a09e40ae804f0b8216fc2d885af0f0a176c13887d5078e0efc1e1800b1006127c8a7839b08be307c215859f09951e160ae837906da016c0528279009e17042df85ab0f0a11d413889c310051e162f1837906da016c052827904e20212039c6730bc60de41b6805b014a09e40ae804f0b8216c42d7807304e217843ea8803078e0f0c00588ef093e453c1cd84cb139602aa039c37906da016c05282790fd201cc1df82710fa901ce465815d0ce616c42d5878506da01ca4e8c37b06f203dc00680f4939f177c2ec804f0b8216c4202840b12cf007481948218e4220844b385eb0bce29924b3c7210e3e2acc2f48a66920b05742df87cda29630ba042c5ab00b6029423a837b227a02143ea8967175224142fa40858b56016c052847506f644f402785c10b6210142058011001602143e6880311fe2ea4482c18917191f361bd805b014a44f4390871b08c61f345d18b83031224124e6c20903c927163ea8c2e9387258c4b9c543085d257e4e2871f0e3627c433e89ec919705742df882b8e3a1c6c2a086e08f0b13e4465477f903620aa0aec05b014a16fc38e871b06f20db40ae85df0bb60a044b984cd04e21e14101895f089a2fc40f1877f10761e4487283070dc630d24afc15d0bb6177c1bb836d05c91e1602d815d0bbe09c44b980a506da0de414085db0bae013c2e085bf1386271c3c28c2d1006117c60f842f1316257a3c2c15d0bae177c2ed805b014a0db41bc828112e609c44e18785138f1c7c38d8be717e2200c4e589c692bf270c02d815d0bbe09c4052836d06f20a042ed85d7009e17042df85af17e61e1461687d5078e200c22f8c1f0856002c8a7895e90071c8438f892d13da179c4f547859386016c0ae85df04e225cc26680a506da0de4140871f0e36113416890b90f0a1e9440189c91396283433b85b693971c8438f867b0c3228124e4c71f0e3627c433d89ec938f021c50685e7126d270e02d815d0bbe09c44b984cd014a0db41bc82810bb6175c2df871d0e360efc3ea8be7185a113416881e70efe20ec3c890e5060e45fa4dfc2ad0cd125ce0ae85df06f2175c02785c106ee241c4b9498b8a8e1ca24b9c05b02ba09c42ed85b10b5613d4477c05b014a177c1b683790502175c2df871d0e3621f45f388ef185d241e11b8239001e0e5e00f800a82bb241c2ee867f06f2241c1b6805b014a09fc2d885ab0bba13c423a815d072e07c43968463089a30521cbc5ab0b7e170402d80a5120e11d402785b10bba13c41bc836d04fe05744b1842b0bb2259c3cb840b072e25c600e800a92cf118c60847dd8fba2ac21cbc5b1072e10123eac71f0fa92086390871f104125362a386e09273080c85e493392e22fc2495c7210e3a2aac557860b134520c638f8830920f16c42d584f300b624ac13880a506da0de414085ab08ea17542df871f0e3a1c6c35082d112e6241c0f3877f10761e4449986e3132e1c8438f89eb13da305c61785e5127124ce02d830721c9241e4838bdc925716fc38e871b1316) (ReplayFast.packedGroup 6 0x186434782d721123aec25ac5d707ee0f42173c6110c461bac37f86e4857b09b481e90430482093c12482450b6e1f6c08287f90fee108c3c59021087218343078625218e188c2088713093203fc85e81e706160b9c33e87a30f421e7c3f0879b0f4e0af42d1865709690d1626d84cd04da108c2db903d20421e2c852904304820914124824f09a6175c1fb903f079a422422a834489a7134c26791070e3218ac316860d1796411c20b51078c461a1c0f35101849a43e681e904321812ee610281be842308445dc9018a1d31c948554bb9849a2ee4211904921d242ac879c1031d8943a626b84db1d892ee601181031b4a272e138902c8423423410889cb1ea12ed600889d2939711642db90a5082a041421d8bb51e0d084684689cb075e0e1c2db90a5020a3c1c1088f570bae0fdc1e88455082a10ec5daca411a7908462db90a50a4a0414783903d100a410c21188270f1620045dc8bb50c56431c87487ed21a609241278415082e115c29182108a4b149422e8418a1d31ab454d868ca07f175c81f50d38c561fb48638249049e0fbe21c83eea18f09bc38186228fdb18ac12182410c26185419f82690abe0c8c1f7c43304231ec43f686af0f9217b42f7821107dd42d612084d704e237644fd8d4d216710ec84950af9bb227ec6a650ab88b20eea84ac4590765424e20a861d0c294236126903d2086206e1218307103542260118da2a08f148c82381e6a0eb429475984350926105a831c43520b3040c759504f8046369a826c26b20970b5c0f343458b6e429420c852906891dbe8118240868b108c2db90d12042429405981e708320d1416b852503270c2c0c9876f0f45411e16a82d30f6140fe1fb83d2a0731c941dc5037a0660eec7be5033886a41da815c5fd0bf20c0c814c50f0d9140660818eb0a02b43241204c0386fe17242e24ba9a11a10525d3c24d15092e9610290bc971f0c1c5bfc2d1056d2df61c8848d082d2dce8ac831905a21a3c37f80ff0dd2148420b84351cd5273e128843b139e2db6290841696c709ac1204b61802e10c42088a29094a1262419c33710652d7e1f283b8939f090c30b8307139d2d6620a8b3388aa2c861e883d7132d2c0600b85d1048e2c0410181d6960310c430683a907ae17c2501c0170ba210c451483a9094a0f5c5014afd87ce3232579c1051e452bc610d81d295c31aa432c4adf88b6425420a4a93861e0ad218bcfab1e6210d4294907886230c4418b457789ae3eac2bb85b70f7642945494add88aa41da4b9c5d112e52b668ac89fd05b60b7c164837c862f0c5c1be4577887610d46b58a411f550cf62bb833d05252b5e183824295a7085c0fe4ad188920eb2567c2b903a52b2e1ac81a2958b124c20c4ac3886a129c1c54abd8876037c03b4abb849a2a9255bc45b00b52ac61ef83b8955f135c26d8eb494031a3416881ff040617cc2f783d70c1a28041e84aad886a12a41c84aa78dfe46f2552c20f037d2a86168820095370b448ac4a9389120e42546c203037d2a161218a8383860c1c3fa4a81a08642745244a7782063aea53ac7450f2929c602f90b494d70f44533c3d70719296619d86fc94af08040ff826704060904529d0c9037d29463bc8795149129363dc88050c2d292e3958a49837e0904522c20304ce07f2520c05f002a28f61bf800a8b0f0dfc2c34a398d5228de21188270d1928b60818e9e9457041478b46318c62092430a4a298ba20eb2513c2cd13f9283e2e88017075912262448416941312ac32c4a038d52195430485ec9403115420a49fd86320ad24b9c01703b5212622d83b92126105241dc3b3107310541eb8431075120a621d8414904b004c8a84823820a3c6a40dc2b505722582408c2f505c91fd615c82b48fd70ae40e147d388b60eea09ac1a7026902b61bf80ac86c71c541b147cb807a431a3d9c06712e506a63e9808682eb06a40ba46b98e2e1ae235bc7170d6d05ce0d4817282e306a40b847058e261c1235ac7170d6903a60d680e881cb06b4072412d835604b2094c1ab02511bbe38a86ee8ed71ecc3b547a58fea1f2a3b7c7f50edd1d1e3d287468e7f1e9439f47458fd61d1239ec7eb0e791f9e42487e6900f206c4124805905220423a1c8290e85200641d88068e7720ec39d47f79072208a3f8c839100916de40085b68b4b1fdc2d247ed8fe216923d7c7ed0b490d963d7836493f70dfc5d34193834e064a073c1ad01cd118638d846093f31c7c88b4481836a12021d5c017075504ae1c1812a93d30cb489a4045801e0112025c1ad0095279e1bf8b5e93af144c59049d386fe4452419c71d22011eae39690e881f306d407c40f3836a03ca07bc1b501ed06060d8818087530dfc1d440f5836a03d20bfc1b102fd05f60d8817c830706c40c1442b870610aa0d1c1af0345067e0d7819e8c6f1c8431b46358e4218d2319c7210c650e9e1bf83a6875b0dfc1d6449f870a127a24ec38509390e961bf83a487a70e041e943cf87020f3a1e8c38107a112861c284a0884f0e0c213442f870610ba098c1b3026104ce0d9813288530e0c214442d870610b237ec71d0df91b3638f86cc8e1f1c6c38746cb8e3e1b2a364c71f0d911b1e38f86c68d8b1c7c36241a1835e0682386c71b0e191c2e38d870a8df71c7437d46f98e3a1be237bc71d0ded0f560da83d4842b0dfc10a40498366))))) (q (q (q (ReplayFast.packedGroup 6 0x40f44f980c50bbe099c10082d113fe2c5e20a8ac588aa187c8a084cd0d1d27fe3398785018a177c81e89f304ce07f4100820304e2108c400891f070e0ebc846843b13fe178c315910d0bde0f5c28286a907a2115420c86210a421c0425084bf179d27fe27e85c907ee40fc25a91bb0936177c25084a3096e12fc1de91dd09fa17241108ac489fb37444fd8d46818b1e14846903d0846410c4f98805123e209c06284fd082a105c29089ff048a0c1c17386190946133458acb7f0d1d27fe81e89f3082e14842db87bb04da46947a744fd818a108c810908d086a3d3c136904b1d6503162119021207a27cc821908d176e091418380c5082a1e8422a84b5213e3d5a062d03d20862edc1208251123e1e1484684310c1a1894311845508ba117c2088713018a12d484689fb1a8e42343c289fb16322c5458b8387075e1e6c27e8bc4818b09f459c8ce7167603141fb83f50c6645ac4ff4bc5a3e212ec8f740c5818a0f425dbd03d13e61e14846826d04e237245dd8bb7178a105c29084a1097612dc8f74bc5887627ec69e4785a11a08443c28bc51ed12f1e120872b103d2f1622c90331ebe40f42db89f3123e1f1420a843b1a8a00548e98f730c5618941388dce8f0b423410892031eaa177c2db87bb0f0a3d7c599cb3320651e162118801207a247c4f99043211a08449018f550bbe0ebc5e28bc7070e481412082511a8a00543c28f730c561e84312845508ba0f443cd83d70d5a17b2902c3870846209c400903d13e6423410892031eaa177c1d78bc5178e099c0fe820104060b4490284cd17a21a3434782510c3e1c046a28415002a1e147b986ad0f35481681f83d31ee60f5c886520384da423410885b70f76480c7af843520661e8422a8f731643175c5905203a11a0844136902f048209446a28245060e108c81092031b9f27ec6e7520396fe42e2900c45923ff10648fec5210946133485551fb9f52116402d8ed6a3f33e2c22c805b1d9147de2529052976b100c5da519d886a46728fac1011d6947ce0808eb29c8f391c07d8eb2814703ec63a409f8146000c04f51f18942127c272916aa3df45ac2da84eb09450b5612682d4a3db1b9c371835b08c147ae0808da6a3d3040479151e78dd21b8419886fca3cb3c8c8f1c1011da547860f48a56a3bf0cdc37e4e6d81f639b28eec2fb0d91476e20c91d98a4212828ebc4bd094147568b584a0a3a7172441c47858b920fdc3c283d0956f00840128dcf1ed22adc75c51c988b620e28e1c7270eed46fe79d81011de920e641c83b6a34b10d48d251bd8f7646928ddc4a1074a14842188416a37310d48dad03d0b6e27cc3dd91b3882e46c629091a4a34f13341dc51a5894212941c851a387f645ac25184a109d612f42da51a189d616d209ac57f0269467e72780fb1d75467681985b714d711543dd8a6aa32f1514250518f81f639128c5c5cd097e0eb28c3cdaf01f636626c7cda501f6363a762cec501f6395a8c1c4cd094546060808f1494e31334538517f86061b228bec595094545ae29785390b6945a6286849e8f0b11543c283a8a2cf00541d451658dce1bf41b3870ea2c715bc250515f897612828a5d09d1771450e25f849ea27f1064538c5210945084610885b714e21eec81e89f316f9445e81e85b713e61eec5be5063891a0e4282cc0ed01312e5e0818e9c955f422c1c64a7787ae0f42108c211211a4162538d08d0422418a500c0250bbe0ebc21a8bd1207a108c82189f3100a247c40088270a4a280435690d2948b116483b4211842242345228a7714e208448468a45155e29de2ec802507ee0f4422a8a7720ed2b1631b85f894ef1724218843b0752005407f8cfe948b42345228aaf14e316dc3e290ab224929165388211004a177c846903d13e6105422a83d107ae29dc21188010c561e8452285f094e32b1410880250bbe0ebc1c3837f211a10ec81e842317a227cc40088270a4a04140818ebb14021c5c356879b172e29c458a4f75804a177c3548a0097a340f4211904313e6201441382410486099c183820105a21a3c37f861f0c36445c20c4ac5842200942ef84cd2282115481e89f315892f3e7ba8bcf17a21e6a89ec7c5077144960818eb4954f108c2db903d104e42948218805082e090412186170a42099c18386eb04022a9c372511f820636a288bc5210dca44563758612a21b18ac2f8510782063b4a83ac22103f940662e385c4979703fc6334b5b80e61e52540c6c90bf51e9e35385fa85ab40f454087f885a7009481f4211a20e08445e5901904da41d408284230b6e40f43c58827214a410c4028417082a090412285210492093c18382e70e32186434782d505a60c2c3cf87a701fe2d6a83ac4db20ea16da883cbcb0422406421a82bd086a136c7595019849a43e45e5cbcb2031431e30a8611049e1bba5e5c211049a16dc81e90a5208620141208bcb212540de26b9036979710d43f0c0ff1ca90d163a387bc8423084488083450fc22f2c13684230b6e4084852841508b2411e8258eb497970e1c15e47e1868a2aba3d0c62b084616dc81e878b214a410c4028623082e091430886ff0a420c1c37586e48f37108c81e88010f16410c40290d28b471cac12044d380220fe48954345868a09b41c384230b6e40f43c58827214a410c4028245060e0af420a841708aa117c29082e70c56) (q (ReplayFast.packedGroup 6 0x1fb40628939000a004c4e7826d1536079a4e7c5b70f7640f491989f3162e105c90f825120c6352a49cc423204216dc3dd903d2466247c4f990430fda03144e7826d0482091c4ff845912722df4031903703ae080c54d81e0a06f16f40054939a07a27cc136891f208609044ff8455048a0c1c12380c5241a16e42dd85cf22820f442869037165224e40e950378ce6165427a49cf8b6e1eec4e7903708b23df45568e56a06f16dc3e29033206e3df24e7c423100240f491980c50702273c90f824704a2075c8e9c20323a6002a90fd03d246620144f9904304822c5c84949cf818a40f44f99233070248fc22a85b70f76201482185b90b760f444e783d700162c5c1c6921ea47f2c5c20a523d88b2105291dc7270f8547e65138df8a16b07641999134a12b16642364ce986ba034a5c5cb8d17160df2585c7470fad1fb63f6903d2466031400b85d106fe002c5858ce9048e09440eb8203043a425491b8d5100ba376a84ac105246e34ac02e8db899d3005c1bf800b161640f42db87c5100a27cc82185d10482099c13690931eae10c41d483d707ee47e485a8105212a3c5a585d03d246620144f99043002e174402f80631616091c12881d704060874674923784da42f2585c24104ce09b48498f57087633a23f6d03d2466108c40080c5002e17441bf800b0fda091c12881db03ae080c8e9923700ba2c2c0828d7b0c5617bc16686a91af92c2e58582cd0c5617bc3548d36a46f48dc0828e070c5617bc16686a91c1148de6e082cd0c5617bc3548dc2a3a704e402f8063161618ac2f78a270d5233d23f6c0c5002e0dfc005903d24661fe43fb8423100220144f990430482424c21d87ed246e017491d81051af6280c8e982cd1af948ee58591d314060b3469b5237a07a20144f990430482424c91987f90fee108c40080c5246e48e608280ff1b1548de7038a0323a60b3470447eda07a410c120826d00be1fb291ac6ef226720fc8994b618c5617b433d8620961733cc0318d348fdb40f440289f320860904849843b21de48cc2db87db0f8a0e1c06280630fda33c46798ce916160ebc2ef84ce8fdb10ec0318b6119e1133e81e89f30a4a108c400880520861fb42678bd0a467247c4f9904308be09c4918c9ff0481476625291d8a45f09ac906522d882e051403c522b897e28a27b4c5cb070a12d481f83f70b260eac1d484bb1ed1489e8f6835b244e1bf2914c4cd2307129424f4aa7a07a410c120903d13e6105c290823d23062a9a913c5a70e1d46862e8824703b60ae4218860f1452129432d46f18ba20e1425f83ab07ea27e48b58667093a1bc48d052258a8a128a681cd0301f63462911c45507754886005921f9a9601746eb521d82023b0a90dd087242a33a26e6c5cf1b99486614f8260a36710d48d95217870a358482b8deaa42b0e148a85087870a451a4fad08713ea03b411c5213833e036a908c333052e0df2907cd09096235f2599c5b70f762ccc7de4d058026003c6bd8c411b9e357a594c6e90dc615a48ef4b2796522c9c1be4acf8026356c5568d0494133eac6ad8fad00261aa40e98e650572282232bc247086a183c3068fab1ab63eb400986a90bde195c1018acea41b40f421190432042482e1208247241342140eb520787f208e2816c251205948162538e5ea4070b2454952018a2e04ca8f7c2a30c6d3d5e2ec8f569b9b0b346e651d5a06610642948f22a3a7005c2e88dcca377421c65d51a588b6105284fd087194542268a88d7a9eeb0f7c6484f738b6e1eec18b8d2f1e4640cc22a90871b9e3232244c5b70f7640f44f99033091211541f38c7b210e346a244c43509120e2a4fbcdbd1bca14a44fb4b7d96fa37925b0c37f002e3dcc5b08f74a08f135c1dc4f75802e17441bf8f731076447a7b9c4d722a233b27b4c4511ebf27ec2394b7d886a2df27abc21d03f9373e1f389969b9b076c15a824715ad2f3e17e8238978b0b341594bb7904a33aa59cc16900f12c5e21d84351a96375c58ac01320ad1e6e25890528f0b094403b42118b9608c41fe85fc818b03148468211207a16dc211904313e6247c3e290210f0a480455b824113fe117c3cd8dcd0042411c7a8479b8f36412c8444ab784da09c43cd8dcd00423d423cdc025004637223c2cab71eaa168e13681e7171e09120d2c5a30fad03160d285b70f7640f44f980c50f0a42343cd8415082e116429091a51eb91e6e0d285b70f8a40f44f980c50f0a423421a92011eb9069681e891f13e6410c062908d034a0904128879b13ff10543068624834b40f440289f3018a423413889ff082a424c22c8251034927fe21d82710b6e1f1481e89f3018a1e1484689ff13f648046a049ffa40237323cdc45908be06966e689fb1a8103164ff81a5018a177c846903d0846410c4f98805123e209c12283070f36105420b84550a42450417384cd0c322c524ffc0c50bbe099c10082d1207a108c4f98827162e0694846879b886a391a27ec4350846200481e891f075e18ac88685ef07ae14141e8879b08aa1c0431041a5a11a40f482189f313fe090412881a5082a1e8422a845f096a13f20d2d03d208627fc12082510846209c400891f13e60e1c06285df075e1e14846860d0c4a188c22a845d08be1c4c25a83d122820f5c1fa84cd09fa17b47ba86ad179e1e6c16c84bf034a47524ffc423104e) (ReplayFast.packedGroup 6 0x91c128861103ae076c2aa820305fa0b9c2bb86570d5a27d46a946ad8d5217ba32bc6110e2a3e7c8638be9221a17bc42285050fe515de00b8dcc85cf19cc59e8ddd0de217bc3548dde857b1fe43fb8423100240f48218017086210ec91582bd05ce090c8d08b011f3d0b9e00b8431145212949158307056a27ec15c8d5315c2355215ecddf14063772127c0c50fda093c2e582bd0bb208747ab82670aee10d481e85b7208627cc402891f0f76091420b83070a420b9c314838d07ae17f22bbcf5704ce1a2c22c86570aee3ea2345d03d208627cc48f92308caf3d5c133821d0bb2172c3458435206616dc53586568d1708747ab82670b9615dc32bd03d0b6e410c4f9891f0f760904123825113fe075c22c8ace8aef176410e81ff05a23d5c13385cb207a108c82189f3123e48cc4138241048e09444ff81d708aa004c8a08ceb099a09d434686370f4d149615a82b309fb0c1c1689026899f036c06983ef853603e215ec0c5049e172c81e85b720861eec15e83ef2066115422c84fd04da09041288b21099e35a227ecb211f150fbe15e903d2086031412785cb0fda3e04136824104a2133c6af42bd857a10d488b42bd8b6e1eec81e891f13e6410c062824f0b961fb41f7824104a227fc22c82bd1efa2b3c90642bda07a27cc1f7891f208609044ff845504a2031412785cb0fda0e042eb9141099a041415e8f151a5a133e009920c857b40f44f9891f208609044ff8245060e108c413880517ea40f491980c5036e0af458b43ef8846209c2db87c5207a48cc4f9824f0fda031413683ef08b23df42eb8ac505a204148ac8f1487df0fbc7be848989ae0eea1f7c381247d0c5e76180fb1ca9093e3f6824f07de122421a903308b20c5c3d084ce862f40cc22c8455086a108c41385b70f7640f4919880513e6099c8498251099e373c18b8df5237635a2267cfd90bbe2cca244c3ef0fda093c2118801207a247c40290431f7a30045ff862b091218943d0845508b211748698fa90d5a177c53b85ec89132ffc60085b70f8a47ec1338423104e40f44f985df040207f41688203158a13f420a43ef8fda093c2db87bb207a48cc40289f3208612241f784352066105c22a84cf0f4209140a68f3a87df108c40085b70f7640f4919891f100a410c0628fbd18022ffc7c08de90c5609b431186250f4209043808459086210ec86982471abe3414356805d07dd12263f6824f0b6e1eec81e9233100a27cc2928489086a40cc22a8459099e1e847ec4489a07a247c7de8f81091218ac13690708a4b1fb412785b70f7640f4919880513e6410c06283af0702122421a903308aa133c3d0824104a2341484444cf886a099c13690931bb63e5c1288dcf213e3542244c423100216dc3dd903d2466247c4029043018a3ef46008bff1f0237a4315826d00c618943d0824108ba10c421d90d3048e357c68286ad07df02742f780eb041232ba18bc5df158a099c550424f8fda031481e85b713e61f143dd8939049e133c00783ef0aee105420b84590a520c5c6468dcf1e450fbe06287ed1272093c267800f002640f448f89f30bbe0fbc2928488899f40f491989f3099e09443458657082a105c22c852913ee0c5c7b982670f41195e2db87c5207a27cc38984350cad1c4e58e91d48d17133c128903d2466247c4f983810bbe14944ff845522821334082868b0f4234d482b8dc08d1710d47938b9d173e2802292c5df0846209c81e89f304ce07f4100820305a22b1420a860d086a40f448f89f30832188429487131e4e2e7427e44cfa07a27cc2db87c5100a410c1209093086a133c292865788b22bca292d1d50832016c2948ea0899f40f440289f32086090484984350846200448f85df17a213348a083d308aa0f5c20c8b610a523c9a127c9390b6e1eec3e2903d100a27cc82187ed018a093c29284cf0aef10ec58e8ace8a4b03143f68939049e003c009903d123e27cc2ef83ef13fa07240fe8267091327fc22a914107a20fae286840c849f1fe43fb8423104e200481e9233123e27cc06289cf155a094412789ff08b214943d085771bee2dcc03185c30015093e4e78aad049e094412482470ff21fdc21188010b6e1f1481e9233123e27cc062826704de0fac20a845508b21cb430f86571536108c413903d24660314347868b09b615dc354848923f1195e6f28bf7144e018c06a8ad9054a28221f5c3eb08b21496513865687d7183429284190c42148437f83eb0b7e0c6437443eb83fa080c10d83eb163b135c8554aad8b6e1f1481e891f100a27cc821824104862ab484983070b7e040c21a8b7d08b23b4a4e7c423104e40f4919891f100a27cc82180c50702177c4e78251163a09144ff830708aa45042668bb717eb105c29082e70c322a6c3474bb7886a002c0318bb6963b273c12885df0702108c400903d2466031413391d303f9133e20a8459159e0944849824087df177c1d7903d100a27cc821824121de424c21d84351ac22c7426743eb886a18345fc8fab17ea32ac88683eb07dd2df620c85210dd21bfc310862b1f56016c76c4aada07a20144f9904304822f4484984d709b610d476949cf8bbe108c400903d100a27cc821824117a2099c84984cd09b607f421a83d304060f5c8868ed89273108c810903d20861fb449c85a30b6e1eec0828f15155a38ca49cc4232042))) (q (ReplayFast.packedGroup 6 0x126416187ff0ff216dc3ec880f214a1844309843108f6487c571824904a20e2421a8439163e106422a85850b4a286c472893f17f600a486680e905ce03ac43b48e5807a0de41bb90948713178c1eb82c30862487c390871d15aa00f45508bfd07ce0e2457f8ac1003e0f4c266849b248e306224cc5eb0bca0f5c2f1803d0b561264218860f247e4314472919b17ee2ff41f3844115fe2c9400f83d11a0a17125fbc4250b6e1cac8528bf70481466e55085b7086a429480d8bfa91cb1c7438d85c311c9431661084351815126683c8498a12b0f4454cc01f2335126661085e507ae16bc54c844b2482481c252803d0e3e1c6c354864f183e1a7c34e84cd14423064862849894431c8438e871b093628843724a998bd617941eb85e3007a1c8438f871d1532254c3ff921f0fb22a845fe83e715fe007c1e984cd248e3064268849b0cce425460f52478e3e1c7424c8ddf248b12943338c1ca487008c1e852418b5e44ac1d2801508a12b8e571843515c948fe39083a91286487c4934a21855a2882918cbf9207948ae00883a8a32700f48c98194a44300f422a91931559487e43783a8a4371fdc3fc5217838a0972906d155183921be1bc837710dd481e60e91fb85b2306407f8b68a3f32f6c3948c0aa3ab2fac3948c32a3a7081c0f151bb971a03ec5b751a787ae1c7c38e82c30bd217944b75193a2920f42896c017001543be4fd827ea1b718e431d8c2d09a2308a869cc1f183a29be31c85b694db30cc6aa85b692971c8438f8a6f1296179c536492b8b6224aa863c5af0b56126c2a450b38f6a0e2a406d0d7101942be16882b90565427e37186e10632152a0d2c1a5082942563548c1ca127017413f50898702452400548a3803e228a494c7210e3a24a42f389bca0e30de41b6827aa06f00f438f871b234e1a72813c6390c76167c6134f9f831202ca7cbc24b04812476268891c9f1f11e45f24f738b6216bc24d84c49ed309cc0f14ddf8c76129c24c4ddd803e0f4a6e6cd551865200e22f88029ad3007c3a64d6196ee03ec5ca4d558c7218ec61a84d11851354e82e8b509a0b41742394c0184da078a5ffcc01186a1344614863b17fd300631c8bffa2aa30ca5fcd04313e609145fbc72d0831294e529824297eb073c15a49d187020de407a80f713a2017c1cb4041808203e2506c7b5071d1a3e506868e97d341f43ca4195955a1c8438f871b03292f46614810317292ede6148bf3173f18ec1424b9d8c32281a506c77f0ffd19c62d7837906ee0eac33880ac926f048c38f871b141a021c1bc83770bce179449b920713b52dfe61184a718552df601e86550e421c7c1bc8377046e44b41fe85f896e709c45a64b61812a464a5a1c02504692d068b881be967b108c40085f29667018c0cf4b2188b2436c20a447d88be11f258bc27104da2cfa32fc65f16a12c0639f87c695f300844fd497f8e421c6c4bf4af38d3a307a56cc521060e1b92567c21b13fd2b1623c8c2c955b1cb4390871f0e36281430c8a0c9543306c60683dd17f92a6e8218641207929de38e871b0f2a4294535c4170a421b82514cc1718160f746174a098c3227824bfca010f3a25fa501c37906ee0dcc1b68b2b16460f7458f4a018e5a1c8438d89a50c3626aa3a7c3830e9d27fe00e81fc810b02143ea493b8e421c6c49d872d13aa18644ed49f78ede078a0c8c0210321273e1ee89ce93eb46341db49cf8f320eda476c37906ee0dcc1b688ec914f00f40fe8957114e24e24abcbbb179a09b43ea493992722c0c1038af8927308141078be6914f003402a483b86f2255a2b0c05d0ac120e617d86ca8fdb001c00180f501e60a9402b47a78ae20cbc0c147138aca153a380c01707511bc619c82608d570a7431b4657921e04f44714655804a08022bcc27d04fe009414c81fe857b144c28583cc84df09bc06282bd002615e4136903d208609041288d028af309bc18b45778c561854293c80520790bbe22f82710d150b9e5a08b430b690af6137824f018a40f4821923305ce090412882bd0b9648341c29220857b40f482180c5049e09bc1738245060e09041288247084620048109233123e0af490b862b0c461bfc177820303ae074c2dd85cf16510bbe0f0867d0bdd0af6062824f04de0b9c81e92331f060af43d042e7a07a48cc40289f3070a09b415e909304a2488215ec385162d09be062826f0d16116422f82bd002e174481e90430482094490690ae857b031400b824f081e3da413780c5002e174481e8423208640841208245048e0c1c0eb8203057a2dfc0f042bd84de40f4821824104a21a2c22f80c5049e0af43d08ddd13f6354a137c2e704e209b481e89f3100a09bc22c8dd913f6353412890b284df031412782e70aee1fe43fb85b70f8a40f448f880513e6410c134827104de09b400b85d1081e106420a8521086210ec21c843314520854915921b094a12dc25d86572342090c87783070de207640ed822f21f6296437286ff0c42182432d8655063a0bbc3559095114e06ac3d885790a4e20ec78b46f18572477c32d86e50c121bfc310465790723e3a2bbd03d100a27cc138826d04ce005c2e882bd082a424c22a8459048e09446ec81d703b6353417e89f485cf103c062824f002e3da4138826d04ce174481e8423208627cc4028801057a1054849841708aa117422b861d0e5a) (q (ReplayFast.packedGroup 6 0xb6412e8bc3089609344ce89bb0c1227021e5c639007e0f5c2f1837906ee0fa4556863107962a6410183d7007e00f41f48aad0c62178c1e987610402213431585ef1016429420a8431086a487c603484d8e3e1c7438d86670cd2126c15686e48ec316ac1bc8377046e08e4239800f210e45548ea43cb89a200f41bb836d102e1a0c340884f0f2e0f2c0fe82e48c63178c47288208933178c390871f0e3a282c50287d50c12182c472845503490fa601e83810e3e1c7438d826722920f4c1e88455137e0d2c1228241060e094412686e50936002c3338bd300262cb21a5c7910f1644c2147c71d0e3610942db872b214a091456c8418849300f41e985b10b5618c20d6c639147100fe0d6803f0932179404382490afa0f5c2f1871106f20ddc1f48aeb17fe2fcc1a582391612469c2aa828e8697308401e801f06962b741e843e98a421c7438d86e507d21d8426883190e522e6c2948be48ec30c643948bf122aa1aa48ea43e98ec22f7a1a5c4310f5a4312147c42521ae14142f583e90fe642f40f2884d06962d9a0d6c5e5007e178c1bc8377046e17ac390837304ba249c1eb836d04f609344ab419786f20ddc1b9836d049a2f5a01fc4990bca021c124857d0a0a17ac1eb85e3007a1c8438885ab06f20ddc1b9802507a200fc446823b04ba469c0fe89270aaa065c574886300d606b4241828f0b4a286c07280a508e52236446826709320f5c01e802507a211544c48c2117fe1a2a4c4c71d0492148438d86e5060e223424c83d7007a00941e8826708aa179412287910f161892446c03f09320f5c01e802507a20924290871d0e3616ac1bc836d08e622344c486e50006004c07c80d10632067a4c4c499004a00f410083810492148438e871b111a1b944bdc37906e60ab400581db00ba0982446c3810c2300f4891403f95c60f5c2f284990702009401e861107a209242d5898903fa00fc029888d01d611ca446c379238203d201fc37306f20974043857d0a0a1c8438e87110b5e003401f829315d2219c4de897b111a231c0d68483051215541a582f306521ec24c4c3d70bca17ac24c8381004a18441b9837904ba2b8c04382490afa1414390871d0e2216bc5a7800d08a22ba44de8927111a266c2aa81e9035611ec3f98989109a0d1c5b3c67d0e092d3e57183d70932009401e83d10b56014c060847295c70f5c24c8381004a00f41e88ae303fe195402189bf00152ba6126825116312b8e1eb8499004a00f402483d2945f19d40624a038b5e0dcc02e8063030526fe2d580c708e518c623c84f48c23086c00781d7145e076224cc2490a4200f438f871d0e36126430886e50d3e26fc31885ab0e361264236803d0e3e1a7426685eb0bca0f5c2f187210b5e307460983dd07ca11646038b0512b2254490f894184ce2dcc83484508c6318c43eccb8301f62d9a318c5ab0c221c6c38e82490a421b8423685eb0bca178c39085af06f20db41f287d915fe18c4228905d168e09fc483883184e227aa3ecc7210e3a0de41b987d91062104455a89590c9e183c50e9217134920c63908459150d1f6621884590d5f1c8438e8ab50c8241da308c4990bc60f5c01e871f0e3616bc6108a29182e0dfc1f28b0900220ea421884510b8a1a742668adf1aa512662f18499145230d43548c3305b22f4224cc71d0492148438d85e5010e1b842e184990d5219d43088c13181a455406246118b8612641f283e107ba179404386750cf61abc2d5846d0e3a0924290871b0dca0c1c28283d70bc616c42d7842508461fe42db872b2092203c85286110c621f4c0628243048a1c041288267127e0b9c8348a028c630f5c550922b15fd1846043857d0e2210c491e8ae50c2218c430a87030aaa0c9c3d844998b5611b42f28087049215f428287210e3a1c445748c1f182a42dc1f0907f156a10c42aa847f0fe60d2c42687048493179404385af0b56092433a84990fb2307c60a83dd07ca3024583837f20fe10c4228846d216e11fc133827120d22d3a3ecc4990bc617942f583d7007a1c7c38d85af0d3a13343ec89411452305c92083e5218e2c24418921f0862114456f8b511443006c4fd4941849200f438d871f0d3a1a7c24c85e50e421c742cf847912821b9456a82ad06321904334872917d525061eb849b0a8a490439491f907ba2f72498c00f0eb11f6601e871b0e3e1a7434f83d718422a84920859f0e421c7416c849b144230743278ad48933179404382490cea17ac1eb803d0e3e1c7438d87d9183e1a7c2688c190c76307424c86688fb309242f280870cea0f5c3ec8c35126225046188d0508aa10643eb872b0e3a1c6c57186e5060e090c126915517a934162f1803d11ca02161e8914901092b8e01e85b10b5611cc01183d3093613d24a0c0870cea178c01e87210e3a16ac320863b05862b5461388e5093611cc01183d29263021c33a87210e3e1c742d792410cce112c8d58c310c822a7a3ecc2490bca0f5c390871f0e3a16bc3ec92410cce112c23c88770c82190c560487786f20db413d8721180e2fac21a826d13c11f6601e871b0e3e134434f85eb0bca0f5c38e85b10b5e132433485b10b5e1344264849988f20e262f1872106f20ddc1b9836d04f64554156825d046e2504493823d126109262f280870a0a0f5c2f187210e3a1c442d885af0b560de41bb837306da) (ReplayFast.packedGroup 6 0x6ec02784590e5a0e2488185d1129a205a1c4c7210e3e1c741bc837304ba2f0412689bd071226ea027c40f037616ac236862b0bc618fc390871f0e3a0de41b98ab515661934320864f155240f450e804f123e208489881cb04ce09742e9897f073e183c54342698e3e1c7450089a70482410c81e86411351039601e87210e3a16c42d785ab06f20dcc1b6847304fe06543158ab513d609a458b87eb150e10cc21c843b086a183c173897f07d2097407b85d110ea06ec07280250ea207f441f81c5143a193c19286ee8fd718ac0ca871f0e3a16bc218844b0d1a2d342e68667007e0e4c49d46af86f20db413f85ab08e60ecc21882710349180e30787aa8b430de41b982610c060ece13887de87132a6c12041bb871206ec02185af0b5611b41d984510d5e168440b46af86f20dcc13085e30e4216c422c855709e2209c20543b38b5611b41c483b30376010c2f185b1002a1abc20583a908621faa418c19113f51fae390871f0e3a18ac53d8a790fd62992357c72106f20db435788270c5628845a2827f08be20c2413c7210e3e1c74315845915662ad43078641207a247c1f49130902f1c8438f871d0c562a7454f8a870fd7190439687a122ad1abe357862b0d1a117c5108b448d1b1c8438f868c8d5f1c8438f862b08b21a363578ab2871306ec1c485e30e4216c42d785ab18261a3420587eb08da18ac22c8a87128211fa3f5c5e30b621a3420581bb0712304c390871d0b5611b43158459156a183c1f48bc722611a361c481bb00861a3460944f18c56116453243b383760e2402185e30e4216c42d7844b080a0ecc26684f1180e10d43158a5c89e316bc22585b10bc6101401e871f0e3613c43f584f30c721a748d544f38e3a1c6c81e8bf72086148412183070dca43121d9c0430b5e112c2d885e3080a0e240dd84f3102e13c421a8bfb0fd6209c1d947eb8e421c743f548278b560de41b68639235611e4236827b12750ece2118bf7209210441d944f18e421c7c38e837906e629745308a5f0fd2193c2f3898f09e2284a40bc3850b62178c20287210e3e0de41b98c13180e10d452e8a5f0fd221242f3898f169a251c12e826100ba064444b44f38b62178c20285ab102e301c21a84f314b5205e81384230b6e41243dd83b9181e2b0c5fd47fd8e3e1c742d885af1225126621a87e88713010c2f187210e3a16c42d7838909320b6422584050fd21fae306860f14f51fa6390871d14ba182c530479796221d8607d8b0e89330e24126837906ee0dcc1b69155179203fc5ae43898712010c2d5846d0bc616c481e90430482099c1f4840b12750e2638f81bb0086178c01e871b0b6216ac1c48405081611b4315808707d209043c888010f1617b48988675216e126434e43e9807a0de41b98267140209741308acf20d22c5a1c4c761007a1c6c38f80430e3a19a41c483e9182a1a740dd862b0e4216bc24c844b17f610d452e4761808606ec346c7210b5618ac22c846d14c913c690b894689330b643f443e98e421c7c38e85b10b5e16ac33986810cea29cc53c8a7f09e2182416c844b14bd0e2638d837906e6205c90b89948377010c2f187210e3e1c742d8837906e60e2460f83e90c7a18e460c8c1d05b24554334866717fa101412e8bc30572129412681bb1322179c4c943e9981a0e2460f842320922004021862b010e17b433d83b8871330340219037007a1c7c38d87c721ae1a7c1688479203a2f7a137c9ff17bd010e021803f0b560de41b6846d04de11e413d819484df010c2d5826f007a0fa41c285c508da00fc24c84cd09461b7c2a282b7099a0f5c390871f0b5e16ac1bc837306da065413d81e9102e20841c4819f0c322e8c48c8a55027a06044744499808616ac01f87210e3e16c431584f9158d0fa6021803f07ae1c8438f85b10b56167c278846d0cfe2b1c3fe88ae87971c7438d85af0b56427a1c4c3d70f2e0ec4410426f8086178c514837f0c21010e1eb804304de308438f871d06f20ddc1b9836d1a0a11541c490770f9e2ffc6e6909d17ae065c3f5866887131054610426f984210c486291670ea9092601283d280870f5c01f804304de16ac8c9847300460e24124862b0e421c7c1bc836d04f6281413687210e3e0de41b98be50c762fac8aa825d177609344dd4389807a16ac8c98473004618ac910903d084627cc48f8801226217bc133820303fa09b45f2810517361054819843b239a290458d426f8b560f5c01f919308e6008c0218c19244218ac2f1803d0e3e1c7438d826f183e0f2c31d8c1d08f245545ef90a90d3e0e2433443cb8c5600f481e8423123e200489885ef04ce09b410181fd17bd09be31e81de808700fc1eb80430796077e01e85ab0c5648848c98473207a108c011891f1002209c1e991310bde133413382030d1a07f40ef8bdf206609ba1e5c62b007a13440218423100240f448f803f07ae16ac2f782032442464c898847304ce09b401181fd17e1010e2688381007e0f5c01e87210e3e1c7438d85ab06f20ddc1b9836d07960fa4315919315b611cc32486470046288c55f83d309362e4437282ad0632290c394819f17e2246410081ff023626fc455800b008644221f4c4d1183e121c01f83d70e421c7c2d78c310e6a0fa416c84350932112c15f861b15390f2e01f87210e3e1c742d7837906e618e41e58c1d22aa)))) (q (q (ReplayFast.packedGroup 6 0x1b8426891510a950e2613780950b761c8438e871b0b620de41b9825d115e1b843718521060e2084396886d049a240c11f87950f1e410c852909d071240f448e81c30c92244c60e491d8e361c742dd88af0dc60c1c410872d012a09bc436824d047e410c37085210f2a42941c4903d06e60de412e89030e421c7c2e485cd23963074315864113750e261b9837904ba0254436824d12061cb422c8417086a18245fd85cd0712304a436cbc308b22f02410c26f06e60de412e80950b5611b4390871d0b5e20844d48ab50c561834545844b0b9202e2410c26f06e60de412e80950b5611b42d7886d0c1e155c22583950b92208405c486d8e361c742dd88af0dc60c1c370852104de0dcc1bc825d012a16ac23687210b5e28044d2862b0c12155c22585c910d922be04a88af1841244e2e3840523962a84315899092071c8438e8902915f455c4574903805618644de48af84de0dcc1bc825d012a16ac23688af032e2802457c26f06e60de412e80950b5611b4390871d032e26a44d286090349229e24d82ad0cd5225e156888d804a07fa146c7f10ff1031e063800a84df02542d791030b96173c2e887210e3e0a345fe8c1d183618ac42788790c1e09bc3208649137607445114879983630745fe87210e3e1c742d885af15b60b0c3548405183e134460c84c5094e2b02137c0950ba22ff42d791030b9e30742e58c1b0c56213c2dd803d0e3a1c6c3078c210dc21b8c18388790ff240f43f890430bda08fc1f3826704da09bc57f4879812a172c60d85cf183a174401e87210e3e1c6c354864f0c9a307c34e8f73143e07444d7484f8e421c7c2f38a9d12a6190432685eb21650a3604a85af2206172c2e785d10b761c8438f871d0e360a346158c05086a0afc42a90db109e30b461786e110ea2a7c54e88490cf63dcc54a48758e361c742dd86e10a421864431d0a10825215604a85af2206172c2e78c2b0e3e1c742d5846d23962a2c20a90a31511213e2e5891c851b173c2e880950e421c7c38e862b051a10d4603804f109e2b6c35491ab109a302a427c4350ba2173c60380950b761c7438d860f218a1b84290884d235618e45fb484d8b76025426883ca851b18ac04380950b5e440c2e585cf0ba200f4390871f0e361c442d885e7153a254c17885eb14ba10144268ae707162a3c280855b051a30c435a869d106e4044543858508ae1fca146c2f10e0619d42bb8327051a48d21c5cc070b6216bc25284c5071613443dd8c310cea16da426c7210e3e2a742d885af0d522124320864d098a1fe4268908b07163022424c7210e3e2a743268a8e8bcf1c8438f871d153e25542f38aa290571fa44c747b386f20ddc00f8b428e6717a40df472f849a2f52359c02b0e421c745ce89ee8beb18ac611459f900a18522a6c0870c1200aa1cfc4a50cd5025604a871b0e3a16ec1cf86e117a10e7e2a6839f012a167c61a86b317b230a431e87f9207a42748218197150617d2359cc290e421c7c2d885af0ba2173c2e58c0b098a30cc61784a70c561aa455f45f5832e090a2a6c59f012a16ec38e871b0b5e16ac2a686e3131617d43598be5205e0c1c04a85bd06f20ddc1b9836d048a090c1388251049a2d245938bc900ca008444b46b3820a040c5bd45f58bea18f40828bb08beb1c8438f837906e6309c31c8c250b8e173c611825d179218ac12680870cea26ea2cfc0950b5e16ac2fa854d00ce025438f803d0e361a7c16884790b3e2fcc3598b51217209cc3c090212086108c1208bff032d1ace2de85bb007a16bc233802308560f440058431072a0f5c6058453071a453c3dd88488beb02544c5847910aa3e3a1ecd0bf21710e7e2dd85f486f7006c84340958f6616ec01e871f0e3616c42d785ab012a061c359862b0e5e019c2a183d902c20dec25184a108ce133427c839f08f21a7c22982d10126421c265801b0b8e173c49f8b03179a30445f38205023d1ace04a81870d661cbe2dd882b10f11ace3d985bb0e4216c42d785ab06f20ddc033854307b205841bd84a30942119c27c839f08f2114c838808d01a2132c00d85c70b9e101c11a893f12ae24e44a740958f6616ec39085b10b5e16ac1bc837706da1acc04a872f0346067c05f80cf08ce032c2a183d9210e12841d18733001a004c20384cb0b8e08ec49f88a7129d1cbe3d984550b7620ac2d885ab1766150c1bd84a308ce13e423c8c17172a2fcc136884c812b1acc2dd882b17661cbc30d862b012a1ecc2dd871d0b6216bc2d580670a860f640b0837b0946128423384f9073e11e42299071012e240c30588f0812b1ecc2dd85b10b5e16ac1bc837706da068c0cf80bf019e119c065854307b2421c25083a30e66025400680130996101c2e38bcd0476093445389208e5f1acc3d9871b0b6216bc2d5836d010e00ac304860b057e106c20f872f0346067c23380cb210e12841d18733012a003426584070b8e24fc4ca472f810e00ac30482bf0c161c6c1bc837311fa097413080970b96058439746b38b7620ac359484d8e4224044a8907109c211e461a48498b8e29b21bdc5bb06f60f66033854308590dee2d787b3083612841cf84530946107c2de837b0b560db40d183d902c2024c5d5913a907f062440bc24516b602ca3d9c5bb105616f43d988788fd709fc4bf475180c21114215404f8c5616bc2d5840f08da) (q (ReplayFast.packedGroup 6 0x9bc2d782530b9a171c2258a9f235619ec8628ac9073a404421a82c31809094e01180a5012a1c8438e837906e6077c54f82d504a601ac21d8265178609544de42d58e3a1c7c3908adb005602542e991ab0c0219ec1de8ac884a7008c052871d0e4225ac38f8adb0056172412983f9077a2b241cf867b17aa083c58342538b92008c16182e683bf02542d7845108960e5403585c905860e7a0dcc085071209bc04a87210e3e16bc0ef844b04a606e42e986010c62021c32986b3153a2a1c1de8a950cf630c432082d518691ace04a84352356301c31c84572189194e01e87210e3e1c6c2d885af0d3a13441de84c515662a1c55484350c9a301a318c60b0c1202542d7844b0c6106e612980950b5e077c22580850372182c3048631857e158630d81a48a031b8461741b98b8e0e240dc884d0e361c742dd86e10a42021c12980950b5e077c225808504de1c8438f837906e6140430791ab08ae19d412e89ba8a03021c390871f153a254c20987cf13e6422c81e8675185a140460441b9810e171c04a85af03be112c13787210e3e30bc60590c517b22a744a981b90a0317ac1c6425387120254129884d1841094e0ef8095183e094c610839d812a171c60d862b010e16ec390871f0e3a1c6c37086e3073a18f434186810cea306452188a7158d0e7604a8c1b0c5609bc0428389007a16ac81e87f9123e1fc48988267073a18c4239802303fa11761368bde873b025460d803d0b620f5c20685f113fe42a45ef4253812a09bc5e181df17fa0e24390871f0ba63074869860112061eec1eb88af0c1e0e320efc38904de0254390871f0b921734129839d1786306c60e8c211206213460f86a912d224740ef439d8b9a021413785bb0e3a1c6c1ce8bd318661b843718521060e09345f48242873b09bc1c480850b921734129839d012a1c842d5845d1aaa2f6481e87f9123e1fc48988501003e0094011893908e62562280c267007a1c8438f85b10b5e07f45f9820712d21ab43268c3512ba1344264445d8b761c7438d86e306321c6c38e85bb0dc61b8404a803d0b5e16ac2a5872909a2115c31c843f112e2fc222bc71b0e3a16ec3ee443f8e421c7c3fd439d9856436c61782d58e361c742dd86e3060e1b84290923084a717342e48085071202542dd871d0e3618ac3048c1b1856436c61786e10a42218a042c389007a1154129845f05aa17241ce80850c56215c5a58395248502161ce82d50b9a17241298455071209bc01e808500460f441ca839907f2115c4fd843f18562cac21d8848887f1c8450889fb087e2ba421d899a88af1c844a9860f1422249a042c39d05aa17342e4825308be11541c4826f0e421c7c59d8b4b169a02141cc83f912262bba1cec2d50b92094c22f872d08aa0e24137803d0e421c741bc836d00561acc30c914912d60f441ca839d07f22a7c21d839f2112424c21fcb19041e2bb21cfcb4b05cf27ec59542d5812a1c8438e85af08960b5415f839f0c322a7a16ac2d50b5e094c22f8455071216f42d885ab06f20ddc1b9836d086a10ec1738c05163e008c2b08084873f02542d7844b10ae09bc129872d08aa0e242dd803d0e421c7438d837906ee0dcc1b689e122920f441eb839f177a0e343dc89f314d62f621cfc0950b5e112c390837906e609741c5c24d133506e6178863f0f721eec40285b70c2a19d419381b9142e1994547855b0a021bbc8bd86b485ab02542d7844b04a60e2413787210e3e178c2e3860107fa0f5c16a8857012a16bc225845f08ae117422a837906ee0dcc1b6838b177a2f4c21a8820871702542d7844b0e420e2c21f895312ba10d41cf438b810e02542d7844b0e421c7c3298435153a20841c546538b7600f438e871b0b6216bc2d582e70046302c8a08f730dc110fe390837906e610fc547860f04ba26ba21fc7210e3e1c442ad839f086a2a7442482f10a022b9c88e439f980e212432386530c1e258216ac72d08aa00f4390871f0e3a00ac359861922922b6c4b58a9f228210d42088bbf180e2bec56a82051ee62f6c560864305a9094e3968455071209bc04a803d0e421c745728bc3073e00ac35986190b0a45244b583d107ae24745fe82531836171c60e843d158212c45b4443d812a2ff41c485b10b5e1294262838f09a21eec86942538e421c7404a85af08962a7c21e843f0e3e2b6c17885e30416174c12984a50cca0e3c51287b90372201430942538c7e1c7438f872115b600ac3888ac10cd6140415c87f30b4a20dc35a86750e06258412989c8923b02542e483f91836083c57f439f812a09bc5e1845507121c8438f839f0b92173460d8c1d0c5602141cc83f915fe244e107894512d1021601e8084873f02542d7844b073e215e30c8856873f02541378bc317fa16bc22583890e421c7c1cf8c1d0ba618041eb88210c1e22bc481c63b0c7230642688c1e915f10943fc877b2116070c329838e90431c8438f8a9d071a19043da439f810e02541378bc317fa16bc225872d08aa0e24390871f0b8e306c1cf860f04aa254c54e89e1164a083c2f5914915fe0e3400687bb104216da1cfc26f06f20dcc12e80950b8e306c043826f17862ff42d7844b071200f4390871f0e3a266c4bf89bb124e11048a485eb164a0f448a788210ff2258484582b9073e0e3a410c0950b7a16ec38e871b0b5e16ac33a8c21183e) (ReplayFast.packedGroup 6 0x71c60d8c1d183e18ac35489ba838f10ec5958b2d104e2c8a037c37306f20974027808506ee17dc11d804d008e446412980950b7a01bc89c8ae9228e0e52037c095010a080c02783d70bee16ec38e871b038e1b8c183806f18362f0c886824d0e4e2022055c67520f101be042804f0bee16bc1bb837904760dcc12e804d04a601bc0ef8ae880df02540428203009e0f5c1bb83790bee08ec1fc871b0e3a16ec0e386e10a421b8c1838bf91012011c2de911906e6002c2e9825d009a1c841ca824300ba280c3ca8a770156429420c861910ce231c2f8806f165509a621a8a46838f16bc04a8373010a013c2fb837706f208ec1fc825d009a094c1eb8203038e077e0c0809e838f0db41b9837906ee2ba46108c0b0eaa291c5eb404f810a0de41b9804f038e0972060c479183d013e04a804f010a080c2d785ab018217442e785cb2206072c5fe8c1d183618ac16181df08821fe459287f10be20f9c5508aff11ca046c23940c1812a013c04285bd0b5e2f0c126839501821144225805d0b9220c2060c095009e2f0c126808504061c8438f871d06f20ddc0608c1b047618ac08d8389137a26ec1348b24872b16ac1bc836d08e61faa134c09508822ff41d185cd1839046e00689c2818302540278bc3049a021410185c7183a06fc3bb909d2086030448187f8818302542dd871d0e3616ac2368a01047e0c1c3718c20809f021404a85af0b560de41b9836d009e17242e5844b04ba03040038001146a1ecc04e846d15d225fc0f5827a8183013c2e5837306f2097404a85af0b92112c2e38085040600f4134843507160f4422a80c117a609340df8415214a1de2060c4350b960dcc1bc825d012a16bc2e4844b073a02542d584730b5e172422582bf0b960dcc1bc825d010a00f438f871d0e360db4574805d07d2186c0e6860b21ce09ec06780c103d2243c04f809d0d3e28cc0c2867d1142046c5c8438b857e1c8438e85ab08da155c148838b10d909a602785cb06e60de412e80950b5e172422585c70b560ddc1b68bbd180e09341ce839508da2fec22c8268872b0ddc1b9837906da2ef41268c07012a0e5427943e9812a16bc2e4844b0b96171c1bb8373059e0b0a1d1c6410c9e0e7e3b981c0873b0afc390871f0e3a267c4ce899b0c82186483b42d5857e25d430d899a809f013c315839c809f013c2e785cd179a0b54602439d810a0de41bb804f0b9e02542d785cd0896284411d87210b560dcc1b68087071210d421d8bbd163e093400689c308e609fc1f4879c85ab013c2e780950b5e173422584350e3e1c7416a866b05720afc04282030b761c6c0e087790eee4294402839d0c56186420985210a010e761c482470c290b5602785cd0b9e28442528435012a16bc22582d5071302141bc83770476025439085ab06da266c574800d138611cc13f85570e5a278216ac0950b5e013c2e6844b086a0afc30c80c79752414a027c085012a16bc06385d12206072c0278c2b180a10d442a82bf05aa0b0a0e6c71f0e3a2a8c305899c837310dc83b404f8372021406381cb012a16bc88181cd0ba216f42d5837906ee0dcc1b6862b009e23942398023058610d421d9057163d0b0e390871f0e3a2a7c54e864f142d06e604a85af018e440c2e88085037218ac10d887683bf1c8438f871d087e28943228ada83731c846038b050c5610d41f38a5c818f02141bc8377046e031c13781b903be2f4a137cc2b0c722b120efc085040616ec38e871b037230cc37086e30a420c1c1268bf912b506e6042837906ee08dc063823b003a174c00880950b7a16ec01e871d0e3616ac31d863908f2309c61a804f0dc223941e9800b08e6126c02e8670818f021404a85ab018e2f4c5e6804f11ca115423985bd06f20ddc1b9836d20ee10ec885805d1075031e12687f9213a2a34042c0950e421c7c137838903be18ac063860d010a18045e68c1b086a0e72042c1df018e18343158085071209bc0dc843505862f341cecc050b9a30ac86d84250ef645145b742c3886a17242e38c0705860e566aa8639109a3022161c43508ae302a0dcc3d703be031c30681b90c5602141c4826f012a1c7c38e8bc3183617242e38bfd183a240c21e85b7084a1eec3bd838f0386129c3288c1915720ef424f40c783be18ac1c480950e421c7c0638c1b0b92171c3008bfd183a0f5c1c689030f69031e0dc802b03be186c31580850712025438f871d0b56031c1298a8b13c625545518473077a033c1788a97121e19ec27f8581069a1adc41688470e09094e04a85af072a112a063c1b90056077c30d808507120254390871f0e3a16bc2d58601018e2ae4551896f141629fc239844b074645240608055235221ea063c7210e3e18040dc802b03be186c0428389012a16f438e85af0b56094c5308a6913b2112c1d184732292031a129c1df0c5609bc0dc802b0c3618b40428389075e025428282530f4a20dc16185cd18560b5686d8875185d0b0e04a871d0b5e112c2e989550c7e0bc435c42538e3a16bc2d583ed07e20e1c2258a8b13c6255423980c1005e21c20efc1b9010a0e241d78095007a1c8438f871d0e3616ac56d8ab512d611cc17880a50046094c339869d077a180453d82c30a0a306c35b88350f920b540ef8a9e85ab11ec21a83ec84a702542d5871d0e4206e40428ab508e61c7c56d802b0712))) (q (q (ReplayFast.packedGroup 6 0x1e44810838b003e452406083790b620ddc1cd8239237606a43ea84cd081a078c0f38237126e08243438b068737010412382410f224084023803d0e421c7c84285fa871703041bc836d04f60304020824703d707ac01a8047037600f4390871f0e3a1c6c2d5846d04a647448e785f907ae09b41db87c3208627cc1218419060e14843728bf284a71c8438e819113dd07ae02381bb006a00f4390871f239617ec101845917ba473c4fb4191834a18244f540c186e60de4020825d048e00d402385b1004a00740109185037630442058b4b08b602ec13381a5086210d43808c048177011c0dd8c11006a2d2c22d85b1081616ac237893b0d5e1c0449f40418002011c2d580410176030401281bb08de06440eb918503d62d2c4b183b28323011c0608025037602ec020803d0e421c7c38d85b10b5602e42fd81ef03d6064434f84f8832316ac237871f0e361a841e3872e818302ec020837906ee0db413c8191099a030411b82e50e5e2c5c22640c18322133405d837906da09e40208001000e011c2d7837703ae030400f823701ee08e417281230896027458b844d07110306023800103ae064405d837906da09e402085ab06ee06ec2378b1704a608e40608b4512c61f7a060c191099a00f438f871b0d3a011c390803d0e3e17e405d8b17032213340608933120e1f2a129c4cd06f20ddc1b9836d046208dc5c58c1109c230b20c8c19101760104023803d0e421c7c1c581bb04a646bc05c438b86f20db413c801f0f66094c58b81a98faa0f1443e419181760de41b68279008200040038035008e00f4390871f0b5e0ddc0eb8191003e03dc11c85f902460f14225809d009e1dc413689de8323011c00081d701760de41b68279006a06ec0c88231169630448e8905515bd064605d802681830de405d80f7008200240008007008e00f42e2849f0946181c4eb8545013a1ca43b840bb808200240008007008e00f4390871f0e3616c42d580210046006c0dd825303ae080c0c880bb0bf20f5c0d484f90d3e0b4406041a98e3e1c741bb836d046e0b943e081a907160ee43e2860b0b6e00ac33a8acc87170ddc1b6823705ca06a438e88510c1628fa129c047007a1c8438f837906ee02e411a85fa81770ddc1b68021099a08dc1728023001200040038035008e16ac0eb81910176094c236826d078e2fc21c4c251165d094e023844d17e2305485b87ca8177008c01084cd046e19fc00d80470e4200f438f8009000e00040eb81910bf20ddc1b682e50082099c05d849f13ae02743b882b7060e41b2020c37906da0e54010827b072a008c02040c191da047c3ec40418b5611b44bf4035808e0de41b98041018206ec60d9185178609741268253006a00841ca42538e3e1c8401e8047018206ec60d85fb040601045318aff230a2f0c2fc83d7049a06fc3ba873b006e0dcc1bc825d12ee0ddc1cd82c116d20b3c60e82bb0212260a01ac0c1008e01040dd8c1b14c62bfc8c28bc30e4200f438f85f907ae17ec101824d037e1dd439d803512ee0dfc1298389164a037c5a3800b00c641ea1c4c047018201040dd8c1b14c62bfc8c28bc30e4200f438f85f907ae17ec101824d037e1dd439d803501ba0dcc1bc825d0b5e44e40c0891084a7011c02080c10376306c2d78451230a2f0c126837306f209744bb89fb072903060608c1d04a647ec5fe40c192060e2460d862b008e010c02087f90fe217b435480c084a70e2460d862b008e010c390871f0e3a16c41c3838b183a240c129840d14f229ec3268a0c84a70e2c60e8253178616bc1c3844b0712306c3158041004a0e0401e837906da2b3c10d800f109e1104592905704fd0e2e12991551785094e1c48c1b008e010c129877b07163074023871f0e3a19a41d1c2b920a10e2e1c38389183618ac02380430c7e240c2db87f90f761fc41c7910d0bda193410188788713048c5fe8041230a2f0c0238721007a1c7c2fc83d70bf6080c129877b058709340df4041a0e20102129c0470e3e1c743de8425071e240c922404188ba010211bc03d0e3e1c6c34e404197be011c01e87210e3e010460681bb183617ec2fc820307ae078c3c187c507722e1426684e10e6e307a020c2c304a62f7c023803d0702008c1e882370c221ca403180d500160de48a78040846f0b0c01e825300460f445ef80470e421c7c1bc8377046e17ea161cbdf008e00f4390871f0b560de41bb846d0586306c2fd85f9046f0ff41018235046e42f2161c455008e00f4390871f0e36010c315913113aa021c502891f077a40f433a8af284a730845a38bdf04d60de41b682790b561ca48ac82d108e642e43c090d72086090412687df084a2f0c4b18237920648320e6c5af012611420e3c1cd1539025609f88f4810b1c8438e85b280df203c3e7404f86f20ddc1b9836d087610d458f40478b62013c04285f7008e1744206821b06da072c1bb9189009e02142d885f7008e174420680950436101401e871f0e361a7c2dd84d107960b442e78bb71865011e02780850bee094c2d7837906ee0dcc11d8047009a09740378ae9013e44e40c0406f809e02142fb809506e60de412e83770476094c037811b072901be2d8804f010a17dc03784050b9a02542d5846d06e60de412e8377046e08ec129803d0e3e1c6c4bf81e90d3e16ac236837306f20974390871f0716) (ReplayFast.packedGroup 6 0x4e42d885af218a302c46f857d0aaa1bbc41e87e70a56121c5bb84c70952236a08ec0b9008e1c7c38e85af0b56152426882d9186a4314333867b218e2372048c5ab06da068c0cf80630322021c02087210e3a1c6c2d78373030a053c0a882930dca27ec006809116ee43145848125113e182c44441158b560db40cf871d0e36045408e814f02a21b9208ec1150b560db40d1819f00c60644043811d0c9a03ec5b8411d806a04741bb837302e70b3c4fe4087808216bc0438450823b004c00b90b1009e236a08ac0b9008e00f4390871f18663734326809709a230d43548c2f0bf2048c1eb8a0d1815025e0818c28809716c41bb81330ac616ac1b6819f0272068c03180350e4216bc1bc83730096114404b864d0dde21143b4817102e6044408a843b113e22543058889031e099204bc5ab06da067c0d1804b0b5e114401a80470b62025c0c5811d002e21cc02784cb142a279444e418b812e16ac1b6819f0346018c02585af08a206340c5818f839e06420c6c563027202e41c08041008e00f4390871f0b6216bc0b987690016211400b81c9001e1bbc2fd863f081a2cac26580431295062e01a8047007a1c8438f85b10876062c00b81c9001e03ec2fd8b6f081a010c415418b8b560db40cf81a3023b018c0c840978b560db40cf804b0b5e11442b1813906f20dcc13280970dde21143b480fb02e1025e390837706e618fc32782cf012e26143078a16812f182430589808097158c2d5836d033e04e403581730ed22114377863f0c9a193c025408793f6112a025c5ab06da067c0d180630e4216c42d7837706e6012c0c880150026132c1678a150c12287a025c5af009500ae2d5836d22b600ac0d185af10be1144025c237089500ae2d7885f08a201ac043802b0c161c6c388818b012e047444288831122069c194856302e6023c3b3876921e2216c8e28845052a121402586ef031a063c1b286b10f5d047604b818b0b5e217c228844b010e00ac305871b022e0e1c03588fd117a023c194856310c205cc1f98769121621141c986ef0c9a245a04bc5af10be112c1c3845100d6021c015860b01720104023871f0e3a1c6c0408097011a23f44488869023a0fcc4da8995077a0e4c33389ab01a626c4054864d1699062e2d7885f0896114400a80b9070201048bc8087031609a4315826f017200d409c85af10be112c09180870056182c2a68041007a30bc3948be7084a1cac553824284df02e426885af10be112c09180870c5630b2134c10504d1062e09c85af10be112c1c3802b017200d438d85ab0c82062c137854b04d214a447388a905e614241b1426f890e134439a418b817216bc42f844b0246021c1bb836d0ce618f433c818b05ca09a416c862b04dd09a605c85af10be112c09185f5010d07ae38e871b0a8a0c6437240858e421c740428999137218244db4085848e1c8438e9035010906ee0238872832f08240f1419181720e04020800a8237003490a40b9808e06ec0cb8c2f032e064405c80470e4200f438f85f90b6217ec11884070177181c60140b986e60de412e80bb03ba011c01a803d0e421c7c2d7837703d602e42fd85f9046a100c225811b009e2ba416a40b983d60dcc1bc825d008e06ec05c91cb0176011c0dd81dd006a474482a81a483d702ec0ee9070832f06440cb80bb0e52018c0ee8047037601042d5837906da11b413d80d504d202e40f54269808e00f4390871f06f20ddc2fd85f9009a08d20c8c0bb006a16ac237826903ba0de41b682790e421c7458b89eb13de182c0c8426988fa00d20cbc0bb0e5209a403180470376010408f81970016421c2e183ca832f16bc1bc83731256004c007801708a2098449f8197131d09a60318041008e00f4390871f0b6217ec2fc8231080e06a61bf912c817716ac23680ba823f010401a843508760b9c60240bb808e06ec08f8be7035209a405d8047037600d439085af0896301421a82bf0eba069205dc269035200d4390871d06f20dcc05d825d135226943048a01034909a602381bb239502ee0d48047008200f41bc837306da005c05d8759159e43bc13040bb802e011c0dd8c11008200d42d885af08160ea4218845113f62d2c05d845b04ce06920d4c047037601041bc836d048e02e41288b2b00261d640cb89fb04fe02ea0cbc5b10816011c0dd80350b5e112c602893f0931047e0208035008e00f4390871f0b6217ec2fc811f032e08c420381a90ee227ec5ee837906da09e459f845b076506a608f8bdd06da0de401a81a904f22cfc22d827104a506a608f8035035210ec58d871f0e4200f402385fb032e08c42fc85b1080e08de02089fa8353047c5ee871f0e4200f402380350bf20f5c5904197808e1c8401e871f0bf20f5c2fd820306f20ddc5dd8235049a100c1348bda823f0dcc1bc918504ba011c390803d0e3e17ec020811f10da09348f0897e823f00d402391850e3e1c8401e85fb0406047c3e18777032e0b0c5e04197808e1c8401e871f0bf20f5c1db411f86e60de412e871d0e36410c4f984150832148408f83070dca065c5008240823f091430182428183138416b811e808303041c58023162e0e2c00f914901820104123803506f20ddc12087950f760e6c1e28be7047206a43ea84cd078208dc4e343c5808e00f4390871f0bf2048c1eb899717b50e6e02082470482)) (q (ReplayFast.packedGroup 6 0x1c7c38e88ab0c1222c204bc5af012e112c2288041015727ec021c02b0b560de41b68473008502a622f86ae814f16ac1b689fb0345025e42f803500561c8438f8a9d0e3a2a8c30580838c32158203fc0410b563d7a021c27f032900ae05c85b10b5e0de41bb807f0056048c4a180150022005c041813308a203e40218ae901031c84444886513362684491404380fe00ac00a803508761d82015c07f008600ac05c803506ee0dcc03880a709a211e404b8081086a013c8fc801302e5020605384790056010c03880b909a216bc2d884c508961c7404080a902063092054c6410c862a42040c37906da09ec2d7844b006a02a48e680810d1502a605c84d1006a011c01e87210e3e1ed41c6905307ae00fc2fc8b7e814f00ac021807f00e202e4023803d0e421c7c0548c351866373460590c50d52029c61740a980e200d4054804f00260392054c5af089600d40428675012a0312053c5b70bf21eec53340958006010401a83790026003c07c80a901a2034c1338455051d021601a837906e630c4042801304c20e241ce4085806a0de41b9825d0e5e0e72038c5af089602e41c08047007a1c7c38e837906e6455443985c50cce02ac25284d1019a012c12e818101c2039403886df055a021404a80a70cfa1cba053c7210e3a029a072c035145e46aa070c035145e2ec2066cc351816431433a88d08157011c3fe40a79466182c5184083824621ba03fc1910056010c03f8083014e01a403180a986f20dcc13085ab06da11cc13f80a9161a09441ca40a9806a117c2d0406986f20dcc13085af08a21c7438d85ab00d21b94290854b01520334038c7210e3a02ac03887210e3a195c305890d027a2382055c98d118604f447a40a98172134401a8bb101c202aa034c0690e520de41b982610b5e114401a80b907020104023803d06da171436f8085015209ec4df847901ca2ec40708b130cfa19d4062825112f6261a072c37906e609842d7845101ca033404a40e586f20dcc13085af08a200d4390871d01ca183c306841115690396390871d0522243409f88e081530c1c054837906e609842d78451010a0de41b982610b5e114405c83810082011c01e80cd012a2ba43b8897b0401033601a843b0f2d025604a88c2815316bc228803501c22c4c128808121f9029e0538b31006a1d542d785ab0a9e2ecc228837906e60db4130831b010a0944054814b1319020e03f8082815322d447b814511e5020e02e805f0152040c04140a98b5611cc32f8034810702e4020803d00ba16ac239914106f20db413f805f008e1c7c38e871b0e52020c3338669015203343729155055a2df2066c5af0b56126c2a540a986f20db413f85ab08e6010401a8047007a1c8438f85fb03fa2f9c59f8b171005020e02e837906da09fc2d5847300be010c01580350152091c0418a11019a039403d861b04a5039601a80e5167e46145a540cd806a1c8438e872d08be18640408a07166e2d3448088cf0822190409e923081530de41b6827f0b5611cc05c80350b5e25fc054810f08be112c5a4812309a20332054c37906da09fc2d58473006a1f7c3d5861b16e6183c346407f8b5e0dcc03f8191015205540c0410f8e5a415404040a98e3a1c6c2d783730dca054c0c040818e421cb4504407f8b5e0dcc0548183010201fc0c840818b5e02a41b981831766010c38e810f022a064402e808116a2062447d860d121d045608785af01520dcc0c18bb300861824305819100ba02045a8818911e9043e2d780a906e6060c5d980430e421c740c8805d01022d440c4891b121a183c47c40a980860644053c0350b5e0de41b9805f00c6098422880f50eaa2cc45a8806d84a223d443280a9014e0692021c0b90702010438e871b0b560db40d1819f00c6010c036814f02a21b94005871d0b5e0dcc0e68185021e4314450829316ee04940068b08821f16bc1b98015052501b602185ab06da067c0d1806301720e04020806d0246002c4fd894310de005c57480870e3a267c494811e812303ac029406d812216ac1b6819f0346018c0c885af0896010c38e85b106ee01b48628c0b02662ddc4508111024a0e4458487b9001a003c4028b3117b2095430b406d8b620ddc09985af0896010c2d5836d033e011c01e87210e3e1c741bc811511420474009800f01f221c40878a19039e07244cf85fb0bce01b4595410f808e1c742d885af0572043c4398b7109961944548411d93fa012e023871f0e3a16c42d7837706e6012c16741158b620ddc09980350e421c741bc8373086a013c5b28013001a2bec09288ad0c1a09744474091808616ac1b6819f0346018c05c8381008200d438e85b10b5e0ddc048844b11c610d4027800b02662d940068881024a2bea048c0430b560db40cf81a300c61c8438e88eb01720e04020800b010e250c471860d1191010e2d5836d033e068c031872100860c941938329022a06440488087023a250c461818b8c12231a08ec37906e6047486288c311a6073c12e411d808e1c7c38e85b10b5e012e0c58666808716ac1b6819f0346018c01580b9008e1c7c38e85b10b5e0ddc0258191010e045404880430cce04cc08e818b83d6131a08ec72106f2048c4a18015002221bc00b80f915d222fc42e88c7134221fa021c63f017200d4023811d0316048c00a82c1185e1d5402188d88317) (ReplayFast.packedGroup 6 0x235a329c0fd020a3932326c56b0301190e2b5811e8c830c3415a4631849606fa316c01b228d186e1ee90388c2309c4312460b8b2e067a304c3010cba1b32301c4c1098601a20c8c45f04e606422fbc2c9056917d6128843b0a09179e40087748b6b0fe46ee45b3859a19ba2d8c543094516be00a8ad08b570ad417a82b68b4b111421445a18b5245043b283ce8b0b18148f341b3869e076c0d991ac829f0254251814f09410eae1bf83aa8b030c5417082b68afb003482d45618baa300a2abc2dd058e0aba2aad03d123e44c22a8c5d707ee17242fe454d843a17f22a5c2cd235914ae0da81af0046119c0694527a1c206fa28ec6bb0cd1142629386168a0b429c20b450186521bba27fc5c70d7617fa27dd08b213a0e3c08981c089ef0c3c37144f385fa0bd40ff4433896203661f386a9071e10cc2f940d781ae001c06c44e9861a00d2149c15f0ad60a4a268c3fd003e0f42262c2b304c70cac15b425f84be0dc4131449986ea0dbc17a826103a511f602b850d00d111ee27d85a909ed06862ce81a2833b06840ce82b683430d640d381a10b22128a23cc5bf08df08040ff82b3056e0d4414c82fd059600d222ec5130a160f4a22bc5df004a15442a7858d09d64502226c6a50d3e13a4366443f8b4e11ca12cc25704b200d221ec35b0b2a1a64387443981ca4502219c7bb1015104e032846708550fae2ef802502a20fac8a043f38bb217f21f8c5dd0b890fb61e380f287d3004c10e83c703ae095c07b43cb8bb207fa1e3c21b001e00742e585d91eae076449883c583fe0d5c17a802a878317440ec42c3803a003c1d982ff05f20b0c0ec43b381ea01421cec6f90dfa169c2b4870f0dd10e6e20683d2872b15a437d4393800207240fe438b83fa16e40eb42e78bb208742e5830105f60b9c0ec43898a3214541d5425386be094a1bec58b00d2143428583aa80f7162c03d43798c5618521bbc437018d0dce2ba829286db15c41494365801e08b40ec436387ce0e321a3c4a30942142c27c4151804a0542193c00f04360bca188c585068e1ec2182c56d00d10bce0eb833303b10ba610e85d903ae0b9e00081fe85b300948a042d59262086c161c5b903fd0b0619a81da857f003c57842918d3e1a94147c50f0d990a0e2cc870c84df0cbc04c42698e7e1ef212ec3df0719094e2cc870e846f177c32a41eb824a00da0e7c58d0b26128a0e6c33b0069071e2a084a2838b089c4ff407b8a1a01ea0ddc45f0831055e1978157030106ce17b818c834f0d642cb81a2832b117c0c8c4190e9202ca0c7c3530345063614f832d00690616258838e82eb08742ec85fe82e716e40fe415b836a06cc00e800f043601420aac4310721054e1eb805882a3177c1e8414f8a16052e2c98068827b15042164137886a1052093c3530b22056c0cf4123859a0aba08fc3390301047634a91dc822b143c365410f865a0ad2072c0d901aa165c1ac8b3281c3147418290fa819b0aa407c40b9841217cc40681e4815709443c28a75048102a62e581d4814f150425040978ae2128204ac5670ada1282043c0a101360a8407b402b80564842042c02b2345020e01591f0810300ac8b5407f80560c4203dc02b05d101c6015813680db00ac89b4069805616d201ac37d005700ac6b086050069013e4b283b6809710c422a842a808f071415940438506189a020d1c3038500fe15c8722807b119c2174035808e1d3a015c02b172a00ac01a8069007a10d45c0403d808601ec1b98379007a004c12e806910be011c2d5836d00da012c021807b017201041b98379007a004c12e806d09a2217c01a8a2f010900f603480b9008601ec02084d110be00d42d5837906e60db4130804f00da01c401e81c9037642c404291970cea067c04a403d86f2010c038800f01f216c41bb90fb00f60dcc130803500d2013c036802b008e00f4390871f0bf6103404087e9007e2e32038c04300f60de41b98261006a01a4027806d008e217c2d5836d15d201fc025c8730096067c038407f8172010c03d804106f20dcc130803500d2013c38e899f0e42266c03684d110be021442b867520ed01a6021807b10be00ac01a87211286005400b8ae9162210ec034407b8b5e114400a844a80db1c8438f81c680d3020c4cd4043805600d40c880690086021c0548b3480d300ac05c803506f20db421d843516222e0402e812300fe2cd413f8b8d08be18ac03d40438056064401a85ab06f20db4021805d166a11cc13f845f04e22772021c85f0b560db40c88043033e1c8438f85af06f20dcc130818300d2071a021c02b017200d42d785ab06f20dcc1b6805f00c6114458882610346274459a843b00d901060158b5501fe2e22015c7210e3e1c741bc83730056025c0208adb0c1a2704130825d0026064401580410e3e1c741bc8373012e1c8456d860d1382098402e80428083025c01580b90702011c01e87210e3e0de41b986090c1e26ec13085c50082417402140418e3e00ac39080970c120de41b9860f1376098401a8435008216c41bb90fb019a029c0558afa814f06ac05c83810e3e00ac39080970c120de41b9860f1376098412e8013006a10e421d84330a9a01043888125024e029c48c85890b4a1dac0ba800b0086280c47440a78e3e00ac39080970c120de41b9860f1376098401a84350082029c5b240cd8e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d24a3c5cb128d14762e3851c926f171c49b40918036024246dc06711b5225e03388968e7f175c39f495d8706008c1a446cf8b8e1b3a4adc0b30a420c1c0c3816692b30e0484d4957853e0cec130495591aa1ada4a9c45308512546724800f18d1253e1038b40878b172c1e247dd8bb21f724a6c2311297003c0ec4947800a00241e2452b80ca119c011852a928b0e0c8ae494388ce27124a0d13112920eda46dc60511b5225e3028896927f1a9c2ff43cb843a0f2a49dc1d903b6086412c49398bfe0a9c31b43c58bb20f1249bc6bb0ccd08b6166854b03b608b412c831505c2048a499c529083124ae15280f686c30d843874929a1ae42e2493c21d03ad248e7a6863d1e81248677d891d8c7a3c12423c847037d246e13688e692331654386491787f61b042fc452b87a214ac8a046cf8b7e1aec34e86cf0cd1233e467869c9223108c8108910922718ac88a491184da412a487c605085d241e138881682b7056c483490d886210a238ec6bb0cd914ae29584670e3a104a134c3e704121adc13481ea921709b490549098d761a7235ac66d0d6a19a2483c327159e086c49881ff03b20a5c1ab84f300690f167ab821d03b20f140eb490389e600aa480c3550e1d23f62b9845291f719bc3338301022923e61eb83ce91ef18142e248f585761c6a399c44104aa1cca479c639049d23b625886b691d743ac30a48e98fc62252473c24d048123961f381ea91c7179c88648dd80d2020425e849c8fc710d446e476b8ed61f8a470c46b00d1237e3bc88dd8f7642945ac48db8a8e10b246cc24d1491198633086e28b3f167c1c848d7890e18f4127447f88be11fa293c20704da149a3eec7dd0e7d09e61ab827891a7182c06d48cf8d460d6c14148c787ca04941048036917f10ec8308b0b082d22f617d86cc91770d4c0cf48b988b6232c3e948b584a2090a458ceb90b9e3bda3e5c4b10f950d161a28078915f166c0cf48ad8882095403c48ab9a46173468c4787850e1e1a454c25120bd229e10385278a4e474a438c4a910e1227644e87f8914712a42538d0c8c4718ac31148a18882030a096d1c70259227e11c81d2913b422c061460f89620aec307483f88c609c441f48978a8e10ba444c3df111122561268a50912312e424e488f8ad60282444c9f504b922160fe820105ee08ea328c20f0ca1220e1ef83b68e6716dc81e87f90f76201484e87330719211e423861491030f7c0c2487f8a3601422cfc59f0f7121f61ef87cc90f70a6c01a48798952083c09283e70d6e09a401b47338e66185243bc2e30d45136626c83ba90eb0d740cf439d873a47b2439c4a907ba21c61c7918d10e118361ee909d21161fc40df80c30c1a17c2438c4d90771146e09781330a360152437c50b098d026604c809d0aea0602436c58d0e2521a66ca80fb1b551f7601284d1044e27fc0ff811d0fb9219e2de88a290cb03dc04c486386021b32430c4750855217e6c980fb1b5121763da86b68fab0f743ea485b9b6a215e07d8d9e90ab128425188518a16132a427c2e303f5213685291b29093070c30b8847900a1dda422cdc7107704046da4837820236ba41acd9701f636b2418cd9b01f636c2416c70f0dc120ae1a78034904f119427585a0823f047c04e48218af208da404c34f10111ff62dc87fc90130d4411b4803887e0faa3fec4e508ba127a0a5c14b085d1fee2d385a909951fce07d8d928237007408d47eb86ba068a3eec3bd0fba0ef431b86008fd3127c251856509951f9e27283fb04911f7e13381fa8fbb0a7430047d98ad21bda3eac3df18ad1f2e84e908b0fee07041c785eb0cb11f2629484168f8303fc0818d888f670b8c15947b19b7204046d247af84da474a3d5cdb70f4b04046d1479d885e166423a479787be0e3a3b8d11f1be91da66d680ff1b111d9e2b2856d08591d966d981011b891cde3b287371c111d9625384b11b2d053e0a7842c8ec30f741dc475d871e4634823475b87be46423acc1031b651d562c584f8827b150409e814f829e10ba3a7c515093d1d262b280688e7f007c1fe83d28e6f040c6d84651838219442f9465b95ae0ad2307c7ff084a2344403877b0cb6183c0e147358f76414a397c48d20f11cb626c861a8e5310d4468472787ba2832391c24d00811c8622380688e3f36a40808dbc8e3b01ec21742dd85ba0aca292c1031b6913a61368524889b005c8d04439869e13a21f6c5db08990b0e10d82c287d3008c21c41b38b9e06ca0dac3ed036a0fa21bec37f06f91c6e31c8ae089330bdc24c4091801a0242280c5630a0116ce2e785b28b4b01842d242f985f204ca388c2970c6d04f6302813c85ab007416a42e98b960ba2380c251048105d62e581748423175c108467d86aa19f2305c3590c15182628a86088a57019429542d98bbe0b62268c5d709a106861b081a08493177c12443c782b60f1a1c4c37f07110476287811c8d73174438046b787ce0e3a35ac33b0d6715bc37d46b1870245b2357c4f305651a6623182730f111a3627083b88cff37dc22c8e008cfb1b7433dc58f0e1919c688d875a8cbf01842164655849625820d8c4ef094506be25f84a0828706bc0d8816302862de407d8b568287050c0a68654828719540d781b10cbe050c45c465f8292195632a8141035e06c40a388ba8caf0adc34c84a28cab06bc48481b10276) (q (ReplayFast.packedGroup 6 0x63e0b0818f02c92b8657085b695c7116c48245e787ce083c0e085e70be521363dd884c95c31f143dd83b915bb13348c1838e8a0b14141218521237a1e5256cc459086a273a2bdc4590af5012e3e287bb076e012c1c64ad584e241124bfc54312fe128a569d0492155196690d86588e931d242514ad19de213bc77048ef87ba23bc0614acd87ca44f24bfc5bb0a86019c4bf4ac987ba23bc450460d87ce083c30687bf077119862dd82ad0cc12b1e24f852d00e12b16251897f92fe1282299c6050a6500ee01d80f695870c6c1a782b295830c54374835b056d2afe003800101412ae6287824908e909fe1b3837104fd2ad614d80f49567163423943038b922324861855100020c0c814903e8287050c5e249d387fe274a556c56d00d12aa612682511a812a9e27684a2954709c46ed49bf86560d4401a484784aa10ec31588469207005c01285df03fa22341e089bf06ae240a550c5bb0b7e40aa471c20f11c62aea54fc45904da437254ec63d0e4a411a3b7c76f03cd261625f89848e97118c139874a953739141048e4e9533081c6324a97849a069254ac51322d12a4670e81031c991db63b681708a6714cc2164a8f848e43e2154c2a90c6d2a3631d90f895170bfc09745a18b1a1682544c2d90b1a01a2543c58d0aca2a0e25b806894ff092c0e14a7b8c7223422c8c5910b2e128a111c21f044600d21ccc39913a20f4a436c49f10da128a53cc4bf00f529de00f8381001a275c11891b714eb0ff400f805494e71814295407b80f6127a0f1d0d503c506ce15b82b310120cac01a4143828606ca39cc1430e7111be0a1846e80f7050c03d49038286240a41ec14310790c160a18304839b050c0e649d1828627424c1c143130525fe0a1897e8297050c0a54985828626120a7c143029d25ee0a1897a9057050c4154a15828628521aec14306b9251e0a18946845b050c116493b828624ea1e2c143078923760a188dc91c3050c470413d828604f2390c1430e41180e0a1860284b3050c12c4439828610e223ec14308f911e60a18478836b050c0da418d828606321bec14306f900ae0a1802a810b050c04240838286020a040c143010101fe0a1807e80e3050c0384069828601a201ac14300691ff659482b48e93050c2dc91410b1a127c3fe8748899f018c0cd84ce87e30dfc2e683f09473176c34e493d8ba224f20a1c143147129b62779224947328e45ba4a6b80220d22534c5d71805299e39284d893af003c4eb47998f320ee2532c24b238618c2531c247247528e607d8a3880830c1c020413b827601d2530c4310d71297e10281c094bb117c4994a499492439252dc7d10fae408452ac72b147f42e45c790e4924f172c49343a18742128251ac5d918051d2e058874b03c523261fb89d28317062c46444f187ca13c20a1ca35028628fa51ccb53146a28e40a18b9283f708742ec81fa82870c642a2814294a32d8c524d0232171291e810904c94872fa412048a784d6229a51fca3916a604045ab4a3b88c60eea1a4c383069128e607d80fd16f128d651c8a3516a528e651a80ff170d28d608180fb16d528ce80a8bb8946309b422c81a4945f0e0487f494d8b9625321a4c01b069128a61aa831a944b15b42644a23858a0aca0e6c0170782076c10b81cc9443164c27a4a1f87121b2a1aeca0304020d7401a4a1d859a173c33649bb8ba2005c11489bb00b1286e1ee9190943310dc847435386a6263250bc9e10265285600b83c1031a076a131c2e304c61eca427c5dd109d284e25184a10a16164c27c4a118bba0b8c5014a0b8b16128237cc6f90dfa14bc8b14a0989f21fa2503c06501b50a3e50287b30c120b34147849e940b1b2c08a874e940707fc14c820094030074012840893ef087c13a89fe93eb1be41ca91d70df52796387846122f9278e17f82b293c3144428b849e87170a841c549dfa02e26544eec50f10c5276615280f893af172c51d49d18a1615bc03449c985fe04ca4e3c383233127161ac82e493871e7c377487ba35a1bf241ec35710f51e7e41e879f061527061a782e4937f17440eb418383060dc407a4183811a060a0d9c2cd036526f614f86f093770a840eb49b98bbe056a4dbc163136b0cd41b640b98d520f9c05c40c184120f94060482b85ea20aa237c5c1001211ba4d8c001241126be01085dd135709d456948eb91d60902472c9cd0412453447249a99de6269e07d8e868867082421949a1840a438a4cfc2df033d0f0600b83c0933b3dfc2208d4e9333128c27682e492ff1d9c4bf441b8ace106c2a742dd858a0b724cbc2cd0b9e07524cac2e30bba1a92408c2b710220ad24c9c9931f023e142558e549327264c9028e5a932712c42548f98932311ec27a850d07a1263e0af898d86b20ada457c0d1115e03524c5c02103f126262b88180830715d40c14987855203d239cc001059a0acc0d9c1b3056913ee39c820509f600da4c2c49f0002173403d498386ae0a7401a4711843a172c0ec81d500021c447ab4981813602f4043414f8b7e053a4bfc50b029525ee2b2850b0b1601a203dc07b225525de21b841692eb0bd417d866880f70eb403d84a0860b44ac1d4850b060925be22283a892d747bc2fe49698196059a4b1c09306e524ee009893a91ef0e0c47b415b803a056a48bc5d7122d04f6302813c85870dd416141b58b96) (ReplayFast.packedGroup 6 0x20b601a8259045624f23f6c3e504122bc45af46ef958220b2291c3490706002c02980610fd90a1e21a824d211e414c29187b90f7a410c402877b0486090430b81bf03860cfc14383230dde0bac8994bd38a1e01a25e8c451089602248954939849a326a2fcc9390bf12e361268b8c979b0dc40c040f381e6014a055c44101552f26286806888fb09b46eb40f584da3762079c0690a2203d407982a508f92f1e1028bc38496245a5e0c2511ac51db628085630ed91b8e04084a286bf362407e8da086a30d7c1a886e292031654480402b86a200aa5dfc29f22512a6e621816b19212a667268e89041e31aa338ca990ce22a6a5dec58d08d92eee07e8ea0976f389c5d9c0fd1d4d2ec677c81011e7d210e2ad884297572da46588207193d2ea62ed84ef07992e9e5aa853b00d12e8e3eb872b0f9e42745d34b9d8f660b8c2ee8b5897370acc251849f0d421a942ea8608972b162c27c85ad0a9d0b1e16382cb00692e4e0068958972315148cb89fd0632456433186e506b6195c4f24b8d84a2339a5c5c46500d214545854b89887615da5c3c215176a100c4eb894d0462023c5c2c05917070bfc900471f84e21c7a5c0ce9f01fa387a5bfc03504b208a40e94b7d870a3b245bdc0ff1c3d2de6414843b01be1f3c3a0878493a714544e94b778f7a1dec3db902116eb07945b9d0af03812d8e135906b16c52dc601285df03f92dbe2a180670852119425084a3031e142c2b88068922f300481190c08607175c1fb85c90bf2245c35f851506051a6627082d70d3129861eb8a6090eb034c43a80d496d7000c53cc5cd14f10d2e138834b0ec52af612a8abc8ce308141078e5c85db388c5b58e2c825304a47158edb09523bda094c1291c4e12c476b41298956129c710411382260bb4259867102512dae26b8e2696d332647b082091e9d2a666368a9918c51c1663b810319451b5e6e58205189d0e5636b8394869b0d343824963866a258a49bc50d09da24dc2b9806896cf18142134ad395a61f420c2c3dd03092d961038ae88d430adc33e86a096bb0acc5acc201056d254e03385370b4e254a4dfc5370b4e128c2c9895292332f1441c8a1c89e71a8c34f835512310806501820109e626fa526c44104aa29341c842a786ea40a42df85bb15420a9c2ff4b5780ca04f25aac4a309422d4e2758b51897601a238dc63924361c6a5a6cb170565190e04d864301392d1e17191589677005403d4b37897e00542e6807a960327943704add834e059a510c5bb0cd928462dc866c940316dc23188b292930f7456e87608fd70f4c51083d0819f166c06787ea8743173425f83a5074244aa4a3d0cb088a01842dd842a90ef2c04441479d856a0acc18382d114911c7e23189408e170f7482346d180ba4162278c2dd04b1118601a8259067708ac0eb425385ca085c01a41ff86d60b7c11c41f7a00a07d631e900e83db07d4183835f04ce1bfc511833b0cfa07fc2dc85bf0bba177c0f681f703aa075c385825313ca265c8ac89bf000609d42178461168d07fe19d835f144607fc38689190e1616a4171887705d22f1436641ff83ea19f419d835f16761b6c368829904ea13c438f8a1103fe094c581842f0006074a38fc007004a1e72278c35f03ea2cec13a8319060e1bfc2788949004a251c38f494989e207d41af8b3b06322844387825313ca165416c8b46928f099c0128b370c4e117c73980fb1dc113c60fa835f16760a7419d86db053224f44cb894704ea19f418382670dfe11844f284a30942284426684a5003a280427884630c4e25241dd44f1875e11c45a68de71bd613c46274b4d9436461a59bc81f0e561cc2230cb3708c6118259bcb371c0637fc122863b205d2cde22c84618c4e207c395824483eb0d7c511833b056a0b241668035053209d415b82e303ee07d4230870b13ca2cdc0d088f703ae000c0b38b4c969f38d407d8ea0969b2d3408081051df23bac4798ef6969b2d245a5c10301fe386a5a4cf3f1e7a23cc79c4b47967e2d1608081051dc517de2fb80349687041407e81011c4d2cfe7518b3d81f638da19dc35f14460a5c01a833b04b227a40158bf5055e0b8c0f484610e160bcc2dd86e696770c3c01a827b14470b6c5114b378b760e723c9c793037501f6113807c807b019401e4b35800e000c89583a70b72107c1e84b3380022cc62ed84ef165f128c24f8b2da28216342b2845d00d12cae27787e890871bbc42184b290570cac4154b278a321b22592c5d70c6e17ea591c59306092c7e2e4873f176a1eb4268850b0ada2a1e2c9806891930fdc2eb84ef07a60f3400088c9150e128a58dc6bb0e3a15bc33449478b96251c8824b1980c204f258bc34f03b6076417b818c92131754484407d8bb227fc00e837f0806004410a805512e202d403e8ab4962709d40fc4b11942e145c17c89e2961f18e40624b0d8882094430b4b0b8942127c29684e700d1110e2a184450886019c25b8069065e2c262cb85b0865f059c0b0832f06e5013e3b18463009d0976220825c960f18e43548b3c960b117c21b841496070ab48f64aff8bbe22322bdc3e50af5273e22c89ce95fb094468f4afba0d64392579c6050d612bc6580803695df2bbc1ee8f7495df2bf47984aed88822342575cf250ba23c3202bc40500ad2ba68b881c095cf10dc8da4ae58946127c29084a52121))) (q (ReplayFast.packedGroup 6 0x3b7a74bc10301fe38826a9c4411aa5393e07d8e889c3703ec72d436391aa0d8a6eec4a10d4714dc3514ddb8b3a12826eccc8f1b9b03f46354db9968638ea5d9c0fb1765360631e86391d1535de31d8e96868b1104128816b0689358e07f8e349ac301a4229858b084d0d161a2838c9aab03fc7204d53a1be1c026a1c1011dad341608181051d4133d676b81011e492db61028b688be308242f84b5998f204046454adb84a2093469f4a4b87f601a24e0c217043200d238cc24b0ef6292a38bce8f0cb703ec77d461781f63a3a08ec11d05f62c9c1e94507886a185a282c2cd143a2f1415a871d0d862702241c39122e61ee415c90430cb506ae0d582b9056a0c1c28241ab838645cc3bc84a5214a2db4250412d800e2d62016c5070356120c016812c8e2b1c6438a871715b528968958a250751326e14c90128cc316ec33082b6986716ec18a82b7056a0d6c330c66116512b1e26b87d28ecf18e431e8fbe83ef18e40fb41cf8b76073c2368767158e12823b3c7670a2601a245dc591117530960828b4a92e30dd416748ab81de22ba119c2fd04650a6e0818d128447309468f40b58b72007405a8bfd05be088c56782e30b76326c19b829b1606352214dc01d17fa0b8c618801d17fa0b7c2dc80b504462b3c0e281fd0406087c14d89711936173415c81bd0ef6109431c8c33115506f612681bc99370ad454983071a9216e45b9c1fd0406054a4b8cd3f0ba6093416382b5060e294a14dc5b9003a02d40fe821f04062ff416f8223038a2b3c1c385d3058e0ad432083071a0a054e1268a52816b00745fe82db16e60ad42dc80b513ee10e416f8bf7193d02d600e8bfd05b607a42de8153002202d44b8415396e60ad41838267159e054c69f8d15048a040c08087951a8a34a43dd90a5236625fc6a14153849a054c68c8b73056a040469683191ac9054e1338b73056a0c1c00e8bfd047e1e5485287bb05c6326c14d8cf502a6349408181011afe34e48d9897f1aed054e1338b73056a0c1c11f872b084a099c5b982b5060e08fc3ca87bb0f22412400e8bfd03d22b3c31c863d1aa6054c2e387dd1ada2fe4691415382a6174a6a9cd1f1b0227f46124cf599360a6c3ca87bb0e562dcc00e8bfd03d20b8c67b84250c7218f467a8cf102a730842528b1102a60e3a64dc01d17fa0b7c5b98bf71a4e00745fe82db16e60ad421c82df17ee326a5b9c2b904ce2b3c5b98c271a292dce5b98c27849a40540e14c25820234ca05acab5000602d428d4acf803a2ff416d85b9184e2b3c10d800f184a354c164883d0a35354e15f8d3193d20ad222ec02508b9341667f80fd1a512dce07d8cfe90332dcc40c4ce7820603fc67d46518206349206cc7f1213a0f9c107865101b132c668e81011a61327e6938c9b820234ea5bac7f9084a427486b8b74993310f43744c57856a0adc40882f506ce0b3a621c5370a5a2a0c24f495f92be2d7a3aec4a70eb930d66918c3381f63432618cd2501f6343a617c01d173930b608c8036932b126c33e89949857340407d8d16985316ec4b186e0984f16f40078970984b2b3c10d8ab4984712948c84c218942171c15a83950cd530261038c0916ee307e3e38948983b0b1c5fb4ab5800e000c02880b5816a2ad233dc5d50cf5306e15b843d0dc930661b3830f13ca1b924b1c6f9066e2a4a46dc003063227f446d854712c6059260bc023210d305625082b5136a0592609c46312da1cc245cd143035e133429088b8982309b43b74935849a24d2316c5bd0c5926de15b82b5034e26da607c54103611d26277874889fb13f415a4c0d9a4203ec6854a8584962a1246fc43711be18c25dcc00d17f504ee12580df177209ac3ba877921a21d1409d80ae9817080c1338b709813435c3bd8b74980f05fc2b591d6980b0084100466b893e0acc33582fb0d2a28125ffc7bd23652ff62dc8b5c811f023c24049ff80c6036a17ec2f705fa0aca11ac2f7046905562528154910b0dac4424223844627fa5fdc38322dd2f6612888ea940716e45ec46af804a280c35781b297f3118c02d48a9887622a25fbca9305660b6c01a4bf588b2016a5f9c46900d108ce1198034893b12e4273849c97e318142c343f587ea13941e94beb841230025adcb5b0161221615288ae812316b42888091015909fe13f8884889311241d3447788ee44c25f4c0fb1da52f9e126834a97cb117c1a54bdf82f2112a23ec27108f91a8e29680688cf71aec48486a306b619ea28ac6690cde145441c4bdd84e611fa5edc5db17b300943d98b5985c62d625ebc20515d12a262b3816f0a9d08d614c81e9046911762b2845d1511223610e888c969b2d3415a4bd58d76171c2ea84070bfd2c8e01285df002216d41fc8b2307a1096e1ee825b24520ee2281c20f03810e662dc83988227140c0894ab98a322ae2129c2f704a51e4e22f879293bf0b8c4ef41cd8ba207324c0c007130108b62e7822c8edb0ca43b641ff86d207fa4c7c313131d0a3e511828e942b174450a454d8bb215325dfc2fd177d0d362c4834c83eb18ec0fa4b1b8b8e2c6a589c021162526e600789b8955b159c89749ab804226aa4b7c01512dd106e2c6841a82b7003c0ad471d8b8e1c721cac331072916762898aac838b17640e243618b3a0d82578c24d14ad08b6009822c92571aec2e38667066e1c72026c04d1255) (q (ReplayFast.packedGroup 6 0x42c475084e117ea1f0c18f9097208648cc21d852111ce36ec6968a130946099c010805d11a544de0d58e38a13f19e42a88e39004a44dc84f8f3f1e4a3cf431c919ca13f44ec0d5909ea26f154401286791c7244dc4748f24a27700944748f2aa26f1544899c7e708ba19d42758068a263138418f512f88b22412896c45907ba423e1db87cd0f8612944f991da947b26145b58a3c9bbf16b42d4854f0939163e22484ef0362127c25b87130b1e1a7269dc45b192f296c20c4a6785a2423a3edc45914cd13ce6e38d3b192d0ec627982b6850316dc3dd87db05022e641d88ddea25336ec2be8d2ca23f0adc26286da9a7715f469d41eb87be07aa27dc3df09f542ee84e90ba9d4f38ec7534b2d89de128c24f886d165a2ea415e801f081938ee07d8e3aa23b081c13684590f5e078c87ec783099a429489f4a339312128249fc24d04d628ca2a8d0fd2121106e101893e87430fdc2e48985097e0e8425a841b07490c0e104881c81c71544071830322fd2d961688b64a2370b4402050dda1ba325288cc4a50e3544561f28b06a2170b5c4a751099e76441610390f0a1ff355479f50fda1ca19e287dc20521e309b460090efa046239a872c24d04da439402050c9a1924302874c4a1093e439e29084cd212d11262249142a1cb0b443b750e397ea3a8286fc34f06360dbc17250dd8afa34e286dc435234943665fa8ea6872f00341cb50d59b42344c2be8c72a1a713148695091a1223a7a195c2b3056e0cac869c31b06d20b3a7a5c6391e9543363039018a18f3abc721c0fb1c85431616b8e9c96cb0ae45b250c39b7a32342be8d2ea14318e475580fb1c7d2dd61038b748e5f1b5428a448fa1423552143c435050e123c39750bf82063a8a85ec1e70f121e04340875e947310d491e831f0f9e133484591f7093d0f4e0118a3907a542de5168f18a167135c31e90e8818710d41038b7701853c3e7878ad91e1542c68518f0880830acc15b82b9008142a625184cd063d429e75680fb1c81428e15982b705720c1c3914729894e18ec39450a1a12a38e284fcb0f1e51426e31c91b8a12b18f406250938ea64112848c0fb1c651f8e13687e30f2a239a847c2b917ad06ae21a824d035542265fe85c487db08dc0f683ec983b444460e4a77858e0ad253ac01702850846007823109a229dc1088a75016e261a842c20508461fe4810909d210307948578a5e970f172c4174a83976a08545c3816f150541fe2e782cd178a0ad41ca8514a0f7087416681430e72265c15a801313d23d5a3dac7b511010aa615480588cfb128c15b867d1735282e007814285ab13341eb8a95232213e42528a0a8057086c00e82d5005607e283bc1fb00560ba23f6c1250fd941c613690d88db71a7c36d8a28889313bc27584e5097e1124034495592aa2732322c6b711aa065a2f9c6450be528e64f083d08db31b6451c4ea58ff61c4a198c2cd0b9e2f1428a81ff04a60cc415a4e399d4a03ec71c506d81022d521cbc381072d415e1f385f0925f42ac22c892e8ceb14bc8eb46218c4219d42f74401880201a282ac5c50db21a72718c4cd22852f4e5cb8f0c932b128c4ca849e91fb03ec71847d988b209b43ec46799c6203ec74e45178f8e435c3df87f10412273433c85f2885b23f421640538a2e144c0294221806a0884172449b893621ba33fc67f08c6117c7e84a538b162f4a4f0c4e511c122f61258c108fb30f9484081968f5b10ec12881bf0ef2294c3a290a524591bde07e8e868263278409846a58dee1f648af469d8d3a22f4352452391ce432455d404980220fe400f87ad0092148a585d05508ce019424d84288e1b2c2c29b84a08c87005432146b3a0720dac18d45a586aa1c321d3c3310d65052e0309057096e12ec251814b0b4a01c42dd83a8839f0e9c0e783ac84cb0ccc167837504c92a8e1368aa281eb019413880f496df019c2a18b6f085113262d385a9099141ae296915e8f5b1eb42dc85b4a0c312ec5a986e3174e21b41e65055a0aa104a82ecef11dda1aa47774a838ada2a0a823ca11208e199a82dc4a3093e14ec541505980d2143c3a745f18c5617c282bc4b70d4541562df8942a0a718ac7035047866e1bea81cc33304c12e2e2ed8b8b119d274e81f8f8f0002274a51ec01114790cbe2228067065d40de2858b50a06b18ac6b54ddd89ca2d4c6ee4d4584a209346a25033802a2fea815c0650d4601a4813c0950851405e0098bfa96df119c5b7501580462f241e840918022143428580908893173447d8569035d02b600883f9074e0254056429f80d216bc14f85c908150a7e00a84bb0891077e1b8829f03bd16be25d85aea02709345b1501184a2245a2f8c197101a17c2807c1a10dc940168f3890122c93e663158ffe9f1f175c1fb85c90bf10e861fb83a09eeb1e543a2905e950321d407c83ef06d6484a4f1c2d714910be6136862b11d504ce17c89e30265033607c89d9019a0dd45404bff89de2402569c58b0b26109a3b5c76b02e1159e2098567007915fe19b8b028683129403d431f95a648f20c9c7d717fd0566135876f217229240ac831f0f060d0485284190afe064a22ec5df093e11742514a4b8bae292c1e94f738bba06c4277845d093d295686b8a549757019c2a1814e96db041471f4b6997562da45b6820f1f053d7e07f8e2c9e83040c76f4f398202) (ReplayFast.packedGroup 6 0x25e409f88f0925f040477148a7a00a15bc3738bff0dc121266768de50882120a3d7c24b1681124612588a683c711645cc41599092206c18f8ea702b203fc0f185dd1459078e31e8e4082b3212471c8159103624bc75388b901fe116471e820704da1ebc0f18783092241f2497c849063e24bc31e8a108cf319e479a85df1e3d28466aa85db217d24be40d831f125e206c7868159221124be78c85df1e5d212671c831f103621244978a110bba3c6478b87db1d3d284671c881b125e28445518f350fb63ab2551ce39103624bc508842320922c7485f4a118846412479f90d91e5d24be424831f0bbe23e640d90b691eb323c6dd8dbe9093212445cc81b17a521265ba857a90370d0486347f782b20d047a346d3886e46c44bb46798bba176c78b44d388aa23e450643418cf2056418f8e3909a60d042ee892f223a42422bdc159125d0d06269867902b20c7c71c9137125e2124369857b0ff216dc81e87f70f8a429482188b90682202e125881a868316e42e08341002201ec8e484a5101628442be8cfd11ea34da508cd8b11ea370a1a0c5b9192632546308c3b057600541a0871a917316dc3e290e31e5521262dc892f0b822cec6448aa3183a0dd45028b4f097e22e45088667175e0ae4375824d08762122644c3e511c52ebe5d78a790022005461d4bafa252322a59dc3af03ba1782551cf15147a3222497ce3d124703ec75447f58876105a32ac24b086e120a269c67902b20c7c26985dd0bb63c5c8828f3089a719e40ac831f0b7238e42698f351e6206ac7918e370fea451479982bb0e3619542528b3b1a5d1fd653c8011002a32343fa8d2e8efb1df48e944d38cf2056418f85b91c72177c2698f1f1e3606ac78a8e3312463c7431c82bb0e3619542528b3b1855248e53c892f002a322469587f5841e211a269ce39063e19e40ac85b9124644dc3fa8f29154616e40cb90a109a62eb625b906c95473d1431c8f428feb44143fa492f897e134a3facf27097e29e4269801519222f1c69a477da1761df20cbc26d040a065c3be906f213a0c1c3fa8a5e9247108c81080c50f5e3d1248dc45922ad0dde25283768d0f450c87381ae8d071164143c7c5214a47fa0acc31f0bb238e40ac86831e4217547a685d512461a1c143468382b238e418f85d70baa17643418f1f175a3c5a341c31f0baa056487f86831c72116413690bd0d0d1a0e71c831f0bae056484a8f2e82b3056418f85d51c721a0c7a6831f0bb2424471c831f02b21a0c71c85d71e6e43a425f8f4b0d0d1a0e2ea90a70bb21a0c848468784da116414285b700861f1434390aa8d0717642ea85d7125e246c136912f0d0609343b7491b9e2e246c8a28aa2923712fc48d8bb50f1e09348a58c8c9547031479a492f9e0e3c2c22c826d1e2243140f390fd0f110a1e2eb8f3682b338e418f85d70baa34a449781591e563c8c8598f2482b338e42ea85d9050e34ec5d78d3b0baa05646e28f3f14aa1f1c3eb8425215612440dd41599a76176422c90dd0c7a36fc551869902b143762db84250f8a2c7452a8dbe9a77175c2ea85d91e2e3cd47978dbd0c7a4502143ce39014a34ec2ea85d9050e2ebe78f8bada1663c62143ce39014a34ec22c85d522762eb45d78f3f21ba18ec14350dd8baa170484281b921b944ee0528d3b08b244ec13690bd8d0642f289dc4590b8242142db81b90f8a2c746478dbb8afa34ca69dc5d70baa17642e08f171e6a3cbc31e9085227643e2497cd2917a505660ac86838d0a1a0c4974d299c720c7c6948d3b035636ea8adc0fb1b1536ee2eb85d91e2a3c8c6968dbaa293371431c8dc2a28329542124d3b8bae17647838f0b1b6e34b652a8d3b0f8e47f2694c31f0bae17542ec85c11c7245042be8d2922923c547958ea11a5a455616b88bca29317042eb80a5005245242be845922aa455e1bb84a521d1455686a8f0981f633f2694cf091e223c2c6948e9d226310dc8985151849643e28a7c63915cd453645e824b223545260d58f22a28338e48a0831ea28b3cd431c8f32a283175c59f8b4f08b245042c34f299e523caa8a0c3df211d428664a8639192531ce27081ac985b1b248ee83010565154639e87c507ca083c6168b5e863f0c7c33c855114d3093417180408d171164345431f863e431a2c3cc6101f631ca1d0c3a10891123e2b286e4863f123c18f8e3914d23a9c2c386d32281257e4af8aa48da7428485345878b9a1b4c2c35141818a429a369c4bf228606bc29c86d309f2143c3334a698aa20c7c753802508ba2d7426682d114d2112489e80fb227f390471e81ad1c7d44f67568ea9035a3aaa534c3f714d244cc0719075854e18da5a5c02104ea41d218fcb4b063d1f7611381c50fba0ff42e386ab0bf90c7e18f8ea69407280c358513b8496430a33ec6bb059d0c7e2a8831f226e0b8c5ce867d056e3dcc01084cd060e3c8c6098dbaa26f44dc33c50b194e21062787c72b03250c7e75390c7063e429a405cd390afa37122f9c20f0ef2202c2f98502863f0c7c7874f298c723ca2787ce390aa242c47879137169d3c3e7878f08a163009422e8b5d099a0b4433c88d31e4e06b4794909f8cea2a5e27584e500d123a6270861a91a70094474431fa18e427c33c85511c720c7c7928f2f08b210d44448c8f038a099c54b431f9c720c7c0d58f2a863f154471c91371e46)))) (q (q (ReplayFast.packedGroup 6 0x2c061ef8ae588b2423a559c6d701fa04046c44a679b5e36cc0d68db094bf18e48424a4d835631e251fc5d707ee020c25b9060942313bc0d88b2b093e2acc15e49e3820203f4711498781fa38924bcc0fd020238824b8c43515be1334572496994aa18e421249099f6e18e47dc46618cc20ad241bc45f0a8d207e07e88198202389234fd0a50b4507ce35d890903e61a7a3d2d0430ec51d4631d8fb68dd318ec7fb4653840e1de43c188188a8f09ac3218073214a02cc0a4841889ff175427f429b81e202620bfc4d10e7e164c23940f582023baa05ec63d0c76385201fc0bd16ae03d405e803f027a019c6db80bd027a019c01f829b1e1602f42a0817e853700fc05e813d00ce150430281dd03623a7478882d714922b04183881081eb00fc3d280bd0a8203d40bfc4a3099a166207ac0f5017a150425184eb0362128430286ef09d2198c3be40f5807e47d205ec0bd007e0a6c32985471e1902f601f829b0ca61ba4786403f807e151c01f8b57007e03d414d860502fe3c943a880bd1a651d465e1820514d6323a0bfc0f5053600fc03280a50c0a0e0c8a68d3302fe3cbc41b88f482ff1d440bf8f3b191e11a61369056807f00fc58c80f505361b5c3748dbe84cb175c132403f8dd203d414d881f08d200fc8a68ce4807f00fc460cf091a25207e234881f1b7a339412582650a4e175c6e0481f8a8218140ee881f1a5e344c0d88ac1102234e444bc30713c511a6699881f1b7d0f262a386e885370a6c2a386e9053723045cb829b0c0a0f2405e889687930a6c46088970792358c052806100d60e0c081883721a90f2614d889708d22304302810307923a8a44bc8c102061b5c6d0429b912e151c14d48db84a2430244bc6e905370a6c4608b9685370a6c61285478a8e225c032838311b60c644b4914691e327f4533915891bb149c77248b38f0630022ccc4631166190a14dc6050536225c2a380670b311ba644b80670a8e18142ccc31911ba166437448dda2b20c6456581668537230414d9239103f092c40f48c1890e194a420c4cd0ec1012e1ef804a8ea3175c295465f84da0a145c790448ca703d432946438f061e5451f453384063002234c0610c0a11a4215842f0a7a1c82234c06108d22fcc390853281eb03d458c8b42817b018422287510cbe27ec05e86428f4f021c5e680f68b471e543c185a281eb03d408287a6906f181410283df009620be3bc878321011e9e5ab869b81fa1a6a34cc26701a90b562a081ae81eb03d416a869901fa338234cc24b0a4e20da16ac0f505aa1a6236bc24d103d1a6607e826b1a16124687791d285ab03d424880fd020238a209dc1011db103d616a8605020a03d409d86990ac2104c36b8cf0882718142a081af08251b5e5e38c548d3333ac36b8bc282770b5408280f523d608545da856d020220bc6d640f5820a03d43d3826b108204ec34c820521de3da2453d04311cd1a663028561188a1a6461c413b8276212607e810118bd210616a80f502023464125813b195e071c266846312da43023d3c10501ea18144208215176a15842b6882f0f4d210616a8101229a3462417c541035e16560e390370b0b16542c2443d888233c216ac43d01ea0b5408281011896081432b8bc319e11e264178036887b03d408280fd087a195c3c4482f8e761dd452f47898276342232bc1c7014e1334252875a887b03d416a810501fa31ac61b803f838e118c139824b099a00fa16ac0f5020a0b5421e8101220a3bd221ec5410946128407e8101099a129450d8e28807f1e241dd82d10f7e00fc15943b3899a129450d42d5820a0b541c18605105e210442485410b02128c09e80a71852000c0038657087a0c3c1598233170625c41d948499a8a04046d6881fa236294216ac10501ea1814080881f1b5a15040e3813d014e000c003850b15820ebc4f286e10dd20c3c1198849185a0b5240fc0f50c0a207c2a081c7099a2b04448c9e50dd2219e1838c12903f041407a87a784d6118c2748a5505721f1c40f842515460eec31386811afd1a6e8a68d088827258c5608b0085ab0b5402a89870c0103d608280f48793119c2098061004616a41e446978c7a4022232c26b11cd03d607a8b42879325640448874827f150409f8605085e0f2423288dc827f139444840f5827e15042508605158a2c645608b57027206740ee827d10ce03d434b85d513ca1ba43d3825f14211a5e0ee85410c0a128c250850b0bc22a9c34d869716a20acc37086630ade132a433c6050a82077425184a11582176c27588110dde0c3c37c88498cc613a209fc13f11ed05fe00f8bb8827f04fc0bf892f0706181480c8a730b9209b4424806110ce229c15c84e8914f26846e648499a8a43e433282b90f3a38246f48cf10c961924526413f870618140bf901903ba15046018b57027a029c58c877d01ea1294554884904be077413e897914a20b4409c819d098a23c41b6813f11811df605381c70a8218140d884eb114d05fe0bf877d220a3f623bec8f714e61df48828e068efb1df415c879c8efb09b45518b7500c2219c4d0877d199d2dd66bd8b3b840e404a58ecd7b1547092c332d0c9038505fe0bf8265838e13ac2a081b1014e18141c186ef09ba258a0bfc8f7027a2c640538b570a82077407a81dd04fa04e40ce84e90cca174c09c84bb02fe0994508caa91182) (q (ReplayFast.packedGroup 6 0x326a446c38521d915ae2ec888c8a9b172c2a64183811a060a0abc56b02ad00360db800c9aab2ba46a2ca97165d2e862758304920326144804305860a000423984b4860b0fdc2e4830481c7175c0718f8f0c6e0dd43644b659da20b4e07d8e6281770b4c05d8b1d9d96274607d8e5c81770b4c05d87f7a31e3ac205dc40f05a602ec3fb865582023b42289c1ab243902ee16980bb0a26128c29d8b648a270b4c5d080ba862f0b9483240bb8bae103c05d83170bae0f3624f84a3079a144c29d853100d10c5e27584e500d214c447884a1094a0c5c32a8d588ad30404760445782023bfa169cb1d081e1fdc1698d2a887f15a44e884a085a7177c207838505a6351421f84570942433422e84e5099535162078f7305a6177c012838507a243341eb81011c5e3b7c7818f051a8712c431c8a0c9a7736cc07d8d9c9a7318e47bc4d339d7e03ec7284b1d963a34ae77f8d2981f63a5268ecefd01f63a4a678ced901f639aa622c45d180313945d3cba70a622d525e1c5d30c0e1ac258ec5df004a2d7416f82db08ba069c27584e51ee62f0c1e884b509a20f5c034853111e21284252857102c60c1c186822103fa099c12287950f760e3c6f8845f16392f0e22e8ba189d62d962078472963b32dc5bc8d6495ff040475842d3804a0b4a112c6c923ba089457f4ae98a62475a04bc531012e063a480c901207d0b4e1698901896a13ac23948f180be169c0bc8531031d20361ee8940816f06b47b1405380a602dc1e746718ce220723e7c26d0be11996600880d2219030e54a840a801b0034061803f02021f3a006c0c3001a00fc1cbcb83008304040ac400d818600340208e4e8187030c1cb8041007e2e0c0ac866501fa44747124665850e3bb2061c397001a0104332803f1dd63bd41038bc31a3e01740618ed7174243ec63f4397807e23c40ac8b83007e23c40ac800d008209b44fe915905720b441cb8207163923c6882804111bb03f471446539ae615f4663400d8206003446e80410cca00fc082815900c62e844788c80801b194c00688dd807e2372006c0410cca00fc690810502b227f48ac83190b5623c415c82d119022ba400d800d01d6080c43f4653807e194c46ec1050f9f05644fe8b6522b1194e32980410f9e3b62329c8dd007e24041038ed507ba194c3e287bb07720e3c24589349203010401f8eec91bb24040208665007e33c446e802313f631148828d20988b092c01f826d218210ec6138795057242944fe87c902b1237601f866500820dfc46e8d1b0afa311463d48dd84962372678d1051dd933b60318ba099d740f43fc9043213a2a12480c0ff1c42240467587cf0cca388c62f8b9319f51f3e21b84150f9e1eec8314ceb807e31164788bae920300fc71247e388b2124a020c04117061f8a1fec3fd12011f8e3f18c450cca010403187e3174233aa622c6650082018c5d08c4499cb040c63e47e399ca1f8c0208ceb91e2339e63580fb18fd33963f18041188b23c459cc0ff0206317a595c2b913f92c7e1c090988337018c29f819b02c1124e2118b992092124c1dd47e38fc601043328b2b16721994020915905a227f415c8ae904062c7c614cc291a112ce633280410fc62cac332804122b20b444fe82b915d2080c58f8ce69657018c5958bc7063210dc59c4c2981f6347a5e3ce6901f63b5a59cc24b0f9e1054290874516720592595ce9713fa0ae421b824b0f9e12348b94b1f81d600348ac89fd05ea2a8600d887e8fc700fc3f18a4d9dd624be07d8e7e8fc700fc0a6c0ff02063892020c041029a00fc0ac8287103d0106020814d007e28fc4f181588d3f092c7ba8f96829b01045e3803f02b21f8c0808eeb0d3e03f422c85a3214a10640a6906f040a31aa34fc21508621a7c91e47e380822f1c01f815901fa1f8c58f892e8fc743ec63544158f2a1de454243d3828201e2020c041082a0f4c143c459050e168a020c03f02b204043f18040905f20bc3e287bb16562ac2417c205105d1f8e01f81590cca105408083850afa453468e469b9b023a3220ac03f02b22f1c6a1803f02b22f1c1e980f50b46116421a90a508290f4e3f1869b007e056461490fb149902162eb8675010a0f4a526c10114991f8e550803f02b230a45e38d430cca175c01187e295431a6c01f815921f6040463d469b98522f1c332869b188a13441fe873f1726115467289018bae0f4c27780830a5e475c2b786e720ea2a82373c6e112021b9a672cd5f049609b421d81a4988b1a6c01f91e302b11a6e3328c450bae13441fe873f08d61a6c1e984e509de020c29791d70ade324661686ef0b7617e234dc66517262f1c01f869b02b1311601f815918522f1c3328101125e0e142be8d1b187719548ec87ce985300fc0ac8c2902020106126804105a22d041028c7c985300fc0ac866518522e4c8a68c3a82db05b44214c3b82023472614c03f0cca2f1c7e783850afa45346b34c03804640fa5d0c37f17412ffe46b8edc97a703bc0284bcd82023bc23e7c9770f9e1f5c84e872b15092f1e01f8baf820a0562149c29302cd2e5e21b8076963b070487081e0872f3f644fe82b9163a017c1cb88f1199d2b1e563863d0e491196232904c970748942a28b9115670c644b18c1a83e717540f94665807e2acc0ac89fd057209343324465a04611925bac45f08292cae26691830f2d) (ReplayFast.packedGroup 6 0x3b1a4d3c043134e3bca568c0fb1cb1269e02189a690d303ec74246f780861bdc5c18ef3008621a2525c6391ff121a65c189a68def010c40d86f702023ada37bc81b10d2010c37b8043137304044dc486980860ebc22e886902022b42434ca4b008621a2525c043149604041388ef322663bbc82088e69497177c22e84cd004a2d7416881011dda06b47798e151ddd10764bf8b6f0a86117435884a109d610742ce815094232c9c2fd47498a8218141c085df004a1ac43a481c7014e1b9c26e877c93733adc0068ec692eb177c0128b5d12060b7c4e04837906e0ada469cacf137120de0d381628dfb437c86982b28a8f37bc6eb8deb05ae36f2141c4a31d4a127a09ace1d001a387a05dc6fd0dc9010e09a840f008602ec1414043906e151c0218135081e36cc4ba8db111a6369c51f85d1002e01ec6d78da5169925d65c8835e91a7010c2a3909b1b6520de0218db50a8f151c5c180430cf704048ad45478086215a1eccbc5059a173c15a834f07b105fe0bf8e18879b1e0c3ca890a80870f3402140bb966613bc2ed83810946127c0a180bb147e174425b905481772ccc0a18d72808702ec021867b1706151c41b8eac8a8f010c5c1867b0176103c22f897511a6151c17786391d5525d622f8a550a8e064c750467b80862e0c4de80bb05ae42e49198780808704d4207804305072ccc0a18ba10505010e09a80bb00862f1416682b5069e173c0ee83d985ca0dbc4fa8974808702ec09a804307b23c142e8867a87b30f645e149bd81f6040472048cf81f60d02464cbbb1c4119ee00b83d9120248ba1ecc0fb05ae0d041ec458f94963b721a0c6391d3109a60ec89bd03b504d605d8135001a0d041348da2868304d45c1840f017620dc1a04269881e0e5c09ac0bb081e04d42778b31093e007c252858f0cf60a0c8a188c9119e37446d18c4d04d23632467cb31003e02ec4678daf032e312a467c0bb01f644146cc48c99b2203ec827458f826a0f360d885210176117c64b428389de176c2c7849f14220f3425b88cf0d3a1b341b482828cf704d40d885db081e232450884ef0cf504d609a8db5026a215a0bfc6391c2d04d609a80bb14da05fc582cb3b1dfd05fe59d8d28826b103c09a88d302fe29b66f68ec082ff02ec20785d7070205fc76f8e2f127e296c58280fd190e349c6b4831e82ff103c49f80fb02fe31c2494ca55032520e60808dba826b04d4381cbc31e0904d605d81350e0625a47bc47038e060b5c48091408e0729b459d900a8aa7174c891415d9676403209ac839008702ec4948f05090e240421285b702ba429422f8273008606ec5ba80b30e06154c0a4813492532f0c05d82d714da0b5c7e58929032529b631c83d8949703ec73749d39e0a240631c8f0291a72404224483991a6274c07142258b5a16a42728a4a8177089453685df004a3dcc22e8b5d09ca20e405d8c45111a0b3448c82b5232a1b541d34c4594da02ec6228e15a13e1172704c101103537b607d8e529b9b03ec6384dc584e2148a6dfc0fd1c39311611280bb0892311476f81ab1d8131165368225017611246228d2581f639c2622c0250bbe03ec42688951ca52376080871981fa38ba05dca6d004a177c5ae80bb17060b4422e84cd1ee6089438c88dd1b7e44f246eca6d004a177c5ae80bb17060b4422e84cd1ee608946db471994da00942ef8b5d01762e0c168845d099a3dcc1128db711ba44f22bfc2db05be2ae42bf80348a2709345f242d396ba0b4428981ad1d7e30ec69240bb94da00942ef8b5d05a211742668f73044a34ac622822514da3dcc2ef845d099a00945ae82d11b6e29b422e80250bbe2d7416884cd1ee608946958c4514da177c012845d099a2d7416880bb05a608947b98d2b0e322f0e07d8e9a8e3306b46e287191b0902ee2078a6d004a177c5ae82d108ba13347b980bb1786206c0808c4597323c1213fc37104fd2f0e536840f044a31145e14dc5835a385a6e0c0fb1d3136fe07e8e2d035a38aa6decdef035a37b26ddc0fd1c5936de07d8101227d368676e81ad1db52e660d68f0294db2d945cc8a6d170135ce2ed8a1097332d946d08b65170635cc5cc4da5857244625cccda517320bba6d0cb9117012e6676786391d9906561388194965b195479044d389a62e622c7c58f1659362e7d186391f49360624c82e48e3309445f245139d7a1c6469142d380264852112c513044a2e041698ab3956648925c0cb811ae703ec0808e329567289c2a28ab285a7144c1128ed105a608962e585d7043a1f9c012856b03fa0f14599907b144608942fd87110592260a5d0c8c91666175c0a18a10955f004c0a14211886e2aba005c381003e003c108800a8a27178c05d85131ee62e846b982f71d7e44cc5878ebc9ae7103c51f8edd22662c3c76d4ba1881e175c0808ba08a27178c05d840f147e175c6b981010a263ac26b9c40f17432e0c18f43ed85c60fb2198c21d06612d4625b8b5091a737745d040978b4e025a17bc5df11a5088617b822083bf0a940ef414b802a052a442c5b9208d1f2e15d87ca8d8b0a64442443f8b4e10fa112c2250d891a964b186a496a712dc5a94bf78bbe1aba197c543065d2ae68888bf68d431a8425149818b522ae22d0c58b0b411f7600089808acb17643ee449b8aca126a096c5dd025907de33981f69ac70e140054c9b85ee))) (q (ReplayFast.packedGroup 6 0x64c2778155026a2e04574866b0086008c251849f0b4212e403441558086008c2ef845d16ba133416885530362154c02180230bbe04d437b81a502aa34ac1078d2711be3bca2a9c5df0702154c70486f788ba19ae5748a968acb10e453b41558086008c638881b034a311c66685df02a9069602180230bbe2d7416f845d00ba2a5c0d2843f0cd513be0c984d19a4a3b7a0c9cb8303260e5c26881ab1d8d134602180230bbe117470a81b916ba133402e82d107fa30ec2778cea87fb34840d68d228373010c01185df16ba0b6c22e911109ca069455c8035055a0cdc0408c1a834b008c13a86c516e1064e0218023072e3b6476185df08ba38545ae84cd05a236820b4c04308ce0faa09ac04302d204d42b9873f07fa06940c98ec0834b1cfc02184d108aa0ff42b98b930aca1bdc31c81b904961d24779826d086e06923a4c0430e7e0ff42eb810101f60c7c34f8340837315cc2eb8d270372361237bd1511222349a2b2cedf22aa35920dcc1010e91064e080881b170637b209ac1690372159409a8a6d049611040d58483094a127c25084e50d463fd48858ef2826b07742958b83103609444dc844103ba064c3a3810120be04d22b2c1b902d215947b3824b1dbe442c7e4456580862e4c0068eb315b60b5c60841b982d2010c5c981b90aca35240d586f70c7235e401e8d848def24d410389111a411596295800d170622e40808d14837334fc0068d6482d305a42b984d108aa010c39f83fd0bae2e4c1c085650c0e40646c58f950dee06e437b8f4f0ecb2e8c41446f78efa352a0b4c043172605a437b876516ae3564128803d18ae362c3d4476580862e4c6a78f531efe26741288483094a127c25084e501023e5237bc0430bbe1ec409f806508ce1bda0b4c0431726103c3d887650fce1df421b819304a21d1c395807902d2207c82f881b131e2b5c408481f835639123f3c40f0fce206c5c18f888ecb103c3d880431726018c3b247e79e9e352c72a88a90e8a10523b2c40f1036113c12f86330eca1df421b81930e8e094482f899b0c5639723b2c40f1036113c12f8d4b1caa1d9456d843b02d6301c46147b18086008c1c085df08ba2d744fb813f05b60b7c21f80350cd6154c2978c188cd70b1c25e866a8efb06ac69e47659a963e147c18adb0c722e221b1c3631399106e21290d705ae419c20d8a368e931a7c18f40e3947e038a1d0c9d901a1038e0218023044a2e9c1d080430046089407145738086008c11285d708ce250c275902a8acf080c867452b808601942338541121d00f601e852a8a3308a4867413f8086008c6a2403d8b7e010c011806508ce00f42b3813f0d46139425c83cf0a322212295c04300ca119c29589430b7613ac80a852d097a10a42b988fa8def14b4813469f8086008c6aa460f87ce238a2bac2511711055621b88df18161a7a021c57502aa010c75780431c86055646e80438086303c0aa877c8aab15547e44575808616c4021806716de150c27284eb031e15d403441558086150458c860502aa0e042e790ed027e000c0e380a70cea1b9c379866310f6255c0ed459d81fa38e2021c043134d103607d8e668087010c2068b83130e38e2206c043170610322b4c81f1c7113be31c8eee883b181c446440d820238e20aac15504ca1bda15eceb701f6392a132cddd1886128a0d8cb991a5505561d786f702aa09940d88dd31b9613bc7b98b311676127c6e4801f156e37442528645189906c620e826502aa1bdc2b482bd0a862dbc033859d094606c40b38e1109ca13ac18382070e42299467b42bd8dee055459982650eca176c2778b3103622cec24f801f0a5a2e2c5d482bd0819107613281550dee183c2a1841d03623782307c1550c1e3dcc3d8460f84ca05543b242658dee0554132860f007e3752307c15504ca1bdc6e487491ba909961328b330dee05546f8860f1b8e150c5b784a1086212941368db507222354825460f82aa2ccc41d42658dee05545998de3083a21120aac6f702aa09943f3860f0a862dbc25081b1086212947b283910f76190a44bc10111f91f9e13286f7007e05542b4860f0a86019c0b388971d81183e0aa86f704ca00fc2324569833a0d4c58481a284cb1bdc0aa856904ca3d6a2b4c6f702aa099420e84658ad23c4a132c3c90e92057675881011e0d055637b81550b3a099459d815d08ca24fc7578c87229a03f400f8bb919f5119623289bc82bb1bdc0aa859d04ca05745968ed10b3a2cec132845d0fce13ac03486a323ae183c361cdbb1d59183e4808f030c1e38ba2cecb3b0bae150c5b7806712fe107425084a309ca13ac0c7859d0e4217e44da8c15185a1b0c159831305c9057637b815504ca2e440ae8b751d852e4637b841d1f112cee13285d709de06c424f852d17160af43514b2d84ca2c160808e4282bb2dd48c0415582aa2ccc37b8b2d02ba2cec582415d8a8606c40ae4b3b82022cea596c15517222ccc37b8fa50362150c59641558dee2ccc5c88bbb02aa2c165828b9116663b420aacd69209a1e0c3dd81011676150c5b7815509412cee59d8f469ad32cb42a18b6f094234a621884a5192f09342414c458a86019c5624bbb97222ccc7c48b3b1f912e4659986f7083a2e445d0c7191d5d2e46080841d1c852dd676f841d02023cb2599c6f7079200343a48b8090d321a47784b2795a2) (q (ReplayFast.packedGroup 6 0x12ec2759004818f014c0218023001627ec0638b830892362c62b8c2b084a0c1c39588b4819b002c2248154818f014c5c040ad801612fc04140858016010c01183f50892315c5d38b5501021bf2029c0430046002c4fd85df08ba2d741fa8449099a13ac1688b5500d2148429781b11a562e6483c843b019901160218023001627ec13280ad07f212ec25b88e116a60f3a005c00b007a2e0c381403d937a1b0a005c0c703ba0f0c0218023070200f458a800b0bae08942e58b2f0b8a133454b8169185a01140318ab30a6206942508c15094a0c4c04283d700a624045064085854e17fc17e803480a706c450683d7083501160ee80430046175c5978a9702d2172c1c084cd0ae62c540428569008a240481e87f913e6422c71786d301fa344a022c0fb0682106c08087f907ae084467e400b8016031c1e180451706119c029813314961fe4845891118fa3bb471288ed1ddd04ce0298045001600f4021838100462c545c180c7078604cc480842521ae2b9c61c8beb1a4104ce0218023008a2e0c0298133099a128c3f48521152a0f3c22a841901f627cc1a0903c82670f0c0218023070200f458a80c705ae033407d834115cd014e01e804500162f1406381dd059a0ad41a782e505f628745c184a505a20f0c0298d2b12aa321a029c0fb1a5625546384045818e07741e1804300460e0401e8b15008a014c20684cd08a615a40ee804502d5014e00583c3007a031c0ee80450a56014c71c810118fa3bb471284331ddd014e01e80c703ba01141e1804300460e0458a80530086008c09984cd0946127c29084a509a6286431c8d22826704d409980fd229e3aaa099d14f1c55014e0218023007a031c0ee804500a6133425187e90a422a541e784550832040407d89f320e638fa066c0fb0199011609983d88017031c0ee83c30086008c1c0803d162a002c0078045182e050c4ae840d099a15a40b5c04300460e0458a805312022b9c09acd2119f6348c1fe84b1215e1c6a066cd0b035a3432063c3c30086008c1c0803d162a04d42eb82250ae6172c0058b2f152e0c5c0b480cd164e0cec0318ab30a62362c2508c15094a0c1c0b58d17086e031a0b5c04302d610dc01180c7a05e031c12284550d310cee02180230bae089418b8b8082d703ec6804169897a141209ac043007a04d40b5816908ce3b1c19d84a30a862b4219dc45315a105a601e8043004604d40b58381162a2e0c1e181691b160cec07d8ae71a2d0cee5738d0082d3010c0118381007a2c5409a8b8302d6018c1e182cd178a2ba415a8641069e0c1c12982e5132e0dd417d824704f6287425c88e101aa037412187950e8a2e5c6ac41358086008c1c0803d162a0cec09a841d02d20f642068453164d05a622e8169099a0ef220ec03d026a103c27784cd17020ef601e80430046177c5ae82d1083a34ac0d68dc1173104d6021803d026a2e02099c043026a41fc09984a28677010c0118381007a2c544698b80810b010c01185d7165e2a5c21f84eb0016172c1128381162a480c042852f019a306c648831511760ef454080d7000609ec89a833a88cf16c4229c4eb09ca010c233902a881b010c251849f050614b42298b0a87870f0c2068ede89df128c83f8282881b34941e1cb83027f232407d81011c6904ce02180231706050c1668bc50cea000c15a834f0c16278417280db06ea09ea029c2d71b6d01160218023001e358c0a18133008a127c3f48a9500a5011600785b9169a0b142df9203008613941e18045006a020456041338086003c0118381162a480c0a18b2f027e139429789630266306c18a8d8105660b1401a822917a50c5e2e58a23043a3d5c4d5907b0d9217ec13b803505921c420cbc40d1da905ae01185df14462d744d5843905be17da09ad2031446444401a85df1355028e0b588ac807b0c5c051803d026a29b42eb85a114be065c78187190d3e3aba0cbc0430046175c5978a97087e0b5c07d8bd71d320ae434f819315860ad2051c135007a0c5c277819701463b0416b8e5311ca3dda0cbc03d062e195433580fb032e3bfa335c1971d29195609a83170b43373464344ef9c8e00f409a8553062e3494277455398f203ec63344ef832e3b6218bc03d001a14ac5c182d3903606e60808dbe8147028c63140d9884a244486b8beb1d7500f60dc803d01b22d920dcc03d01b2010c01185d7165e2a5c2b98b5d05be02dc0d288dd103506c64678900834b018c298830d02f705ec0b241938b8e12f4165866e81b3010c01185d7165e2a5c21f84eb044a02142978c2d1836306418a80b7062e0dd417e86ef0b762c9205bc5d700462d7416d8221006a09d45b8403d816e00f453640b7807a14ac5c1881b15fe14ac5c1881b007a010c01185df08ba38545ae84cd05a202dc0c9863901b1064e0808ebc81b3010c5c181b900ba11742668e150bbe14ac0118b5d05a22e0c40d8425146e040482e82d31d7502de05b8f60807b04d4021802301b2119c5ab8827007a05a40aa8bab0a862dbc6ed83d082ab1bf462b40d9826a064c2778155034a06c46c587f90aa6168476580d91d9916866c585b7214a1eec021802318ae0c4c186831706ea09ec2d084a3093e148409384a513fe1adc22a84191f2516866c585b70f762a5c29884a1094a1adc4e845538ff2329465387cb18c906c632a881a834b) (ReplayFast.packedGroup 6 0x125c84b4573a14a1f222b4c32d13050556031816502aa454a281c1c3049635ec2818c408a7b03f479e452b8a5616dc0258c410e66333a295ccaf19123ef2288ced71dea04a439345059dd63ecc7f688e91fd1134e260871688f316dc3e280fb17ea3a32237c47909a611ba27ac0ff1cf913be5a28f2e89cb13bc08184e488f3176480c84d308f113be71180ff1dc513ae77184e581f639d226fc0fb1d19134e16f82db0ac911de07d8476899f3bd46448c7e83ef07dc80344c38bb22d2a260c0ff020638ba25eca110bf91226320803488cb17342324477953224d2233cbe91cc9119626083a487ff0ffc2fc445d87ba0f7c663445388a627544ed861909bd114e13384df0c3e187453e442f82063b72036c16700da058220fcdcf086a1ee44f98416844b002c112840c87f305ac0dc800b04c90f0e08183c2860b009481f84b50b260c121e8c5c907ee300c2fc850f0fd50f0e75b88d71d7d0e6601285df05b2133c4c84351803a2ee2024ca6b07f2181400f85df164609240a885930786107c59a8049073208dc1a8857887870e044b3437787be0d3e21b8b2085a7129c57641f383ce07cc1a78780857b17542fe4287800e2e72119c3df15c105ae16981b902d60af41198459081e2e0c40d828714723acc7a78dcb04e220fc7cf830709aa0adc3e182e317f23d92119c2bd02d606e416982331baa34b43fb423388b237541388e4706ee30bc17182b7060e304c40b812104650dde723827108b2103c7608f7b17f213843e18adf09aa410c4f984371f3e35241e1881a829305240a38756857b05ac0dc82d3057a0f441c2857d081e2e0c40d91f3081e2e0c40d8459020243a41bb8d1487a30e142be83d1085e117407d87f708a633fa22eceb11a2a114e20d84370a4242a2217c3d1050e3d3a1e8c3850afa391c1548ec101f639448988cfe857b391c11980fb1602318a119cb0118e905ae15e81b902d608cc21786050a82071c26683d10f5510be0b581b908ca08ce03385431706128c26682331ba90f46609830719320ada119cc13060e2b7415b416b87a206e4169823302d50aa60108b9c846701941c283af12fe2eac2a184a109461294266842f0afa30542068b11061a0c4c617815d046646441eb82a90bf910be2a184a3099a12842528b57085d11261c883bb08621154214442f8eb6327220ed223085110362a184a10946142c27c859312a5024e1fa809308510ff62668c2287a30b4c72343cf8e4a220a1a6c4ed20b50b4e0dc834d05a606e41e783d121d21a1c20e85210946133420683fd00c6017c18389b6883b1fdc20dc45908321f448108a9f171e4072206d0e9099a25ec1fe8307056a16ac60a816502ee0b3a1fed0ab0f86410c122826d0fed0fd64bd84f90b2e05821e8c1b917060f3c34383f50f66098c2ee82e307a10fd669983cf03721a1c5c184591a7224121eccb9d0f66098c2ee82e3130a0f461d88301059d0f3e1a682bc8267410c4f981328787017c09940b1a1ea02c21dec26d0d150ece26084c30c062fcc29e890e86c317341ff86c10bf10d3e37f875e869b0d340dcca9101fe06e21a6c3af044a05aa19ec46309110cee2318610854f277c36e870708ea10ba0d8c06103610896033854302d2089212dc4a10766128a0c8c3dd032108462db87c50f76096a0c8c1910c350576108815d054d0c5e0828e38854f03fc725415d82ba0a9c10842fb81fe2542153c03f01fe394a14ac26d07ca17c2108c211057909ce136864517d612943c1849f0f8a2102108c16b02ba073c10882659d6a03ec72442118a86128c26684a1094a084413282730b323742139c5991436372a132c0670a86089625184a10362110c60a8429061a164c1b6818e8423467c0b485430946133425084a51436391a0b4c5430942128c28580670976110c0b441cf9c9a06e607d8eb88363111400a814b039e251a0d6c5e10b8906469148a0c82d7225c6df8e9c82bb3d4c0ae83c91eb505a65f9842882ab0cf41b086e48277002c17b8e68810b021444a41338376117c138895b0e6103a622080e881e740f421190432042242a074c26b04a2354c47585e916c5038e21b911681b3244477540cd81fe3a12056c01107f2007c00585b507a2164c05687ea818f092c12140ad8a2216b4079409187f2002c12481510b26024427a4085a14a20a2041c62b17b1014e23b8932808b14a452e845f04e606443c987d1069a43443c5884b016218948e28485052a03a2021c62b17b900f60808ec8804704ec793400b8086008c598800b04ca038c02280170086305c01e800b04ca038c02280850ba2005c03d8b4d057212940218a79182e014c38c8082810b002c2e88017175a01ea041ceab0e363aa2029c00b04ca038c02285d1002e01ec5a682c912ea12dc0218a79182e2d540408b8105ae03ec1a08284808b002c132804510d2002c029800b018e021406680ad026614e42978069096e020a063c00b008a010c01189fb0bbe0fd45aa8c311a6614845d187f4808b002c0228053980205a2022c0450016099440d805313720332029c0430046002c13285df07ea2d5404089a8808b01140058053018e05545c1844902d62404643908501b106966908c39157634520b5c2d7036203ec3384169893e12dc5d34155818e014c00582651036033409ac00d037104ce2df84a10946))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c4fe8a410572066a0aac5df17b6041418f89fd02aa0ae412681c324661dda077c5df17b600940d280ef02020c7c4fe8a41057202b40cdc24d0336140a0d2c10302a61094082877b063e290467580ad0349054e31d863d1e01012630283c9009228d48f285d90706181451a9019140613647e0824d0ece272a024c20f0092138c3028bf107e2177c1268fdf039e3f62024c20f0c0a01247d585d30d61012626986050792177c0128a030d5e0124888827f073a0c1c0a9820316e2099c1229043237e40f431d8696843f441c7d4420f841e087c271c3c919ea13661e48d04843f18141e481dd17e20fc42ef824d043e073c277421f9cf603f433c420f8c0a083c2e986b11f5a3ea4126821e841f083c269c3c909de133e1e48105217d083e30283c90bbe009450186af0092444413f839d060e054c101820f16e2099c82290a1020231fc31d8c8289271ef460f418983123b5223ccfe90677118c5f342138ff240f444e908b13e646cc2208cee8267135409941bf849a118c1388be70ec6013c3c8878f07b64124868878b213a0eec059833b0c4e070c0df81210b0618bc34082eb09c6084c3c687e488ef12ec2a0859488d7118c1a5442f892e104622d849287fb322470343fb8d76199c49589f4867b0cf477843e9886244e21e9c27108c6304c1dd814721ed0f463a283d2823f09343b1804f023e1e3c0178914823f118c1388b5b0ec5021e3d3811f010d0f0e66683df1f750e6666c83df1f910cde2e684bf21950aae51a8e06843f18ec4e540838882020a0e7c63d1395020e138808282a305445f3419b8f4a1dda0becf3b0a46323a0bdc24d139504762ec811c82a3117c6fa413780ca04da09dc4a307fa128209bc54315d212745538bf30e4210a208ec385203103165ab80768123173425f81af2286108447d83a513ea0cdc286836f0d96288203bc021173a01da03fc0fb027501de048807f00ee134c06285df14e6047417b8bc6823b3ecc7f68611183a130c4fb8fe90c1e3312048c1cf00ff0314048807700fe134c84a82f7085d01fe03f84d3018a177c53989f70122307484680b78c7a1ba203fc4d3018a177c5398077012202dc03f908d0c7a3ee47788e8510f23fca05bc5df14e617dc665407f8986134c06285df00ee00848888b5d09b2307455c80b705b616ec08e83350bf20fec09b805d184a01fc0cd8068826f0e0400c91471849024606284d30bbe29cc1e14077818a2f6c062817b026e054403b817c810b03b404c4077849a134c06285df14e602440108af9112a295c3a2821f199e310421d808500ee020c22a80dd04ce039416c421f89a603142ef8a7301222be48888021112a42941268a570372083c55d81530eee0c1c821880511ce099c5b889d907d2115423584190e1e148448986e48373393c77a415182fa05ec26980c517b6177c53980911fda331409b8fe90c56238c1078abb07ae24d43ba815110021e2c22a862082fb073c0bdc0c517b62be426980c507f2177c539809102f618f426980c50bbe29cc0aa865109a603142ef8a73004215cc042831f08aa0e620bdd08d07f105562fb80cc80ff14d403f817a826f177c01083d082230ae44fe815881df104477c40c5818a04dc27540c580422e7409b81b909a603140778fed08b204443b28d7f15f23f0421a8579008222242e0874d19cd044609b8021173a031477c40ef80422e741e48bb0818b04dc0108b9d0372134c23c84cf09c211ec0888155018a11dc60e817d04ea27dc10f80ef0b8215f412f8633055511de31c87671fd62b647fe417d81f6339c734860d1d110316062850482ab04442708af900422e74269804106320554290909714990446270847909a6444401083c900ca04440be863908ee2ee42888c1d0ece35f45648ffc8a23008413a88aa88ef18e426984770ece33443068ffc88ef01944a283c90042444460e8275115e03b400c417d89a611e40be8ab907670ae430d417d80ca0f243028021222209d436288af0c0603b4295411189c211e457c8a6b049a097c23b8639022233444af8ffc822329ac57c806509a60f240108c1d06e20dd4362817d025e2494462888b153204441d989ac899f04dc0dc8479099e144477a8eeb15b23b5a288caf91dd6347c22c8764899f04dc0dc84790c32133c77b86390a21186e3b99050899f04dc0dc806509a60f2430284790042307413a86c50c06133a30cc47914d6133a23cc021173a134c26184d9183a1814208861108f203ec34d4479973a11e2308cfeb0b6b18e484644119dee2c3c775413789a604dc20885b500422e7430845b58c7a00845ce863b1fc630740ee83c90b6a041433c46118206182e77090951dcd104684684108c0700845ce9111131622bc077857e8be30f743ae4137882204dc2fb8021173a423431d81031e01175e31d81051e9113660108b9d0bb2130c2bf8b5c826f134c20885d70bee00845ce8c1d098609d43018baf049a27f403182b9038604dc22a80d501de17c209bc779214a1dd482484d91de204dc76e4603983a130c0108b9d184a33b42f8c1030be117de31e908c8be33bf46448c848baf134c1e48c248b6b01941e4827500421b140fe441182d644921e1c021078501be1bc806f24790a0653782810f76124c20890628b33125c3f14573887615cc44a4579826e429444a4497892a) (q (ReplayFast.packedGroup 6 0x103c5c180ee825b00c4005811781f639f2077d11113ca206c04bc149012d038622f8906812f117c1388195102e148418384a1056a1b943318962809300c4070812d01c20124018800b01de025c7ea87b304c617741718c2f07620ae465c86a70602179c33e8fd0812f03bc0708049070e00c400581511756150c03384a1094a025c50981cf0851025e25184a10a16025c3d982e30762197426540ef81c2012401881170ce6002c077854300ce12845098d290851073e2188c9681c3012401880e1054e073c09e828704790a9e070800b0ce63b8411ec00b0a82029c58c8605038e12941a38d1b15a605ee1258431090503865c18041027a0a1c1c3800b0a82029c58c8605038e1b9c509850b0ade3582024c0e100920556018812d80163ba2070c0490062038433987b3039e04b409e40e180163b8400584131da50126018800b009203840aa8fa707b23f520aac03102aa0546080815082ab2eac2a184a102aa1ecc13182e307620c0432e82ce82ab150c250806700163ebc5098443085105460058a691e690386018804901c2045e00580fb1ce50386339800b01c2150c0338347142610a42c8832f1f6103be0808f3681c3040403fc00b1e6d01265c1804900fe1ecc096813d1c1101fe0058faf08263f52024cb830ce63824005841323d100c602480311b5a00c40248110806300c4024807f01c20c7c26f40e181de00c603f804901c200c477583050bb2116c153801d0af103be0248617009201fc0708bf90f8627cc26a87bf213a04040ac83af0ce611ec270847113fa0c6415c81c301f639fc22d8419149e148411e80b3030e045c0b38163114a017c25789c880ff012403f8efb00fe012430b407f80920384018807f1dc60bdc775407f81c20124497807f020209c40aa8f2e819b0ae4613407f809200c41c3807e80931f04077859901de05ec02480e1019903be077810302a22e740128ee881df0384077803100920aac08182f71dcd0aae02480e10206073e7708025173a3bc2070c0e1039e0aac0708efa85570f245db41cf81c2185c07083c9020238ea0bdc2e3056e0c1c0e740e1898205ec1e480e105c60adc1839239039f304c24a8ad481c305ec07083c9020604140e78eac82f705ec5ce802509ea2e7401284ce82f71f040a8c1031ebe012631e817a806300c45e3803102a201240188d05168e3d02024c04900620aac0818ed5158e3b72155c03105563f0c1e48cf4855700c47a083c9006234120becfed0c723faa08fcd7f0c7235f2018c0490062047c617817d00fa414c00e8633075e382c15584711bfe11646d683af09c211ec55542ab849a414c6d68e0b075e138423d89b32066097a0becc2f00fa0074319837f075e0aac238830508f2116c1d7847b020205643a6824d04be26940be89a2855701f400e8011138e0aac080830586763bd2155c33b1e7505f62708f98823f00c4024817d023e181c1828c5519120aaa08fc835054e047c5a38040823f118c138811f00b60cf645387c282fb00c4024817d1c1a0124018817d06090c7e17182b7060e118c1388c130242205a08fc11f19a50c1608f8cd482fb181451a817d07fa31520bec605146a0f240be8101054f047c63f417d84e205f213fc10302a500c60188049185e01f413f82a7003a18cc082815914822e3412f830484ff30bc03e82a7063e09fc2db87c50206104419e431f80fa0c7c31e842f06763fca18fc4250ef604140ac83a313f90a9e00e82a70022271c91c4305875e11ec0818db31b5e18ac26b89b2854f30bc153427f8c7a09fa153c011003a271c03e908d0c7a0414126846b1e89087e31e8e1881c30f2491c4031809200c40708525168e48e2070c0e105c603bc081820f092e3bca107c271212503be5a38bae81c3038407785c90bba23dc29240ef820636bc6448c4a81c3177407085c911ee03ba070c3af01c203be081811f190d038617185dd06fe18145f89089000e0acc15382b68063012410f820f039e03bc2e483050bb218f426b83af153a0f5c49a8203006200bc2ff83f301c20f5423d8858860b314c84a8c5c843f012410f8759060a17642e488f7023e337a182c10504fe0f2408f8c9484ff118c5f3900c843f087c3e040ef820603ba10fc1cf0091083e3ac8103085e3bc20e7c63d09ae2802077ca9d18960f946d7404980921dc402480ee834b149441a41518206369a077c0ef1069044607d8d9681df2f6c08185f71b6502b631d863d19b5012605680491fb602b402484f4815b03bc0568049060a3f0c02480ef015a0c147a040ad804a2e74077804902a202b47f7845f17ce4002056c1110c7a1fe43a08025020602b40828a4102b105467a08fc28223040c78240ad8bbe02b46938c87157a3bca077c049022205445ed80ef1f85066e79c8f2c82a300942ef85c9096a0fdc5ed87eb130217e2088c04902223f0c0248f41022300942ef903317b602b408890011b8a3352088cbdb01df040c48e817a809301240778111043e17640a88ed7020209c418f81559656309a0a8c02502063b545ff82e315e1044618281511dc609c40808111184d0546081810502aa182a077c04901de05447de85131f6505460818ed50a263b62077c0ef02a2040c77085131dc905467ec81511f9d05565a3815881df03bc2e68b2302aa066c77a85131dd5066e2ef80250202) (ReplayFast.packedGroup 6 0x1c4c07b81f704c60b840e882b285ef002c17b8f3687e7002c00981dd09c6004c0ee83f3056a0c6c1b7841087e702ec00981430506133400582c906360adc168811707b3002c16990710f8d077e0098b4d001602ec0a181dd03be0dac27a8bcf0506075c266824707b212842c5854f0b5a13e417082b7060e090c3c8904920420b4c155cf3702020aaa1ecc1dd09ea0a0c266800b0ff6142c27c82e1056e0c1c121879120920b4c08bc1171dd10b4e1dc83bb0cfe0f745af8c4f08be32b20efc013169a0b141648143001600d412c81d7054a098c250849f0b16138c2a7864d03bd098e131912117be44e2131c283131221440efc095013d02ee00981430ba201ec2d78b4d096e0b2416281df05a6098c25a8315056e0d6c04080ba85a7004c2e88b4d058a0b2403d84b7028620b418a86f90102306c371426383be004c2e88b4d058a0b2403d84b702861be45c1898904c602043718c1b062a00d412c86d084c7077c0ee8013001617445a682b900f612940a1826306d6160418a8bcf056e24f4168824714a2140c26590f907b20b4c1048e0e84c7077c00981430ba22d3416486f900160b1415c807b096e129412c893d04060204371826318362a9c18383f30996140e6fb8df90e3637ea265c4cb1c1e31643ec8e02899748dc169c6391a75077e0ef8a830ba2004c5a682c9058a077c25a83850afa125403d814309961354169922f1c2d0b4e2e88b4d057201ec252814309aa48bc14cce190e36384a0efc0130ba22d3416282c900f612dc2d781dd05a60a64281803504b224f410184f50636077c15b843105a2098c0f289990f06148485284171351140e0ee82d3053217440098b4d06d62f3c49e81dd00f612dc0058385004e2d8420583a889eb002c271c02724290a6600985d1169a0b14164807b096e16bc02e84e3006a0964076893d01320a64131905b0b22164c06b44e38026174403d84b700160e1413186070b8a178426fc2e109da0122267c353062614ec8a942d38026050c16984cf09a7134c11244d98c72337a26ac17f1a5a08f2269c0fb13a5133e00985d101e5132e170804909da40da25ac03504b21462257c6391fcd12560058e7d001603ec774440386260ada17cc25108760be217fc00f0462275c4a682f300a20a2c17f851a842b08c44eb894d080608545da808f17090156007823113ae100c179828b00a9120e679837b1a6911de53c847688f3005c180447788ee029a235c47516cd11961049114885f005c53c413d800604f2055c26d04a2354c055802f122d109e2a1813a88270e648c8441186e20cb444f43fd8c0e0ff2028c1d705e60a2c02843fd870a2e1a16bcdb505ae38621fbd0d71f6a0cbc4e6857d19590fce1358afa87e3151c6d343ed8ea23eca1eccc590c72316a1eac24718210ebe4e78d7b04a228c20a4c3dd0292145c3428ab0874710dc1ee88ef14e242b21cbc7bb214a1b4a1a3cfe907ba1992037c43b00dd05260a489cc86833c3c380433d8ca6380219dc68307990cc61c083428163118c058432f94aa379a18fc25903ad0c16136845914850c062e88459079a1f1485283b714c248f217bc1011dd10b4e3038560858736bc16b8e1085573b945f58c7a854f18ec169429f8b7e1b6a143ca2307d9099610d833084c7002c14f423d94963fea024c049056508961a08e9a8363002c0d841f780160d1a0c9c6f50325052e222814a83eb002c50941cf83ea07da0dfc2c3008106d603b8f54832b06d40204031836e00c203bc0770081063e18c87fc82f71c048758b0c8163220c06f80b082ab0e142e684bf035e1714835888514a6450a0a8caa7031d052686b8492824305ac132411b94de1384566404187f200c6534803102422e0c0a48041023605ec0ca8df11b5630ec580815119c5046e0188041029204845c1817b02aa37c4702891b19f22c0408d8c5c82f7002c2a184a309421334252840d14260d4409584311be20e443db90491bfa0ee41ef8c5c824301040bd81211b6905ee0188041029204840bd8da7035636aa0bdc12100620524020800b0a82029c58c86051426109c2528ce302f6369a0a8c11b189505260208151029236d20cac00b1b510526020814902a200c40058da91b6636ac22c8b0f0eca36c459b8ce2829305440a441558062010400587f282a3010442b803102a20e5a0a4c041006205241af4151806204840a4c00b03620892090c0410cf5038654a845108c9025e4678bc28093127c30486a0808300c404b8b830082012409080e102aa1334251852104e23bcc89787930d023c12070c00b02a1025e02480310242010407081590e32012407081590062010404b412d8c722b8a04bd11113ca121c0ee8463012e0f4c266849f094a1f341ef81bf2119025e04b83d31daa3bc426691431dde18e4571898681c300c402080e117410106024803100820486171812d056e133443340418292012401880411706073c26684a30a4213847fd81210329073e024815584e20cf451d4041808205260248031001605440a484e1137905260a48b0482a3019c2a184a3068e13342c8886702cd052688885410c0a2242096c2e3132a0ada077cf4b140103860058541014e2c6430281c708260d1c509850b0b4e3582024c0e100920552070c12d009300c4024840f1706206c07782e3056e0c1c0a480e081df))) (q (ReplayFast.packedGroup 6 0x4aa02bc0a100ae004c0a180bb070a15f44788855015e15140ee844b01822044186815703960b14159879d05a202e2060c313056e0b4405c84d3228102e60bf8284815f004c0a183850afa23c442a800b05ba285c04f825913ae02bc15a82c901ed02be1868157006a03c4890409f85c2100a02bc057070a02842be80130286002c05c809f015e45048a280fd1cf218e473d40af9bf237cc6c98dfb086a12c453d409f81760284057920306a6030404f879d058a072c04a844a813f0304057920306a6015c05080bb0026050c18a8c33056e0b440ef852f14a2091c225809f219e0374101874a818302ec05080af24060d4c0a480c1099a128c297844b03960b1427440c182920e14050857d0176015c05780c124060d4c009814303be14bc22581cb058a0acc16881888397096401a80f1013d05261c280a10afa02ec02b80af018202e40148013028601ac00581dd06d60c5461982b704f20d6c0ef853907e611c431a8a950676052422941898cf6299a060c0130286258c90185cb0462275c0bb8315056e47b42df81df0a720fcc54a896a817302bc02b8385014215f405d80130286002c05c80c11f5a3ebc4b48de4818307740608def1b4e13841f840b9a4060e14050857d017607744eb8177048e11f418a8241204a0ada057c013028602ec1318057814202ec16e8a17015e0b74009800b240616045bf84b5006a05dc0e580f100ae2a5402c40af85ee02ec009814307fa02bc1c280a10afa02e20a4c3dd0679015e12c801316fe12d401a81cb01e2015c003809881730a0c266884514aa34b43e387611fe902be16e8a17070a02842be80bb0026002c05780b9240616045bf80f7896a00d40e580f100b22a5420240b99be23eec69682f6815f02ec16e8a17070a02842be80130286002c11889d7048e09642c082e105061d4c26682430f2241248688df123ca09ac1dc83d700b2037469680af031238e2050c0f71706028407b9203017205dc0058013028608e40a482d305fa39cc4948d9285fb002c17e914101fa451217ecdf718a237e42198dfa829308e407b9203017205dc009814301420b4c17e814914aa34b42498e8082931f546cc8d9d1892052457042fd85fa34b42ce42fd8faa2b8407e914885a708e407b92030172004c0ee808505fa0b1440882b303a60c1c16882472076090a11cc0a101ee480c05c8177001608e41398f31191a2bbc3e742738016278a11cc0f7240602e40bb82dd010a02ec050823905a20f6426684a30a4209cc07d8101083d09ce1398a5b14aa436c2498eec84e7312c1398dae847309b411c40c19a5a24248a040a18176002c23380bb0026050c07b9203017205dc1a981dd05a620440ef80c1060e14bc22583c300ba021405082c5048e0acc12182d120750f0e0ee847d208a03f479442d3817603dc90180b902ee077416e808508fa08e416883d9099a128c0cb8521083508e600582b700920c1c266824512ca0b4a0bbc0130b962d341628460817303dc00981430176160418a82b703be14e429783f320b22a54290835b05a20ad41b58369070a002c03581dd18662ca42df85f90472075c1238a5102ee47941e180fd1cf239ec73b80b918d10f0e86183f71e6105de18a82b7056a0d6c594858103be14e41f98a95186616fc29790590bf214840bb90f90786107c0808e291c5a052462f441f98c238f41fbc41f1c710f0e07d80fd214238e420f8ea882ef0c5415b858103be14e41f98a9518660ad41ad8b290b7e14bc82c85f905a2030407e8c8b1e520c0c79340c19cd6319c71080c11cdd03de00980f70b962d3416482c508c203dc1c281770c0e2e1a1dbc0fb01fa3aba1a9c64d146505de00980bb028607740bb84f504c505de00980bb028605dc131c1df00162e54141417780ba0d4c4c78313099e0adc168835702ed077e25087fb03ed05de009814301ee134c0bb41d18c723f320bbc5cb0026002c40e820303ae022c23680d681ef0e1405d801301ee2c540ef85b903a20edc131853107860b7412c910301db2afc89c817701da00d21e1c0bb01ee077c2dc81d1076e098c2988013070a2c540a181dd10220c1c0ab83c287e7002c50443c3a2062afc12384d322ed0ede05d80f703be16e40e8801302860c4c15b82d105c20aae269828483a30174009814300160a0c0e88263172a162c16e854f04b20254447426380260e1458a8143094221543fd80950ae207dc2788abe83a30a0c005836904c62e5417084e703a1098e1b484a10ff6142c13181f683bf03dc05d8013169a0b2416281df0556096401a80ed0da205e402e844b01390aae0ef8013169a0b1407b805d001602ec0a181dd06d60d4c4c7831304720adc0b381d705a20b841ab85210116035c22a82ab09a616dc85284191fa20c0c65c42ab870a134c2db84250f8a42941db841908ba0fda0d6c6070359077e0098b4d058a0b2407b800b0176050c0ee8283099a02141b5823903ae091c0ef84a1172a0b8415b830704861e44824902105560ee41dd84590785077e14184cd00161fec38981f705c20adc183811704861e4482481df07710e667368eda83bf0e6412d8b5f196d021602e801304b2021401a40f78176004c0ee81df07e613d4009814305060da42dc800b01ee12842c5854f172a16b4131c2e103a31b341d840f786d60d9c00981430ff6) (q (ReplayFast.packedGroup 6 0x38a20a4c1051c6d03a601d8716819715f46d640c1807636e401d8bb280ab174402a801b042902e600b85d104d20cd4024409f93ce152203fc2b702ca058c1708063034501c6264816f075901261b68373075900ee01d807f01ba012418c91970a8a489460a836d0195012624a807f0172174400b807b097601242a180670886128c1d48071085101260ee83850016012405c85d1035a174400b807b00fe12ec82d85d1002e2d34162807f01ba00ec03d836d096e002c26680e909f20c1c189816f006a0ea411583d7127a298c1dc404980fe02e42e8801700f62c4404f86070ac2012204fc0dd0ba2005c5a682c5013e00d403d84bb13760d34200404980760124168826d203a1e048218701018103a64bd8c150197018c41b40c19a4e03ec6884049856e012418384cd0182168445a879120922d7c69540c1988e360c69387ed1a2102e603f803b0016052405c840d00fe03744fa8543094603045e282cd0d2a4652060c07f0a86019c06e803b09420db40a88161182a0c4c25284a30a1613344bf800b10aa0254214845501960eec4e387c3001e247c203839904b6104c03f82dd0182052c15e40b9817203a401d81491f96053c11e865e829f246c6c240e980fe03740748bc5059a05da074c14f02920ff4074414f8292053a0bbc5cf070a27d430391950d261712074c03b00fe05dc007837b03123fc46ba80e91c050626696883082ef05dc74180fb1ddd05de0bb83dd04b614848568c3482ef2c0466b414f81720e620a4c07f0076002c31f8149029e150c5d580670946215460a89bf099a02542d2842908aa0eec3e3840d21ae0b740958290829f18fc0a4807f027200ec0a784d102ee003c1bd84d50b6e45043dd90a5031105de31f84d302ed062610984830da638020bbc5b70f7608cc57083dd08ba1e6c636414f89a201fc16e8a17029200ec0a7800f06f605dc0c48ff501d238120c4cd2d10b505de6bc8d2d19f1053e227800b0812053c220817708ba33347438ef3024a22620bbcb010b41055e07d8c86829f311c5808d78829318fc03f80dd0076002c1c285cb0292150c5d580670946128442a8c15137e1334285836d012a0c4c0b0842908aa11d406583bb228e0bfc3e1840d080e247c16e80c10bfa052e314826d0c4905260a483fd029e003c0a5865e829f0ff40a485cb0c7e01fc0a7837b13ae1354547414f81e6052e31c8fcd0156337a0a4c03b070a181c5c380f70cbd04ae168901c81ef18e46c340f184420b94054837504c10376164864081830724115848880ff01fc0058b3f00fe09ca050cd6b0e3635ba03fc07f002e1744060847701420cec71c40c18142431a05dc7470e5602c603c81411169028603f80a101fa005c23b84791031028601d80fd1a22094403f80170ba22d34164803b122e304410182d1127a1acc15b407f8142282c007800b016202ec0608e390692037403f40c180163c8c5058f331c6e12c401d8d2f086e28641c885210f72128c42a9043087e3cdc60d8307203d02ee05880a11416002c5a780bb018238e45ab80dd8a82029c42a87fb012a11aa060c00f0076037467e83a3018238f206ecd2d0076003c06e80f10746248a078d12d090502ee86380b184e6028446e897901fa02ec07885a30f8a1eec4a48e8116ae071c0588d9881e3282c40c83850a8218140e38855170e10fc37340bb923602ea06ec00f0183172c19d40bb807602ec07e8d070b462d5c0e387c50162338205dc84d0b4502c62668a3a8143030405d80c101422d3c06e80f107be03dc0588143027a0d3c71c40b187be09b41a780b11c722d5c6e140f7807602e469b40f18172324a06ec0a101822d3c01d858707be03742668ab10f7e422c440838f071a33f42528437014e38e206ec1c715ca38e2060c273014200ec4bc8849020203f458080c10cae341a060c3df0cae04ec29090ad1c4902ee0058b3e817309b45e282cd09f9028646e90c6811f040459e40858156388202bc261179e075a01dc0130286015c5fd8061015e00ec2a1897f10aa2d342238179058a2afc4c782588077015c0098b1902860e14042857d011e00ec15b82d1017202848a0403b8026050c02b8b19015e021401d808f17f6077c0ab8307070a15f400580bb048e2afc21880c10142450405c82c3042237f2060c1dd08fa0914822879113a605fc5238fcc811f018400982dd011e0adc15a82e10592096414d8034811f0b7401d80af00c22c6400981430182023c12c826f0635023e030808f0e19030616e803b015e01840098bfb1632050c01c870d011e096418d82c903a5023e170835500920a4424d814e80770e142be80af00c2004c0a1800b0b96253411889d7058a095c50b803b03be14dc1f98a9500b2023c430809b8b7e030201dc94d059205dc1a989d704ae08c42e583850afa02bc030801317f6050c2ea8b8705c2447c35f87e909da1c8404d803b018318dc2fe40af80261744057408583ba015c042801302862c6406082b705a20aaa060cb19060e028481840bb814245da057c14b00f502861db8224810b004c5fd8b190286002c16e80a1015e02ec15a82c9010a009a05dc31b05921042057c06106ce0b8426f835305660adc02484e713ba1c8414f87dd085502860098bfb1632172c2ea8b4d05920d4c0bb82e1056e0ec451486bf173613b439087dd0d46) (ReplayFast.packedGroup 6 0x29d40034029a2b20c64913818e800f001c2e885bd00760114014804300ae03fc741863b054e4504683857d1b29015e2de83ed00ae09b4816857d1ab9015e1f6832f0849010e0148045000e309400785bb01d245640c7862d05a21bfc07f826d03ce1e04810891f0846189c31d845f1b3500a601d8a4d008a00a400385d10b7a00ec0db8057010a03f474480d91cd215f421a80431b2d02162de8aeb1e76054421a804311e9015e2e885bb01d200ec0db9159031e0b4437f826d03ce1e0448f80570c463a2202bc1e70f061eec07d88b10f363b5a022c03b01d2001c2e88045029a174407f81031c421ca47154045808a3fa466284691f6501160228053976636e2022d15905a2339c02280fb1d1211a473440459dae08c477a4007800e13a201cc31505c20aba013cb4d003f00ec00b80130566022c1688056800b00145a6400781d20ae416482c5004e00e400384b5023e021400f80b71c722f34029804512223892029c9111ddd011605b84ab0cb2040c82e401f81d20b241628027000e12d4042811f007203a4007803b008a03fc9178053003e093c4ac8d9c80a704cc055404580d600a431e863b1e924024022826d017a014c00d805d01d611546749068810b03a416280270592001c25a811f007245641ad818f0b8609fc07f81ca800f00e40038199010a02dc212872b0b3a236c68340858332001c01c802701d202140a4801f11ad052607f8133a1660522042c0ff010a04ca0ccc0070072009c00782c5059203a408f803504521464123828b0342066418b41a1803e21fa0ccc0ff151a38fc73c85290609001e01c8027058a0b24074800701fe07fc32f41339d2615d468740078632456400782e1006a08a428c828b154221fc0038293034e0684565818f0b5216fc34e40ab820a3902042c63d0bad00e616280e9004e0b2405584b5023e00e401d804901d200ec0428e8d0d360ef4127801f1ce9021601d80e9010a108c2db87ff20421eec403813304da43e412389b1049d04ce01d80e920063ffc3cd826d21f23f0422687a0823f0c541708709052216fc59440ab807200ec055825681b33a2417c8d08810b021431c853c810b03f479f4039807600e4526404982fa03647f6403981d245641688027058a0b240428049096a017c1b5835906b600e4036404981d245641688049103a40e42b3408581d245641688319004e0b141648085096a017c1ac835b02ce00e60c785210b861d34007826d1822079c1238783219e429401c83e9082d0216042802681e73b8c1988dac810b03a48ac82d1058a0b2401d8049207200d486782e10406404408f404987aa1462013c08502660124009802701e618ec5b6413383320124009802701d245641688085035a18ec0998e82835b207421282030e5606b40eb413380be3a443ec8beb1cf21e044ac81331b3506b612390c08333009c0cc8085020a31820ccc02701d245641688085173e31ba042c0ff004d01260138049062e009c02480ff020a38f471f8cfd0c7615d2024c0e9004e0124672915905a203fc74182091d0101260748027007607740d680490332040c07f808483ff18f46bb4085810a33ea0d6c02703fe06b2104c63b060507fe07f81031c461f6471441ad804e066607f8c6d05f230da013c027018102ae11180ab02a30be479d40ab80762d0a03fc0fd1d1a1a6c1274027804e00ec03f801312b2293400980e922b20b4405581ff01db0f540eb40ab80be004c074915905a20c6416282c904b200d40eb8203054a079404e8783086220cc85284170a42403c0b3407f81d24564168803b03ba022c02480571fd63fa473f80ed1f65015e03f80ab047101268ac82c50592005c024805680ff3ef417c8d5e80930e042ed85c506320b2400b8071035a012403f853506fa1b62045ccc5199e0be462040278076096c013808b02a206647f48fcf04120d1a0ccc4ef0fb246fa0a8c03b02a23fa414a8fce82a300ec67a803b09de004c180408b80763762013c25b007603a48ac82d1004e339c0458feb1fd239fc076c4b112a9022e1c380e922b20b4401d808b04620542045c0e922b20b4400982c5059200ec1708259006a075c10182a503ca44e43c1843104dd009e12d8013007609a40138fbd1f521f647d9402781d2096c16281dd148203b4013805f06324564172898f033207fc1ab8167127a14fc045846d042903b652080e922b20b44009803b03ba0b840138259127a03b4101843103ca1e0c39e826f1fd239fc7e788c71dd509be852923d09d509a601d8caf19760c04662425b807603a412d82691bb2095c111837709dd05467fe8fff1d1218e40a84269a2b20b445268239086e0ebc0558cba84b700ec12d8cf50076095c01d847909dd096e01d82c904b609a47df8fbd1f5232bc2328fc084d30b2412d80e922b20b140ee801700af015c1b582e484b700ec526825b1f7a3ea43ec8cae84b700ec0748a4d0632005c038804900fe148400b83cd214a406c275422f859a0ad45e285cf045d095e07a8e38847331046bd8231886a0d8a117c515074e1bec2d6891884431cdc21e88d0842b263406b41cb8afa072a109c63b1d31084600783488397040c0e4d1411b1106b61c48862831303ec0944177858a0d920b2c5cb058a08bc0ec41519fb21ed47de414f9d0203ec77640e9898203a20a5c0ff0206)))) (q (q (ReplayFast.packedGroup 6 0x44a02cc3b718e100ee01c8085001a00ec8a68059000a00fc05e4059a29a001401f80590c8633e202cc04d000a00fc64f404d8f761f1403385430946128426684a5089100ee2d1803b0f7602fc02c914d0116013467e408b81fa022a05fc005007e453405ecd1101f603fc68f409581b203fc673405980ca0e1c574840d0a86128424e84a517e624341c8403b800a00fc1c3803b00b202f43e28095229a327a04ac067018101663bc87950c862a1467c403b800a00fc05e803b00ca001401f8387019e03a43c188b304060164095832a80b301941c38543084e128442a83d7162202542b88059085202fc0b040e98f8a03041db40cfa29a3442060c543094621542668095083900ee002803f0b42081445987c50f762ac43cb848b040a22cc3e28ab1099a1eec3cb84a5093e01241028005007e22cc3e28ab1099a16c438b400d8076021400689a8807702148808039010a033c01d8497018100ee01c808501fe00ea06cc20507be2ddc1c78109021a1e2201dc03b019f20bc61d8d2d070a00340678d111b3e15f463840cf9a5a003406780fb1b69033e06c8385001a033c2be815681b308141ef84fb16ee1efc1c792291561033e61d800d01f6349a060c00d1d1d02f604880ab84263a3a048c0ff0cb50216002816a807300e403f80050dae0fe203fc00507f2003442d406d800a0fe4006811680a7040c642403b801a196a01cc0390075012661280528077021400684c1001a1c5a01cc03b00720124036800d09a101260d78085001a01240aa85bf01220d843514049801a450c0d78b37172a2ba40708754807700e401d8049000a00fc04e865e809300ec01c8085000a00fc535816906560b440d882850086012410287ae807700e41c2803b00da02ac2be800d00fd02ae036800d013a09b45d28cb6813b07447e5403b8072001401d881b026a001440d832b05a20a1407e822480e312bc7f2404981ee3612021c4d919b900ee0428ced1706168401d89d3210900ee04b90848073010c01c804900ca0e14042803b0afa26fc09f8ae90a861274034403b807643c2021c0390092010c036800500ca0e142be803f00e20cac16888bd1ac901c62a184a110aa30542b685710ade0c1c2148161019e001412f826d1a0640c41258aa3073219244be4043807201240428005007e010a036c00500e1012603684bf066e1734002803f228606bc535804880db29ac002803f02d206c4002832b05a2048445e8005024201b4460408b81f6344a01cc039001a0216002812080ff45346b2403980721342038c16b1eb900e601c8a3d00e200540d79143097e173402440718b9a261425f918b2256421c6ef840b126e450a01cc039002a00441368005024201c41258aa321820ae43c89083056501c6002812104da344407d8c391a460aec4d0406da1f6015e0808c86809b040467d40398c0e158401c837b070a15f4002881b0242093402685271fe9013685182d1009a1eb41038456809b09344a783b71a1500e6002812100724232024c52107f613340248307072a19bc15c8723000a07740ae804d0bea30f2026c5f5000a33fc6a08d150fda351a024c2b7056a1a5416589f50ccd00ee00281dd0075010e87d8cb68073010c002824d214600e4168894f1dfd010e12690a305a2253c5a0820519ad00ee1018b6909fe2a545ea403981f63a546388e7d1ca615441f285f280530184222896f009a0272013c45b0f8e1f5c85887d2803f23c442a4005800a03a41e48c25000a03a41e480c0800f004c18f4005800e03a401d8027003e1ce4513800501fe041471c88d71c81007e013801f0052000c00980e903ba309490180488053009c0a6801f004e00e461280e901ba00a42e180430686040c07f81530391010e08180ff02a638b47158e230502388201cc007003e03a4013803b03ba30940b285cb01ba456418c802905ca0d642df8043017201c401c816280870dac8ac835902ca017c4c7806d02f214fc02b401f803e3094013401f800e009c0a6801f002e03a48ac82d1007609b40f3810301fe1e0c71081290e6900e629a8056804f00ec0748007004e001416681dd02862f1415a920300260c540784005859a172c28e871d1636175400280390de6137436a86cf0aae21bc01a822b0781009e07480270076010c0008085169201fc07a408581d2010c90180130006009c0ee8049a2b227f418c8293058a2712021c0c1004e00ec024803b01d2001c0b29203004e00a42df8045006a45641ac85cb0086017c0368521079a42940dd841908b213ac0798b1f0221015e2e5806907120ffa022c5cb0456075c15184bc808700ec074915905a2001c01385cb03ba360488981d7040609b460881e115fa1e0407d90430e023422013c0c10076009c00980e922b20b44136876f15fa03ec1288d08804f001c060801f82ca172c07480dd22b20b441708035045603b2003c0e9000e289c0218027003e0c5c16685cf178a145437582b5060e01141238997040641ba022c2430f1e203c283401f800e282c01d80e9000e289c12b8007059a007c0a14027808603a40038a27184a03a400385cf059a00ec1c38045004e3fa42348cc4808703a40038a2700ae010c6824057807603a40038a27008633d2022c2cd0072173c007822d02ee152c0ed8957031a16cc8ca81230d7a1a4424784c68087) (q (ReplayFast.packedGroup 6 0x1c1209bc36706b20d7209acb83170104ce17385fa825f29bc3e2868c805716fc4d580210ba2005c8888b5d24062be4129802a81c312fc005812f026604d40d7849f166e10bc2c58137172a13e457480e0826f0aa40204135825e055483585cd097e06bc24f84210a6e2f241d2413380762d94097c03b097e465c097813307ae0eac0208b80826704bc16a8137025e04d4097804d026610c425f9197001604fc0474133825e013416a84bf232e002c8c59143035e283c00a84cd0a4205640208b270266116c46583b4827f469422d87d1209238c41da4137964e04d62178040825f2cdc25f81af093e19d429c8bc9025d04ce6a68e57117e3d42097c5cd16d62d5c25f83a50cea2f444c281af155a465c29c88748257129c31d88d0824b3014020411f87ba2a7208dce5f01f63b3208cc25106f103a6074857c81eb05ac7a840e9870a03a401d80f516fa0e140748e1a81eb0e14074810316f903a62de85c102b601da046c04102321dc43b480e901ea1ecc095808d0b9e172c08d8830811b03d4020808d000207640f782b2811b010407a87b3144602342ec821d023e02a425e83cb1eae15a415a408d81d2010407a87b3025631543b48d97024a288c09781190ee2382c270847b0236381c41883e5011a102444d412b82061da2046c739023e173c5118a1f011a19a415881cc81eb03a43b481190ee2010451182cd059220c407a82df05c6094c01a812b008b17642e58045097a0a741c940f580820b3441880e90ed22a2c08c877100fe11ec0818c551b2e382c08d812514de13840ca821d10b2221c3e2802f077101fe16482cd00fe277c07a82b68257040c08dcc551c0e046c70540e9808202f6511800f003a086c07482c910fe02f4091ca2305be20f41c5803481d3288c07482b3057e2b3c16f825881db00942ef821d0ad603b47ab4115822a27e412441198232069208fc2cd043a3d5c0548aaf1a61046601285df0082047c41881190246382c31c824f1bfe23dc2e89017044237a2091c041023e046441880250c7603fc0958bf7205e048a095c6051b2a093c6ce412380820b7c08f8119240627041ce8b71060e099c122411f804a177c1c08041059a43b4158811f02460b8c4104123859a173c15a872f1789047e2e782cd056224ec10e8f570152480c89a411980fe0a1a08bc803004a177c1f584730b522a1c1cd40f182860102076c9830979016e14686ac80570bcc24c8034801b00ac02d800d008201fe10e80ec80b701fc01580f10226363c026817f0016108c82490211bfa386416b8db503ce138402d861f0d1d044e1e3804081e3044c0788d8e822700ac0058041144601fc2ec821d0b96044625e80f702ea2a5420391ef127903de814874f0d9103c6026807f02fe00141fc9085009a3172015c00d009a0104147802b0bba0b8c1d8402b808200ac00b85d1169a01ec25282b900fe20c40268298805701340888d8f0082288c03f88310226045c15982b7098a00ac07887d501ee05fc1198a0d0962312208bc1130222363c03f883105a20b8c08b8deb1b4e31cc6f74117809a384c0888d8f00fe0134171817f0846412408987f9211620c41ee81851b121a346ce41138016217a088c04d1be200141fc804d001637f46048e1280ff0134086807f1b1d0436020907b0b9e0b3414782b5232a0e9c33641098c8241ec171822e81ef277c07ac1ed06aa270442740f3862a0c3c4e040f1809a37c2006cd8f00160032026cb83009903b65118b9d05c61ecc4278739056e07b483b89de81d718ac12884410b3d03a610d894a81b3019406983ef140d033e09e8476818b06dc0628030815702ac7ce40bf837e003c10d801d017e24c2065c077001e2512060c017128902fe240887e817b00ac15b40ab82063b42046c5d10119029e0818c76814b18f431d8fa0812b040c5bd409194b2477c4b9408f9cae03f478b408d8d6a25ca045c0ff1cc1021672d806f81f63b22036c1051e3d01ae2a0800b0946029c28584f90b4e161202cc25500dd00ee872803a80af150c0ef400d801a01b201fc08f1c4603f4751403b800a0fe201bc76b09650036042800d2201007e451920e801b00e4042800d0076007c02b8037000a00fc02c87830c8601ac10f8d9f1b6a001401f887310e2384c1eb853309fd01ae002803f1c19016687d8005007e13043e28005007e0164035892101f6365c5fc8e8c80d700dc002803f070609b424881b90d7617541d882d103e6118c6cb80fb01950166002803f19a9015e01c800d010a00ec00f83830afa001401f809521f631c201bc005007e02ac002803f0121007e00f80370dae013633d835e806f01343c1879504da407412682d10fdd007e00f806b070615f401b882f000a00fc052838300ae13ca01bc3830afa20bc6048061000a077409b897f0a862eac02684a3094204ec0fb81f50f2a129425c83d70b22133c21483f502ce10c404683070722035c5bb826704f60a74101823f0bfa24e200fc0370f060e1c02c808b0a86007a02cc005007e0e0c2be80bd06560b440f2820500b102f6002803f0a8604ec1ef85a0806f001401f8383009a00dc045c19d000a00fc19582d103ba09f442d826b0f3a292417a82cf066a431c0a08147116d00de002832b05a21eec39e87c5090e15f402c820507be2ac43cb803717ae0e342ac864b0232) (ReplayFast.packedGroup 6 0x40450084cd09c203ec2d88e40804708f481e8d7920861c02000c08700460384015807f00b205ac0008a6b0102021c011802b00fe030c0438023005601640008ced14d60564070816b02c201fc12689d322ee078c0498a448003021c01180e1005601640b5807f000205a404080c313a644ba061c0e1012e44ba040c23d2119000604380230056030c0708059026205ac03f8af9004207241958a0505be0634000806520d60364062845517e607d455684b70a3e0e9426685b9049a07f4133896d04810006043802301c200ac02c832b05be0634061816b00fe0204064818f0001020603f826701020c1c06682b481930b7c0c6807f15f2008406484a303ee07d4072816f13b205cc1d440c995f200840058b95151221b41d480d70b7227640fe408189a6411202ccaf90042005c02889450ba2005c03d84bb0186114435c402b810e008c010807f02c244444f2802b02d601642dc85bb17fa198427b82db060e06845b94059810e008c0678b83005605ac888807f0042002c85182db031a02040018011018a016413a80db03ea14e42364059957215fc15c8058818b1b1411d4081810e008c888802b02d6428c03f89e502c20e1403d8081193607c42e280c5055a1b9429c8b50818b2e0c888818d00fe0ad455c86df054a07d406b40818046021c888802b02d6428c03d82db096e008403f89e502c2031454981a103fa16fc04086e0818b05ac15c8b0300b316fc0fe8267184d00ae888816100fe288c00b85d1240600ac5a6803513822c0c5894023810e01fc02b800b019205ac01180e9018a2e0c2068fc91aca01647dd40c58336008c07480c502b2040468c8ed500b23b62011c0f11706008a078cfc9191232da011c02319122d62064c0870042015c1c2819500a20324077c057010e03c42a980ef1a0503c603f858e81df0944077830704861e443958cf12092200431583e5084a2d7c33b85ec81df0ad41668398819318fc064807f0c72163a064c07f225e077c0cb8b570a86066a028ca23001e086c5678a1700a1024e18382b50b560b3c1b88335066618d40a2818a810f00ec030c13516c9015e01d8093163a0324049805702d6018458c8d2a80c306ac0a74057870e0324073807f070a06540068aaf0126018402b89711fe901860648aaf070e01fc0ef80e7070a0654009826300c20d442968087086203bc266849f094a134c46840ef801a024c68e83d301dd039e5118aaf00fe004c5c191111632258c90182591382001c0e9835303be16ec2978b0322062afc5fe40c9812600dc6064093806e024c0648ad91af22e0c65840c9806e024c1ee80fd16ae04ec2a18c9e80d701fc035409381922abc0b58c0901ce2c645b280c9155e05ac12680e716320f740a3807f01260724502813b155e05ac078849f09721a8a078c97b09261dec0e182b9184219b2049cbfb00fe018400585430942128c0fa850b0125039e06483dd155e00ec0b5824d03560544593804101d231f4080813b02b2151466640c98192039c002811b070a0654418846301e1039e0b580e7008203a40c880e700fe04e4062824d035605446644139827a010a073cc0902350326064816b15b204e460480e7164d04e6020807f01d2064431c8139027b09340a841398086031466540c9819203f61ee871f001903c6138880c81cf2c645b240c9870a06540028ad9033102ee1ee8d42806f094401b8441016203c405d83910b3e1ee43a19043100a1e1403c8701116a2c34144848506520cfc18587a301921d8c073861d111102ee12884410c8e12b4258817b161a204c40a87450e5601e445a8321017503c61288441006e02c4212917715da14243a3872b095a12c437680790e0202ee0b8833f224d00de22080b104a202ec01b80790e8a204c586855b0f2a1c0445a833f0646270a01bc0bb088202c424380f1161a204c40a87bb0e560e3445a83db064200da078c10b0ed900de085855d006d02ee128844101620e443dc87432086201403c8701116a2c3419f83290f3e1402058c251088202ec1c887b90e86410c05840bb8272110424384a5093e13343cc80f1088209441ed80bb102a2c3409e87450f2a22d418480fd108504f682f816d00f102ee12880ba81e31104128863914de0f448bb406b96ae04f4078806a827304e403f8838827300ec09c8b8082eb05d4654418f831e21b20e4c36906de0c6c2d541bf84060e7a0ddcaf9008102860508d6c824f164409381f680ff2e7417187b300fe051a0a8caa50ef6124a01cc3870016121c01c81508187002c06140018006000406d41af9382001a0d6c8311966118c1f282711281069e0fd82e904ce091c120418183020ce416041a581d63f420d0c27504ee00d20cfc0ed124d06665938b5716c906560108b14831f002c5ca81f4831b16440cf4185801600fa0bfcbcb195d05f6082857a82f320ac58b40ed81da172c10e85d923de12f2076c5cb23de03b2095c437025505d60748d56826712e4336850f093d03b610c85d90265011610e80448053172c0764015802a00a204dc5bb013502de05b817c82cb07fc34d413786d204da0b0c0e10d490236006808c822703a40894031806223620adc63b0501055e2058a2482ab166c2cb82d882a306d40058f508293400c7e08cd30f6a3a32018c0210061051e0108040828310dc61f413f800a))) (q (q (ReplayFast.packedGroup 6 0xec0158f80805b00ec7c3402b80761f82013c211000204fa011c00100ca0e0c03b8021128a06a40ca800f004631ac6698cbb188232bc1ee80bb19a2001c1a28c8e8047000403b800f036e0bec029863d0b6e1f143858bca803b00ec00e89d1000201dc4a2800f01f631b200ec0011d96032c6404019800201dc10e8b710d561532006c7950ef218c453f80c71f2e0bac18e833f0f0d002e3dd90a5072212344bb4007800201dc5e282cd144e0422000c001000e0adc15980870bb20032003c03b00c20004005807f05be0b6c0138041028e130c01a802b056a2ae4093800701c2171c08e8031032604cc3038bf3140e07a4203809a800f000403f802b056a049c18382df05b6009c02084c3006a190455c8147003205ac07b8037003a001c1018227046a00bc22a89350086027443b8022800f000402084c3000e00042ec814703fa099c02084c3003201fc016803902b202c404e9044807316ec0008065158a00fc351402b85be0b6c000807f004e01042618035059600ac01bc07f05b6000401380410986051c16f85d90016172403e8038805701fc16d82df0002009c02084c3006a0b2c07b82ad057200640b589e5003a1984015809d0ff2427453f802d037e001a016c113016900ae000807f003200ac0038113006e02d2015c203044e07043ba909d0e761fe4011c22513a607ac021401d80fe0b6c00080270082130c2ec802b044e00b200cc019000200740114019804601fc00080230bb2002c16d80270082130c00c8113038a089c5548267006200ac2dd857f048201c4817403f8c6e2a5430040318002089c0e2807d02260b7c16d84c3006a171c08e82c70326307450b81330c0e2ad44df80688033008c16f82db0002009c02084c3006a051c01880e10b8e047423782c7032630740c681330c0e25140328bf30032034c04486a3085100c6000802305b6009c02084c3028e0b7c2ec800b0062172401cca3513f600ac11a80f900720634457802f00ca2ef40fa403982d22e0c303403180460b6c07b8001004e01042618031000f00040058637000e1802018c00b0002008c16d80270082130c2ec82df005a16ec2bf8071006a080c0c2864105720e7c090402f81ae036c02e89d8805b03dc00085f90016001a015c6370979009e00085d90016172c1e3821d20f6044200ec5d9056e0acc006c125058a41da003ca95080d0006005800100763b1400380e10002002c03f800d005a01c2006c001004e003403f8007003a005c2e8807b094a2d3415c80e1001600ac05080af006200bc1778fd28063001c00e800b0002005c2e88b4d0572038403f807b094a00ac05080af004e00341778fd0805f001c00e800b0002005c2e88b4d0572038403f807b094a00ac05080af004e003438d82ef1fa900ae013800d04a2272a013c01d00b2001a00ec03b0016000400380e1003a3e347ee8f6b00fe16d47ef401d804e0074101800701c20004005807f028e06ec554802b00e2444406789e5005e00c43c7880f06f210ec7e986391fa900c61218241060e099c3fe85bf03f900be6b686391add00ae005908d0241007601d800b0002001c00e802b16ca2e0c047402b81c2002c03f81bb00e2033c01586391eda35b44238fd280573dbc6b788471fa9007600080070076038400587f9084a4274395801d02363db40dd8a851ad9007631587f90fe217bc407909d0016016c00e803900fe3dba00ec24d037a193c30940078016009c03f801d000200ac0068041155e039c511807115aa0bbc18382b5056e443c1648253000e16ec01f8c451fad00ae015800b004e0074000838501d2065409081ab005e2d5c661860f1fc100be7e8860f197100ae005800108cd00760138001001600ac006801d1f56356c1288be51f6201ac7d3401d8016009c000802b001a00bc81a82711ae201ac00e8d66805f009c0158001001a09c4005808306823f440358fe080570004005802b1f563ec46ad825116ae2e0c7d38f2308760de4409874511523992015c02700fe0004005802f009a013c5ab8065081a3f844df81c901d60944220802b140a12942bb83790a5a01c440a907f110a1dec39580311ee1013e013807f0002002c7e88fd5034a094422084a50aee0de42508639102a3f4c3bd872b20fe2a14090404d80160e5c21b8813009a04647f0404d801600b2017c00b1ae200b65c1803e805701fc0fb40278002008e005803b1d89007621a847e8003021c00080410016008c026827108c6007407080170ba2033c03d84710976024403f8b832222288c1479203162206740c089e5138200d4003893d05420a5c05f8247054621ac47f89ef13da27c449688cd13d6224c02787150bca1624178802f0ac62a6c016401d810e01fc00e863f0002021c0208aaf141603ba00ec0010046013402b8027003a18e40968a01099a13840e38ed4803b0004043804100ae3f1407381ad003a0142013c001009a118c043804100ae3f1c0738bc10695008e043807f010e000408680870002010402b838500561744011840f0c0e171400680270e561cc43b18307048e0adc0f8893c80570274006827108c61552011c087000201042e883850046003451181b104e2181c11e90930b8a0b7c0f880068047021c0008041001a005c2e88b4d059209c4011802b13a6424c4e582df048e094c49e402b812e) (ReplayFast.packedGroup 6 0x234003800d006e0f7c2db8a0d0f8a04a4081868d0291003600080bd004e001c03f8165001a02dc22d80370002062443e400d8002001c03f8011039d001e0038022800700241fc8039017a000c00685cf00322bcc83d81168033173c511807f20f60b341328997022a1ad2006c001001a01fc0e7400d817a0034008c3c900450036511807f240600a408b400387f200e401e80090002000c05e801107ae006400682510882007c2bb8cce803f0f9c026400d804a0e0405e800300220f5c00c800d000231041f38d7a8023000c0088001004a0e040118825185100462209160800702340128381000600364128022800702f4008800301fe040c62f8001001a013c02640118022000e00080251eae0f14001821d0b96177c511807f20f612f4017803f053a27a4378815f0091004605e83eb08aa00dc07f8103029a2de467d400b84ce424a004c03d07f200e4511801100120004010807f178a131415b81cf034203cc0fc400980720fe401e8011144600242ef89ab0365002601c83f9007a0044004807f0002009c5e2800b07be1fe4506908b04ba007a008c041059a000402080091446008403f82df055a0b240d089c103fa2dc42df8011073a073a008c0010016009c1ef8a0d003e04a48b085b7020603ec21b80111cfd0106020821d015201fc83d80ec8083000402080091446008405e804306b201140ea81db0406085c0f48003009601fc2b28ab9039e00dc026800107ce014408180fb1d162c1c74640518002013e094885c809b00040a581b880972764457404580860d6451185b9135600d400080dd0091010e00080410012288c05e80430b7226ac15a84390091010e01081d503b607a400183a08083043c0008009144600840d08261051648645b889af1356009c2dc81d90006035422a8041000e27f400581cf079d010651181a100420024145921904c226ac2dc81d90006034406a859b133d00260048194807f01fc511821d0b960ba40ea82df0592011401a403d9d2e00045e3403987f200e41fc8005012900e600080051cb60004002806e806f000459c8ce68063240c10c8217004a177c00b880902f2080450a402f804a177c0aa8137034500b60008077043a172c00b82f3078224f4511807f14ea003c02282608057025400080848023009c032804b0021008e0008048801317042de8009003a0b7c5ae4013802602644c48183141d0076511893b059206ba00dca232222480c0d7400f802629d403f819e801b0b3415a814300062f145578a750b9e01fc132907b132e14541968395045e1814216400b800200ec0058077012a0042005c00b002200ec006800f014e282c052811b0b6e1eec00d801d19da01b200ec3bf0059006e505811b0be203fc0828e5519da28b2007c01d007600345938011194203a40118ced145500360db800b00220074006801b001e330431e802b002e254465584a911a2004c0a0402b9446330401085e3028632fc36386a90002330423d8c7b09b6041442991471919006e0078cb8801b002c008801d001a003c665863d062e00840318c7d03521cb4656400d8042002c008800f001a041464a800700c6321405681a90e5a32d2006d0b30021002e00d800f0036002c07480110076003467680551045003600e803b164e002c00d80e90022008c0158175001a3e1a015ca0b0236056c3f040239a9a3df4006ca0b0256046a005c01b003a00440058ced02f9002e000801d007601dc593801100463d645f78bed02ea3e1c21b800b0019008e000807700760074008810511f20004008863d00ee00ec00d80e9003a008c69e800100ee3d3c0718b268047004401d863d16ca0ecc4fe401b802200ec00d800100ee029a00dc0110076029c008801d004206dc00d8cbd05f60f1200dc05319ca18f4010801b0002093c643401b8c7a1f6a008c00100760074673800101d200440078f9b164e35447c08437003606d412584150e8a1eec03c83910216396a00dc0011f02282c08d863913262342007c00101d201dc567800f00550046000801b0022008c0178a750ba200ac7cd8b2711e6046a017c00119da01dc47c80010079008e00880230ba22d94015c1770036086c193887f0342048c0fc4023800201dc5b2401d803a008c01d8001005e3e6c0158cd2805f00bc1088052805f000403b808a8047008c00e803b005e00c407f863d0206000403b80f518ee40f482180e910163402018c031007203fc01b40398692029a01bc00f18c900c62e585d9078e03fc47b8c70805f000467380010bc603a41a4800f00ee06d45f18be11aa2396c006874501560f240518f1880570f1c03b402780021392011c03b0002008c0138a6b01d20d2400780771e9e3e046a5863d19d5009e000817f00021c1400080268047000401d8023196a32a4013c0c100ed008e0008a6b06923e1c0078076803b00740118027005600bc01d8ca8805f103c0ae803b19420004651863d0ffe1dfc2db87c5207a201426b8af515ee2a741dd83e107c6093449a8961041608342f485eb0c2a184c51b8689064a157c188402b80020074011840f004e057453580e9005600bc018803b1f3500c600e8023081e009c0ae8a6b01d200ac017803107ba00ec730817509520e3c3dd8414806300ec7c8402f807600040178f8b1aa210543dd88a0805f047c879402b8002)) (q (ReplayFast.packedGroup 4 0x1dc2e88009000e000403b807f0036073a003c00100ee005c00c8a2f004e00340048af90022001c2e885b7084a01cc395801d00360234007836706d6002c00f8021127a219400a8013013e0c4c0b38271030e118c0594021848e2efc3ef8240803f000400380770782011c4b940198002002402f8048801b000403b85d10bba002457c8007003602340e7820e8017000400b85d10b52055a004c00100ee02f4000800700ee1744004802700620ada004c001000e0024005804880130004004800700ee040c212872b034e01fc00640098002001c03b80170ba2002410e82e9216a07ea004c0010092001c004800b800201fc8ac81ce8013000403b801706fe45d4003800b046e009c2db8037009a1f145af807f011a0bb407f80088017002c003c00100ee0dfc003801722ea008a003c00100ee17440038903042e086416f801d006a00bc05c92030046000403b8017145e1744018806702c6027c2c5858d05b1001e0038011800202f403b40078002009c03b85d100fe0b7c0468a75003a00b40038009001b0134000803701f60f94745812f1d1900260008ef91dea31fc7138ef71a3e41cc1f28a6f01be09443a1873d0066041c03a40078002009c08181530b6e1f1401b804d01fe0bb45af400387f200e401e80090006000401380bd00fe) (ReplayFast.packedGroup 1 0xec0158003000201da001c1b700060fe40028007012a00040028085000f000403b8a750002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44451 : (runProg 6 (evenMask 217) (s44451,get4 s44451 0) p44451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h55 h61 h74 h75 h85 h89 h104 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s44451 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z7822 u61 61),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),Z5579,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1859,Z6543,Z1859,Z1859⟩,⟨Z2679,Z7146,Z2679,Z2679⟩⟩,⟨⟨Z282,Z4919,Z282,Z282⟩,⟨(R Z1199 u119 119),Z5787,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2047 48),(R Z6773 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3011,(R Z7266 u74 74),Z3011,Z3011⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5231,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1452 96),Z6004,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6904 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u55 Z3228 55),(R Z7395 u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z720 u74 74),Z5434,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6256 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7021 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3501,Z7590,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,Z5643,Z1022,Z1022⟩,⟨Z1905,(R Z6628 u61 61),Z1905,Z1905⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z7178 u74 74) u75 75),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z298,Z5027,Z298,Z298⟩,⟨(R u96 Z1241 96),Z5813,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6809,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3048 u121 121),(R Z7297 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u9 Z525 9),Z5313,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1522 32),Z6064,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6926 u75 75),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7422 u61 61),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z5480,Z774,Z774⟩,⟨Z1756,Z6312,Z1756,Z1756⟩,⟨(R u48 Z2458 48),(R Z7053 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3593,Z7630,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z180,Z3875,Z180,Z180⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5697,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1943 54),Z6724,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2947,(R Z7200 u74 74),Z2947,Z2947⟩⟩,⟨⟨Z336,Z5088,Z336,Z336⟩,⟨(R Z1330 u25 25),Z5848,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2176,Z6854,Z2176,Z2176⟩,⟨Z3092,(R (R Z7319 u61 61) u75 75),Z3092,Z3092⟩⟩,⟨⟨(R u9 Z624 9),Z5363,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1575 32),Z6130,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z6950,Z2338,Z2338⟩,⟨Z3372,(R Z7473 u61 61),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5506,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z6368,Z1798,Z1798⟩,⟨(R u113 Z2513 113),Z7076,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,Z7752,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4783,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5759,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u55 Z1994 55),(R Z6749 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2990,(R Z7225 u74 74),Z2990,Z2990⟩⟩,⟨⟨Z366,Z5161,Z366,Z366⟩,⟨(R u89 Z1399 89),Z5872,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2209,(R Z6884 u74 74),Z2209,Z2209⟩,⟨(R Z3152 u121 121),(R Z7362 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z5405,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1608 96),(R Z6182 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),Z6995,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,Z7525,Z3437,Z3437⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5555,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1824,Z6421,Z1824,Z1824⟩,⟨(R Z2626 u119 119),Z7105,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3713,(R Z7786 u61 61),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,Z7840,(R u65 Z27 65)⟩,⟨Z999,Z5583,Z999,Z999⟩,⟨(R Z1867 u104 104),Z6564,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u54 Z2748 54),Z7155,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z286,Z4957,Z286,Z286⟩,⟨(R u32 Z1209 32),Z5793,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z6780,Z2084,Z2084⟩,⟨(R Z3020 u51 51),(R Z7272 u74 74),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u9 Z463 9),Z5263,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u21 Z1474 21),(R Z6028 u61 61),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2261 48),(R Z6910 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,Z7401,Z3250,Z3250⟩⟩,⟨⟨Z735,Z5450,Z735,Z735⟩,⟨Z1723,(R Z6268 u75 75),Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R Z7037 u74 74) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3512,(R Z7596 u61 61),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1027,Z5652,Z1027,Z1027⟩,⟨Z1919,(R Z6652 u61 61),Z1919,Z1919⟩,⟨Z2840,(R (R Z7182 u74 74) u75 75),Z2840,Z2840⟩⟩,⟨⟨Z309,Z5050,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5819,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,Z6816,Z2145,Z2145⟩,⟨Z3054,(R Z7301 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z588,Z5325,Z588,Z588⟩,⟨(R u32 Z1535 32),Z6076,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z6932,Z2313,Z2313⟩,⟨Z3326,Z7450,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5486,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,Z6328,Z1761,Z1761⟩,⟨(R u112 Z2473 112),(R Z7059 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3615,Z7734,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5707,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1968,(R Z6731 u74 74),Z1968,Z1968⟩,⟨Z2953,(R Z7206 u74 74),Z2953,Z2953⟩⟩,⟨⟨Z343,Z5100,Z343,Z343⟩,⟨(R u89 Z1338 89),Z5858,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2185 u74 74),Z6860,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3101,(R Z7325 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R u9 Z631 9),Z5374,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1580 32),Z6144,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,(R Z6958 u61 61),Z2342,Z2342⟩,⟨Z3384,Z7486,Z3384,Z3384⟩⟩,⟨⟨Z923,Z5529,Z923,Z923⟩,⟨Z1808,Z6376,Z1808,Z1808⟩,⟨(R u113 Z2551 113),Z7082,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3656,(R Z7758 u61 61),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4812,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5766,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z2018,(R Z6755 u74 74),Z2018,Z2018⟩,⟨(R Z2994 u121 121),(R Z7250 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z379,Z5187,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5946,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,Z6888,Z2223,Z2223⟩,⟨(R Z3157 u121 121),(R (R Z7369 u61 61) u75 75),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z671,Z5412,Z671,Z671⟩,⟨(R u96 Z1644 96),(R Z6204 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z7002,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3456,Z7532,Z3456,Z3456⟩⟩,⟨⟨Z967,Z5561,Z967,Z967⟩,⟨Z1837,Z6437,Z1837,Z1837⟩,⟨Z2647,Z7130,Z2647,Z2647⟩,⟨Z3741,Z7797,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,Z5597,Z1009,Z1009⟩,⟨Z1873,Z6580,Z1873,Z1873⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7161,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z290,Z4965,Z290,Z290⟩,⟨(R u32 Z1218 32),Z5800,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2095,Z6787,Z2095,Z2095⟩,⟨Z3032,(R Z7280 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z472,Z5284,Z472,Z472⟩,⟨Z1502,(R Z6040 u75 75),Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R (R Z6916 u61 61) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,Z7409,Z3264,Z3264⟩⟩,⟨⟨Z743,Z5469,Z743,Z743⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6288 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7043 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3519,Z7603,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z1031,Z5676,Z1031,Z1031⟩,⟨Z1924,Z6704,Z1924,Z1924⟩,⟨(R u54 Z2853 54),(R Z7188 u74 74),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5054,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5827,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2156,Z6842,Z2156,Z2156⟩,⟨Z3068,(R Z7307 u75 75),Z3068,Z3068⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5336,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),(R Z6100 u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,Z6938,Z2328,Z2328⟩,⟨Z3335,Z7455,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5493,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z6344,Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R Z7065 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3619,(R Z7740 u61 61),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z188,Z4620,Z188,Z188⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5728,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6739,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2962,(R Z7213 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z347,Z5114,Z347,Z347⟩,⟨Z1360,Z5862,Z1360,Z1360⟩,⟨Z2193,Z6866,Z2193,Z2193⟩,⟨Z3135,(R (R Z7331 u61 61) u75 75),Z3135,Z3135⟩⟩,⟨⟨Z648,Z5381,Z648,Z648⟩,⟨(R u96 Z1600 96),(R Z6168 u61 61),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,Z6964,Z2346,Z2346⟩,⟨Z3393,Z7492,Z3393,Z3393⟩⟩,⟨⟨Z927,Z5541,Z927,Z927⟩,⟨Z1814,Z6391,Z1814,Z1814⟩,⟨(R u113 Z2558 113),Z7089,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3663,Z7770,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z263,Z4874,Z263,Z263⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5775,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z2026 u104 104) u119 119),(R (R Z6763 u61 61) u74 74),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z2998,(R (R Z7256 u61 61) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z391,Z5208,Z391,Z391⟩,⟨(R u32 Z1431 32),(R Z5964 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,⟨Z3190,(R Z7375 u75 75),Z3190,Z3190⟩⟩,⟨⟨Z694,Z5416,Z694,Z694⟩,⟨(R u96 Z1649 96),(R Z6224 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R Z7008 u61 61),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3467,(R Z7538 u61 61),Z3467,Z3467⟩⟩,⟨⟨Z971,Z5565,Z971,Z971⟩,⟨Z1843,Z6444,Z1843,Z1843⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7136 u61 61),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3761,Z7805,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3821,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1017,Z5623,Z1017,Z1017⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6604,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u55 Z2795 55),(R Z7172 u61 61),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z294,Z5012,Z294,Z294⟩,⟨(R u96 Z1232 96),Z5807,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2104 u33 33),Z6796,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3044,(R (R Z7291 u61 61) u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u9 Z516 9),Z5307,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u89 Z1511 89),Z6048,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2285 112),(R Z6922 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7416,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z764,Z5476,Z764,Z764⟩,⟨Z1752,Z6296,Z1752,Z1752⟩,⟨(R u112 Z2435 112),(R Z7047 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3564,Z7615,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,⟨Z1040,Z5684,Z1040,Z1040⟩,⟨(R u54 Z1932 54),(R Z6715 u75 75),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u49 Z2895 49),(R Z7194 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z331,Z5062,Z331,Z331⟩,⟨Z1307,Z5835,Z1307,Z1307⟩,⟨Z2165,Z6848,Z2165,Z2165⟩,⟨Z3078,(R Z7313 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z618,Z5353,Z618,Z618⟩,⟨(R u96 Z1559 96),Z6114,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6944,Z2333,Z2333⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨Z894,Z5501,Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6351,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z7069,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,Z7746,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z192,Z4745,Z192,Z192⟩,⟨Z1138,Z5752,Z1138,Z1138⟩,⟨(R u55 Z1989 55),Z6745,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2970 u50 50),(R Z7219 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z351,Z5148,Z351,Z351⟩,⟨(R Z1381 u25 25),Z5868,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2204,(R Z6873 u61 61),Z2204,Z2204⟩,⟨Z3145,(R Z7356 u75 75),Z3145,Z3145⟩⟩,⟨⟨Z658,Z5393,Z658,Z658⟩,⟨(R u96 Z1604 96),(R Z6176 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R Z6970 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,Z7499,Z3399,Z3399⟩⟩,⟨⟨(R Z933 u81 81),Z5549,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1819,(R Z6400 u61 61),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z7098,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3703,Z7776,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4900,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5783,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6769 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3003,(R Z7262 u74 74),Z3003,Z3003⟩⟩,⟨⟨(R Z405 u104 104),Z5218,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u96 Z1445 96),Z5980,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2240 u75 75),(R Z6900 u61 61),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3206 u118 118),(R Z7381 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z706,Z5426,Z706,Z706⟩,⟨(R u96 Z1656 96),(R Z6234 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z7015 u61 61),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R Z7565 u61 61),Z3495,Z3495⟩⟩,⟨⟨(R Z983 u81 81),Z5573,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1848,Z6535,Z1848,Z1848⟩,⟨Z2675,Z7142,Z2675,Z2675⟩,⟨Z3765,(R Z7816 u61 61),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3774,Z7830,(R u65 Z20 65)⟩,⟨Z989,Z5580,Z989,Z989⟩,⟨Z1860,Z6544,Z1860,Z1860⟩,⟨Z2680,Z7149,Z2680,Z2680⟩⟩,⟨⟨Z283,Z4920,Z283,Z283⟩,⟨(R (R Z1200 u85 85) u119 119),Z5788,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R Z6776 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3012,(R Z7269 u74 74),Z3012,Z3012⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5233,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1457 96),Z6008,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R Z6907 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u55 Z3229 55),(R (R Z7396 u61 61) u75 75),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z721,Z5436,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6260 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7026 u61 61),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,Z7591,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z5647,Z1023,Z1023⟩,⟨Z1906,Z6632,Z1906,Z1906⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R Z7179 u74 74) u75 75),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z299,Z5028,Z299,Z299⟩,⟨(R u96 Z1242 96),Z5814,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6811,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3049 u121 121),(R Z7298 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z565,Z5318,Z565,Z565⟩,⟨(R u32 Z1523 32),Z6068,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z6929 u75 75),Z2300,Z2300⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩,⟨⟨(R Z775 u75 75),Z5482,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1757,Z6316,Z1757,Z1757⟩,⟨(R u48 Z2467 48),(R Z7054 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3595,(R Z7631 u61 61),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5702,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1955,Z6725,Z1955,Z1955⟩,⟨Z2949,(R (R Z7201 u61 61) u74 74),Z2949,Z2949⟩⟩,⟨⟨Z340,Z5093,Z340,Z340⟩,⟨Z1333,Z5849,Z1333,Z1333⟩,⟨Z2179,(R Z6855 u61 61),Z2179,Z2179⟩,⟨Z3093,(R Z7322 u75 75),Z3093,Z3093⟩⟩,⟨⟨(R u9 Z625 9),Z5369,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1577 32),Z6132,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z6951,Z2339,Z2339⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5508,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6372,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z7079,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3645,(R Z7753 u61 61),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4795,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5760,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u55 Z1996 55),(R Z6750 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2991,(R (R Z7226 u61 61) u74 74),Z2991,Z2991⟩⟩,⟨⟨Z374,Z5163,Z374,Z374⟩,⟨(R u89 Z1401 89),Z5914,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2212,(R Z6885 u75 75),Z2212,Z2212⟩,⟨(R Z3153 u121 121),(R Z7363 u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z5407,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1629 32),(R Z6184 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z6999,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,Z7528,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5557,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1826,Z6423,Z1826,Z1826⟩,⟨Z2628,(R Z7106 u61 61),Z2628,Z2628⟩,⟨Z3715,Z7794,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3799,(R Z7841 u61 61),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1002,Z5584,Z1002,Z1002⟩,⟨(R Z1869 u104 104),(R Z6568 u61 61),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u54 Z2749 54),Z7156,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z287,Z4960,Z287,Z287⟩,⟨(R u32 Z1210 32),Z5794,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2086,Z6783,Z2086,Z2086⟩,⟨(R Z3021 u51 51),(R Z7275 u74 74),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z466 9),Z5276,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R (R Z1489 u25 25) u61 61),Z6029,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2269 112),(R Z6911 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3259 u119 119),Z7402,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z739,Z5453,Z739,Z739⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6270 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7038 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3514,Z7598,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z158,Z3855,Z158,Z158⟩,⟨Z1028,Z5668,Z1028,Z1028⟩,⟨Z1920,Z6664,Z1920,Z1920⟩,⟨(R u55 (R u54 Z2841 54) 55),(R (R Z7185 u74 74) u75 75),(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z310,Z5051,Z310,Z310⟩,⟨Z1250,Z5824,Z1250,Z1250⟩,⟨Z2146,Z6839,Z2146,Z2146⟩,⟨Z3055,(R Z7304 u75 75),Z3055,Z3055⟩⟩,⟨⟨Z590,Z5330,Z590,Z590⟩,⟨(R u96 Z1546 96),Z6080,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2318 u61 61),Z6933,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3328,Z7451,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5487,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,Z6340,Z1762,Z1762⟩,⟨(R u112 Z2475 112),(R Z7060 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,Z7735,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z3884,Z185,Z185⟩,⟨(R u21 Z1101 21),Z5721,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6732 u75 75),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2956,(R Z7207 u74 74),Z2956,Z2956⟩⟩,⟨⟨Z344,Z5101,Z344,Z344⟩,⟨(R u89 Z1340 89),Z5859,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2188 u74 74),Z6861,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3103,(R Z7326 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z634,Z5375,Z634,Z634⟩,⟨(R u32 Z1581 32),Z6148,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z6961,Z2343,Z2343⟩,⟨Z3385,(R Z7487 u61 61),Z3385,Z3385⟩⟩,⟨⟨Z924,Z5534,Z924,Z924⟩,⟨Z1809,Z6377,Z1809,Z1809⟩,⟨(R u113 Z2552 113),Z7085,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3658,(R Z7767 u61 61),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z247,Z4818,Z247,Z247⟩,⟨(R u21 Z1160 21),Z5767,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2021,(R Z6757 u74 74),Z2021,Z2021⟩,⟨(R Z2995 u121 121),(R Z7251 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z380,Z5188,Z380,Z380⟩,⟨(R u32 Z1424 32),(R Z5950 u61 61),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,Z6891,Z2226,Z2226⟩,⟨Z3158,(R Z7370 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z676,Z5413,Z676,Z676⟩,⟨(R u96 Z1645 96),(R Z6206 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z7003,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3458,Z7533,Z3458,Z3458⟩⟩,⟨⟨Z968,Z5562,Z968,Z968⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,⟨Z2648,Z7131,Z2648,Z2648⟩,⟨Z3756,Z7800,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1014,Z5608,Z1014,Z1014⟩,⟨(R (R Z1892 u33 33) u53 53),Z6592,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7162 u61 61),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z291,Z4971,Z291,Z291⟩,⟨(R u32 Z1219 32),Z5801,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u9 Z2096 9),Z6790,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3034,(R Z7281 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z475,Z5288,Z475,Z475⟩,⟨(R u89 Z1504 89),Z6044,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),(R Z6917 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7410 u61 61),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z747,Z5470,Z747,Z747⟩,⟨Z1749,(R (R Z6290 u61 61) u75 75),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z7044 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3521,Z7606,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3861,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1034,Z5678,Z1034,Z1034⟩,⟨(R u54 Z1927 54),(R Z6708 u61 61),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2887 u104 104) u118 118) u119 119),(R Z7189 u74 74),(R (R (R Z2887 u104 104) u118 118) u119 119),(R (R (R Z2887 u104 104) u118 118) u119 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5056,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5832,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2159,Z6845,Z2159,Z2159⟩,⟨Z3074,(R Z7310 u75 75),Z3074,Z3074⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5337,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1556 96),(R Z6104 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,Z6939,Z2329,Z2329⟩,⟨Z3337,Z7458,Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5495,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6348 u61 61),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7066 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,Z7741,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z189,Z4684,Z189,Z189⟩,⟨(R u54 Z1113 54),Z5730,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6740,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2965,(R (R Z7214 u61 61) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z348,Z5118,Z348,Z348⟩,⟨Z1369,Z5863,Z1369,Z1369⟩,⟨Z2201,Z6867,Z2201,Z2201⟩,⟨Z3139,(R Z7353 u75 75),Z3139,Z3139⟩⟩,⟨⟨Z652,Z5386,Z652,Z652⟩,⟨(R u96 Z1601 96),(R (R Z6170 u74 74) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6965,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,Z7493,Z3394,Z3394⟩⟩,⟨⟨(R Z930 u81 81),Z5543,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1815,Z6392,Z1815,Z1815⟩,⟨(R Z2574 u118 118),Z7093,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3665,Z7773,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z267,Z4875,Z267,Z267⟩,⟨(R u55 Z1167 55),Z5776,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z6764 u75 75),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨Z2999,(R Z7257 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z401 u104 104),Z5211,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1432 32),(R Z5968 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u75 75),Z6895,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3191,(R (R Z7376 u61 61) u75 75),Z3191,Z3191⟩⟩,⟨⟨Z695,Z5417,Z695,Z695⟩,⟨(R u96 Z1651 96),(R Z6228 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),Z7010,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3488,Z7546,Z3488,Z3488⟩⟩,⟨⟨Z972,Z5568,Z972,Z972⟩,⟨Z1844,(R Z6448 u61 61),Z1844,Z1844⟩,⟨(R (R Z2652 u50 50) u51 51),Z7137,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3762,Z7806,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z5624,Z1018,Z1018⟩,⟨Z1899,Z6608,Z1899,Z1899⟩,⟨(R u55 Z2796 55),(R (R Z7173 u74 74) u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z295,Z5015,Z295,Z295⟩,⟨(R u96 Z1235 96),Z5809,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6800,Z2110,Z2110⟩,⟨Z3045,(R (R Z7292 u61 61) u74 74),Z3045,Z3045⟩⟩,⟨⟨Z518,Z5308,Z518,Z518⟩,⟨(R Z1516 u85 85),Z6052,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R Z6923 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7417,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z765,Z5477,Z765,Z765⟩,⟨Z1753,Z6300,Z1753,Z1753⟩,⟨(R u112 Z2436 112),(R Z7050 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,Z7616,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1041,Z5692,Z1041,Z1041⟩,⟨(R u54 Z1934 54),Z6716,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u49 Z2901 49),(R Z7195 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z332,Z5068,Z332,Z332⟩,⟨Z1327,Z5836,Z1327,Z1327⟩,⟨Z2167,Z6849,Z2167,Z2167⟩,⟨Z3080,(R Z7314 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R u9 Z619 9),Z5359,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1560 96),Z6116,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,(R Z6945 u61 61),Z2334,Z2334⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5503,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6352,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2507 113),Z7072,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R Z7747 u61 61),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z193,Z4750,Z193,Z193⟩,⟨(R Z1142 u85 85),Z5755,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,Z6746,Z1990,Z1990⟩,⟨(R Z2971 u50 50),(R Z7220 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z352,Z5158,Z352,Z352⟩,⟨(R u89 Z1388 89),Z5869,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2205,Z6881,Z2205,Z2205⟩,⟨Z3146,(R Z7359 u75 75),Z3146,Z3146⟩⟩,⟨⟨Z660,Z5394,Z660,Z660⟩,⟨(R u96 Z1605 96),(R Z6177 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6992,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,(R Z7500 u61 61),Z3433,Z3433⟩⟩,⟨⟨(R Z934 u81 81),Z5550,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,Z6412,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7100,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3704,(R Z7781 u61 61),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z276,Z4901,Z276,Z276⟩,⟨(R (R Z1196 u85 85) u119 119),Z5784,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2041 48),(R Z6770 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,(R Z7263 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5220,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1446 96),Z5992,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2241 u75 75),(R (R Z6901 u74 74) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3208 u118 118),(R (R Z7382 u61 61) u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z707,Z5427,Z707,Z707⟩,⟨(R u96 Z1657 96),(R Z6236 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z7016,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3496,(R Z7566 u61 61),Z3496,Z3496⟩⟩,⟨⟨(R Z984 u81 81),Z5574,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1852,Z6536,Z1852,Z1852⟩,⟨Z2676,Z7143,Z2676,Z2676⟩,⟨Z3767,(R Z7817 u61 61),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7831 u61 61),(R u65 Z23 65)⟩,⟨Z992,Z5581,Z992,Z992⟩,⟨(R Z1865 u104 104),Z6548,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2724 113),(R Z7151 u61 61),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z284,Z4936,Z284,Z284⟩,⟨(R u32 Z1203 32),Z5791,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),(R Z6777 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3015,(R Z7270 u74 74),Z3015,Z3015⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5234,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1458 96),Z6020,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6908 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3234 u61 61),(R (R Z7397 u61 61) u75 75),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z723 u74 74),Z5439,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6264 u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),(R Z7035 u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,Z7594,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,Z5648,Z1024,Z1024⟩,⟨Z1912,Z6644,Z1912,Z1912⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z7180 u74 74) u75 75),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z300,Z5030,Z300,Z300⟩,⟨(R u96 Z1244 96),Z5815,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,⟨(R Z3051 u121 121),(R Z7299 u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z567,Z5321,Z567,Z567⟩,⟨(R u32 Z1532 32),Z6072,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,(R Z6930 u75 75),Z2306,Z2306⟩,⟨Z3320,Z7446,Z3320,Z3320⟩⟩,⟨⟨Z777,Z5484,Z777,Z777⟩,⟨Z1759,Z6320,Z1759,Z1759⟩,⟨(R u48 Z2471 48),(R Z7055 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3613,(R Z7632 u61 61),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z182,Z3878,Z182,Z182⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5704,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1957,Z6729,Z1957,Z1957⟩,⟨Z2950,(R Z7202 u74 74),Z2950,Z2950⟩⟩,⟨⟨Z341,Z5096,Z341,Z341⟩,⟨(R u89 Z1335 89),Z5852,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2183,Z6856,Z2183,Z2183⟩,⟨Z3099,(R Z7323 u75 75),Z3099,Z3099⟩⟩,⟨⟨Z628,Z5370,Z628,Z628⟩,⟨(R u32 Z1578 32),Z6136,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z6952,Z2340,Z2340⟩,⟨Z3378,Z7477,Z3378,Z3378⟩⟩,⟨⟨Z920,Z5524,Z920,Z920⟩,⟨Z1800,Z6373,Z1800,Z1800⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7080,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3649,Z7756,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4804,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u118 118),Z5764,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,(R Z6751 u74 74),Z2014,Z2014⟩,⟨Z2992,(R Z7248 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z377,Z5164,Z377,Z377⟩,⟨(R Z1411 u75 75),Z5922,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2217,Z6886,Z2217,Z2217⟩,⟨(R Z3154 u121 121),(R Z7364 u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z5408,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),(R Z6196 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),(R Z7000 u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3454,Z7529,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5558,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6424,Z1828,Z1828⟩,⟨Z2645,Z7128,Z2645,Z2645⟩,⟨Z3724,(R Z7795 u61 61),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3800,(R Z7842 u61 61),(R u65 Z62 65)⟩,⟨Z1004,Z5585,Z1004,Z1004⟩,⟨(R Z1870 u104 104),Z6572,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u54 Z2750 54),(R Z7157 u61 61),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z288,Z4962,Z288,Z288⟩,⟨(R u32 Z1212 32),Z5795,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2090 9),Z6784,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3023 u51 51),(R Z7276 u74 74),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u9 Z469 9),Z5281,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u89 Z1498 89),Z6032,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),(R Z6914 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3261 u119 119),Z7404,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z741,Z5455,Z741,Z741⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6272 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7039 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3515,Z7599,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨Z1029,Z5669,Z1029,Z1029⟩,⟨Z1922,Z6668,Z1922,Z1922⟩,⟨(R u55 (R u54 Z2843 54) 55),(R (R Z7186 u74 74) u75 75),(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z320,Z5052,Z320,Z320⟩,⟨(R u89 Z1281 89),Z5825,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2153,Z6840,Z2153,Z2153⟩,⟨Z3060,(R Z7305 u75 75),Z3060,Z3060⟩⟩,⟨⟨Z591,Z5332,Z591,Z591⟩,⟨(R u96 Z1547 96),Z6092,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6936,Z2326,Z2326⟩,⟨Z3331,(R Z7452 u61 61),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5488,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,Z6341,Z1763,Z1763⟩,⟨(R u112 Z2477 112),(R Z7061 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,Z7738,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z186,Z3885,Z186,Z186⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5723,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1972 u104 104),Z6734,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2958,(R Z7208 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z345,Z5107,Z345,Z345⟩,⟨(R u89 Z1342 89),Z5860,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2189,(R Z6862 u61 61),Z2189,Z2189⟩,⟨Z3104,(R Z7329 u75 75),Z3104,Z3104⟩⟩,⟨⟨(R u9 Z637 9),Z5377,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1582 32),Z6160,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z6962,Z2344,Z2344⟩,⟨Z3388,(R Z7488 u61 61),Z3388,Z3388⟩⟩,⟨⟨Z925,Z5538,Z925,Z925⟩,⟨Z1812,Z6380,Z1812,Z1812⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3660,(R Z7768 u61 61),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z261,Z4822,Z261,Z261⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5770,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6758 u74 74),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R Z2996 u121 121),(R Z7254 u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z382,Z5189,Z382,Z382⟩,⟨(R u32 Z1425 32),Z5956,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,Z6892,Z2227,Z2227⟩,⟨(R u54 Z3176 54),(R Z7371 u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z679,Z5414,Z679,Z679⟩,⟨(R u96 Z1647 96),(R Z6208 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z7006,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,Z7536,Z3460,Z3460⟩⟩,⟨⟨Z969,Z5563,Z969,Z969⟩,⟨Z1839,Z6441,Z1839,Z1839⟩,⟨(R (R Z2649 u50 50) u51 51),Z7134,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3759,Z7801,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1015,Z5618,Z1015,Z1015⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6596,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7170,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z292,Z4982,Z292,Z292⟩,⟨(R u32 Z1221 32),Z5803,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2099 9),Z6791,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3035,(R (R Z7282 u61 61) u74 74),Z3035,Z3035⟩⟩,⟨⟨Z478,Z5291,Z478,Z478⟩,⟨(R u89 Z1505 89),Z6045,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),(R Z6918 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7413,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z748,Z5472,Z748,Z748⟩,⟨Z1750,(R (R Z6292 u61 61) u75 75),Z1750,Z1750⟩,⟨(R u112 Z2433 112),(R Z7045 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,(R Z7611 u61 61),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3862,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1036,Z5679,Z1036,Z1036⟩,⟨(R u54 Z1930 54),(R Z6712 u61 61),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7192 u74 74),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z329,Z5058,Z329,Z329⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5833,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2162,Z6846,Z2162,Z2162⟩,⟨Z3075,(R Z7311 u75 75),Z3075,Z3075⟩⟩,⟨⟨(R Z616 u75 75),Z5338,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1557 96),(R Z6108 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2331,Z6940,Z2331,Z2331⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5498,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6349,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 (R Z2487 u104 104) 112),(R (R Z7067 u61 61) u75 75),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3632,Z7742,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z190,Z4720,Z190,Z190⟩,⟨(R u54 Z1114 54),Z5747,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,⟨(R Z2967 u50 50),(R Z7217 u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z349,Z5137,Z349,Z349⟩,⟨Z1378,Z5864,Z1378,Z1378⟩,⟨Z2202,(R Z6868 u61 61),Z2202,Z2202⟩,⟨Z3140,(R Z7354 u75 75),Z3140,Z3140⟩⟩,⟨⟨Z653,Z5388,Z653,Z653⟩,⟨(R u96 Z1602 96),(R (R Z6172 u74 74) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6968,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,Z7494,Z3395,Z3395⟩⟩,⟨⟨(R Z931 u81 81),Z5547,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1817,Z6396,Z1817,Z1817⟩,⟨(R u113 Z2603 113),(R Z7094 u61 61),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3668,Z7774,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4879,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1180,Z5778,Z1180,Z1180⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z6765 u75 75),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨Z3000,(R Z7258 u74 74),Z3000,Z3000⟩⟩,⟨⟨(R Z403 u104 104),Z5213,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u96 Z1440 96),Z5977,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u75 75),Z6898,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3203,(R Z7377 u75 75),Z3203,Z3203⟩⟩,⟨⟨Z697,Z5422,Z697,Z697⟩,⟨(R u96 Z1652 96),(R (R Z6230 u61 61) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),Z7013,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3489,Z7554,Z3489,Z3489⟩⟩,⟨⟨Z979,Z5569,Z979,Z979⟩,⟨Z1846,Z6533,Z1846,Z1846⟩,⟨Z2664,Z7138,Z2664,Z2664⟩,⟨Z3763,(R Z7807 u61 61),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5628,Z1019,Z1019⟩,⟨Z1900,Z6620,Z1900,Z1900⟩,⟨(R u55 Z2797 55),(R (R Z7174 u74 74) u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z296,Z5022,Z296,Z296⟩,⟨(R u96 Z1236 96),Z5811,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u121 121),(R Z6805 u61 61),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3046 u121 121),(R Z7293 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z519,Z5309,Z519,Z519⟩,⟨(R u32 Z1520 32),Z6061,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6924 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7420,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z771 u75 75),Z5478,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1754,Z6309,Z1754,Z1754⟩,⟨(R u112 Z2437 112),(R Z7051 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,(R Z7617 u61 61),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,⟨(R u21 Z1044 21),Z5694,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1936 54),Z6717,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u49 Z2907 49),(R Z7196 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z333,Z5072,Z333,Z333⟩,⟨(R Z1328 u25 25),Z5837,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2168,Z6850,Z2168,Z2168⟩,⟨Z3081,(R Z7317 u75 75),Z3081,Z3081⟩⟩,⟨⟨Z621,Z5360,Z621,Z621⟩,⟨(R u96 Z1561 96),Z6118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,Z6946,Z2335,Z2335⟩,⟨Z3357,Z7471,Z3357,Z3357⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5504,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z6362,Z1796,Z1796⟩,⟨(R u113 Z2509 113),Z7073,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,Z7748,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4753,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5757,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u55 Z1991 55),(R Z6747 u61 61),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2988,(R Z7221 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z353,Z5159,Z353,Z353⟩,⟨(R u89 Z1390 89),Z5870,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2207,(R Z6882 u61 61),Z2207,Z2207⟩,⟨Z3147,(R Z7360 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z664,Z5399,Z664,Z664⟩,⟨(R u96 Z1606 96),(R Z6178 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6993,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩,⟨⟨Z936,Z5551,Z936,Z936⟩,⟨Z1821,Z6416,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7101,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3708,Z7784,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z277,Z4903,Z277,Z277⟩,⟨(R (R Z1197 u85 85) u119 119),Z5785,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),(R Z6771 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,(R (R Z7264 u61 61) u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5221,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1450 96),Z5996,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R Z6902 u74 74),Z2242,Z2242⟩,⟨(R Z3210 u118 118),(R Z7386 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z718 u74 74),Z5429,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1658 96),(R Z6240 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z7019,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩,⟨⟨(R Z985 u81 81),Z5576,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1854,Z6540,Z1854,Z1854⟩,⟨Z2677,(R Z7144 u61 61),Z2677,Z2677⟩,⟨Z3769,Z7820,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R Z7832 u61 61),(R u65 Z24 65)⟩,⟨Z993,Z5582,Z993,Z993⟩,⟨(R Z1866 u104 104),Z6560,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),Z7152,(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z285,Z4946,Z285,Z285⟩,⟨(R u32 Z1206 32),Z5792,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,(R (R Z6778 u61 61) u75 75),Z2083,Z2083⟩,⟨Z3018,(R (R Z7271 u61 61) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z460 9),Z5257,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1466,Z6024,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6909 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,Z7398,Z3249,Z3249⟩⟩,⟨⟨Z724,Z5445,Z724,Z724⟩,⟨Z1712,(R Z6266 u75 75),Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R Z7036 u61 61),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3510,Z7595,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3852,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1025,Z5649,Z1025,Z1025⟩,⟨Z1918,Z6648,Z1918,Z1918⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7181 u74 74) u75 75),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z308,Z5034,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5816,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z6815,Z2144,Z2144⟩,⟨Z3052,(R Z7300 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z574,Z5323,Z574,Z574⟩,⟨(R u32 Z1534 32),Z6074,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R (R Z6931 u61 61) u75 75),Z2310,Z2310⟩,⟨Z3322,Z7447,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5485,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,Z6324,Z1760,Z1760⟩,⟨(R u112 Z2472 112),(R Z7058 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,⟨Z1095,Z5706,Z1095,Z1095⟩,⟨Z1959,(R Z6730 u61 61),Z1959,Z1959⟩,⟨Z2952,(R Z7205 u74 74),Z2952,Z2952⟩⟩,⟨⟨Z342,Z5098,Z342,Z342⟩,⟨(R u89 Z1337 89),Z5857,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2184 u74 74),Z6857,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3100,(R Z7324 u75 75),Z3100,Z3100⟩⟩,⟨⟨(R u9 Z630 9),Z5373,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1579 32),Z6140,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z6953,Z2341,Z2341⟩,⟨Z3380,(R Z7478 u61 61),Z3380,Z3380⟩⟩,⟨⟨Z922,Z5526,Z922,Z922⟩,⟨Z1801,Z6375,Z1801,Z1801⟩,⟨(R u113 Z2550 113),(R Z7081 u61 61),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,Z7757,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4809,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z5765,Z1148,Z1148⟩,⟨Z2016,(R Z6754 u74 74),Z2016,Z2016⟩,⟨(R Z2993 u121 121),(R Z7249 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z378,Z5186,Z378,Z378⟩,⟨(R u32 Z1418 32),Z5942,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,Z6887,Z2218,Z2218⟩,⟨(R Z3156 u121 121),(R Z7368 u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z5409,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),(R Z6200 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z7001,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3455,(R Z7530 u61 61),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5560,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z6428,Z1834,Z1834⟩,⟨Z2646,Z7129,Z2646,Z2646⟩,⟨Z3733,(R Z7796 u61 61),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7852 u61 61),(R u65 Z64 65)⟩,⟨Z1005,Z5586,Z1005,Z1005⟩,⟨Z1871,Z6576,Z1871,Z1871⟩,⟨(R u54 Z2754 54),Z7160,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z289,Z4964,Z289,Z289⟩,⟨(R u32 Z1215 32),Z5798,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2093 9),Z6786,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3025 u51 51),(R (R Z7277 u61 61) u74 74),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z471,Z5283,Z471,Z471⟩,⟨(R u89 Z1499 89),(R Z6036 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2274 112),(R Z6915 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3262 u119 119),Z7405,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z742,Z5464,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6284 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z7040 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3517,Z7602,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨Z1030,Z5671,Z1030,Z1030⟩,⟨Z1923,(R Z6672 u61 61),Z1923,Z1923⟩,⟨(R u55 (R u54 Z2844 54) 55),(R (R (R Z7187 u61 61) u74 74) u75 75),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5053,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5826,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2154,Z6841,Z2154,Z2154⟩,⟨Z3061,(R (R Z7306 u61 61) u75 75),Z3061,Z3061⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5334,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1548 96),Z6096,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6937,Z2327,Z2327⟩,⟨Z3333,Z7454,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5490,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z6343,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z7062 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,Z7739,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,Z4512,Z187,Z187⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5726,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6738,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2959,(R Z7209 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z346,Z5111,Z346,Z346⟩,⟨(R Z1359 u74 74),Z5861,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2192,Z6863,Z2192,Z2192⟩,⟨Z3133,(R Z7330 u75 75),Z3133,Z3133⟩⟩,⟨⟨Z647,Z5378,Z647,Z647⟩,⟨(R u96 Z1599 96),Z6164,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z6963,Z2345,Z2345⟩,⟨Z3390,Z7491,Z3390,Z3390⟩⟩,⟨⟨Z926,Z5540,Z926,Z926⟩,⟨Z1813,Z6389,Z1813,Z1813⟩,⟨(R u113 Z2557 113),Z7088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3661,Z7769,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z262,Z4848,Z262,Z262⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5771,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z2025 u104 104),(R Z6761 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2997 u121 121),(R Z7255 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z385,Z5192,Z385,Z385⟩,⟨(R u32 Z1426 32),Z5960,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6893,Z2229,Z2229⟩,⟨(R Z3181 u61 61),(R Z7374 u75 75),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z689,Z5415,Z689,Z689⟩,⟨(R u96 Z1648 96),(R Z6212 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z7007,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3465,Z7537,Z3465,Z3465⟩⟩,⟨⟨Z970,Z5564,Z970,Z970⟩,⟨Z1840,Z6443,Z1840,Z1840⟩,⟨(R (R Z2650 u50 50) u51 51),Z7135,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3760,(R Z7802 u61 61),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5621,Z1016,Z1016⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6600 u61 61),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z7171 u61 61),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z293,Z5001,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5805,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2102 9),(R Z6792 u61 61),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3042,(R Z7290 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u9 Z513 9),Z5297,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1508,Z6046,Z1508,Z1508⟩,⟨(R u112 Z2281 112),(R Z6919 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7414,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z749,Z5473,Z749,Z749⟩,⟨Z1751,Z6293,Z1751,Z1751⟩,⟨(R u112 Z2434 112),(R Z7046 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,Z7612,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3863,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1037,Z5681,Z1037,Z1037⟩,⟨Z1931,(R Z6714 u74 74),Z1931,Z1931⟩,⟨(R (R (R Z2890 u104 104) u118 118) u119 119),(R Z7193 u74 74),(R (R (R Z2890 u104 104) u118 118) u119 119),(R (R (R Z2890 u104 104) u118 118) u119 119)⟩⟩,⟨⟨Z330,Z5059,Z330,Z330⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5834,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2164,(R Z6847 u61 61),Z2164,Z2164⟩,⟨Z3077,(R Z7312 u75 75),Z3077,Z3077⟩⟩,⟨⟨(R Z617 u74 74),Z5339,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1558 96),Z6112,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z6943,Z2332,Z2332⟩,⟨Z3341,(R Z7460 u61 61),Z3341,Z3341⟩⟩,⟨⟨Z883,Z5499,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6350,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7068,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3633,Z7745,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z191,Z4732,Z191,Z191⟩,⟨Z1133,Z5749,Z1133,Z1133⟩,⟨(R u55 Z1980 55),Z6742,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R Z2968 u50 50),(R Z7218 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z350,Z5143,Z350,Z350⟩,⟨Z1380,Z5865,Z1380,Z1380⟩,⟨Z2203,Z6871,Z2203,Z2203⟩,⟨Z3141,(R Z7355 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z654,Z5389,Z654,Z654⟩,⟨(R u96 Z1603 96),(R Z6174 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6969,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,Z7495,Z3397,Z3397⟩⟩,⟨⟨(R Z932 u81 81),Z5548,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,(R Z6398 u61 61),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z7097,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3670,(R Z7775 u61 61),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4899,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1191,Z5779,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R Z6766 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3002,(R Z7259 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R Z404 u104 104),Z5217,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u96 Z1444 96),Z5979,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2239 u75 75),Z6899,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3205 u118 118),(R Z7380 u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z705,Z5423,Z705,Z705⟩,⟨(R u96 Z1654 96),(R (R Z6232 u61 61) u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z7014,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3491,(R Z7556 u61 61),Z3491,Z3491⟩⟩,⟨⟨Z980,Z5570,Z980,Z980⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,⟨Z2670,Z7139,Z2670,Z2670⟩,⟨Z3764,Z7815,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z5634,Z1021,Z1021⟩,⟨Z1901,Z6624,Z1901,Z1901⟩,⟨(R u55 Z2807 55),(R (R Z7175 u74 74) u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z297,Z5025,Z297,Z297⟩,⟨(R u96 Z1238 96),Z5812,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6808,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3047 u121 121),(R Z7294 u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z522,Z5312,Z522,Z522⟩,⟨(R u32 Z1521 32),Z6062,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,(R Z6925 u75 75),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7421,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z773 u75 75),Z5479,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1755,Z6311,Z1755,Z1755⟩,⟨(R u48 Z2457 48),(R (R Z7052 u61 61) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3589,Z7620,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5696,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u54 Z1941 54),Z6722,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2946,(R Z7199 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z335,Z5073,Z335,Z335⟩,⟨(R Z1329 u25 25),Z5847,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2170,Z6853,Z2170,Z2170⟩,⟨Z3086,(R Z7318 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z622,Z5362,Z622,Z622⟩,⟨(R u32 Z1574 32),Z6120,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,Z6949,Z2337,Z2337⟩,⟨Z3359,Z7472,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5505,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z6364,Z1797,Z1797⟩,⟨(R u113 Z2511 113),Z7075,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,Z7751,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5758,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u55 Z1993 55),(R (R Z6748 u74 74) u75 75),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2989,(R Z7224 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z354,Z5160,Z354,Z354⟩,⟨(R u89 Z1397 89),Z5871,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2208,(R Z6883 u61 61),Z2208,Z2208⟩,⟨Z3151,(R (R Z7361 u61 61) u75 75),Z3151,Z3151⟩⟩,⟨⟨(R Z665 u73 73),Z5404,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1607 96),(R Z6180 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z6994,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,Z7524,Z3436,Z3436⟩⟩,⟨⟨Z941,Z5553,Z941,Z941⟩,⟨Z1822,Z6420,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7104,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3710,Z7785,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z281,Z4906,Z281,Z281⟩,⟨(R (R Z1198 u85 85) u119 119),Z5786,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2045 48),(R Z6772 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,(R Z7265 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5227,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1451 96),Z6000,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z6903 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R (R Z7387 u61 61) u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u74 74),Z5430,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6244 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),Z7020,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,Z7589,Z3500,Z3500⟩⟩,⟨⟨(R Z986 u81 81),Z5577,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1858,Z6541,Z1858,Z1858⟩,⟨Z2678,Z7145,Z2678,Z2678⟩,⟨Z3771,Z7821,Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44451 ok44451)
