import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s36032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 1125976880844029964) (lf 57349)) (node (lf 30239724199943) (lf 1144046257687216240) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023060679) (lf 7527172388865490616350) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 725157614727577612) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3309935) (lf 891790796242894862) (lf 9597722763)) (node (lf 25841409253391) (lf 9372080975723843518480) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 6862999537914772619308) (lf 5436416017) (lf 5436416017)) (node (lf 16980582581) (lf 2818842646) (lf 16980582581) (lf 16980582581))) (node (node (lf 114908697059465) (lf 981874339165716504) (lf 90166933094422) (lf 114908697059465)) (node (lf 3691307031) (lf 9371783742546483036184) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068499) (lf 9298059832039456702516) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227422780) (lf 1071965570347876385) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7969822190145161560200) (lf 1080959579020197934) (lf 1107976775717437478) (lf 7969822190145161560200)) (node (lf 12684992669) (lf 9150422815860589019164) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9371873840927309676616) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 891787497707847688) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1071933684510441484) (lf 1006706695)) (node (lf 1384489) (lf 9297843639466133225488) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 9298113863140357341214) (lf 14027399305) (lf 14027399305)) (node (lf 16174915757) (lf 1071933684510367756) (lf 16174915757) (lf 16174915757))) (node (node (lf 112710479093899) (lf 3473785) (lf 1107963581578412046) (lf 112710479093899)) (node (lf 131404458745999) (lf 6862900447727854010392) (lf 131404458745999) (lf 131404458745999)) (node (lf 185823505596499) (lf 9372026947921477763116) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538359) (lf 891802890870751265) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 46732801155093) (lf 981874339434151964) (lf 137447141097494) (lf 46732801155093)) (node (lf 3825655833) (lf 9298122867041077215256) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 7896044233139708969014) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388959) (lf 141303216980072) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506572181645) (lf 918834390481076278) (lf 108858631045162) (lf 121506572181645)) (node (lf 17114325179) (lf 9150566931048665137180) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 9371927887421373104206) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 7748380183268449107976) (lf 3490073) (lf 3490073)))) (node (node (node (lf 891803995215036551) (lf 3457357) (lf 6051198666989325418510) (lf 891803995215036551)) (node (lf 101716168319113) (lf 7379409277394614468624) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 8855220874082240544808) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 891801246435426318) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863667727) (lf 3359103) (lf 7748371182666264117268) (lf 43433863667727)) (node (lf 11879702701) (lf 9371702677753190219800) (lf 11879702701) (lf 11879702701)) (node (lf 1531274456545771540) (lf 9371783754641110941742) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 13872528070710259417144) (lf 1157540564095877158) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339658901) (lf 1116982328389730334) (lf 747687700915863588) (lf 99516339658901)) (node (lf 16711622825) (lf 7895918118056491204636) (lf 16711622825) (lf 16711622825)) (node (lf 6376087635) (lf 9150548930943806783542) (lf 6376087635) (lf 6376087635)) (node (lf 2105585) (lf 6124949611188743929864) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609742) (lf 1116994973108994106) (lf 9076743949046417866822) (lf 999903581619609742)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 9298239994716249522262) (lf 729121) (lf 729121)) (node (lf 3522847) (lf 9076743914961557405704) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014209028) (lf 3539285) (lf 1125977980355657742) (lf 79791760605869320014209028)) (node (lf 33538124898317) (lf 9297978747454954586128) (lf 33538124898317) (lf 33538124898317)) (node (lf 131406606491791) (lf 8855337967672552390696) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323012656) (lf 141297176625172) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 891794097059708948) (lf 7600842263877932630150)) (node (lf 3825639461) (lf 9297942723055982067736) (lf 3825639461) (lf 3825639461)) (node (lf 65426915254295) (lf 9371900848231422787630) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204713140411) (lf 6979665953) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10256632915856673923078) (lf 1134999476013858856) (lf 9076689887159191650340) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 6862999529118679597084) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 8855364999165921312826) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 8781289765007005958152) (lf 3383707) (lf 3383707))) (node (node (lf 3020234789) (lf 1080977171206242382) (lf 3020234789) (lf 3020234789)) (node (lf 14295867593) (lf 7822239229252087496734) (lf 14295867593) (lf 14295867593)) (node (lf 1712289) (lf 725157614459142152) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 666609712141336588) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 7748371178268217606156) (lf 1335431)) (node (lf 1324087980348203014) (lf 5756068777307456864272) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1035945575462789254) (lf 9298059819944828796958) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584161833) (lf 88520081457164) (lf 7584161833) (lf 7584161833))) (node (node (lf 42332338626565) (lf 3441009) (lf 1107963581577904142) (lf 42332338626565)) (node (lf 61026049810447) (lf 6715317487938654404632) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948559) (lf 9297969755648862617644) (lf 16174948559) (lf 16174948559)) (node (lf 138555110080692) (lf 141300532297750) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 7674566190327676371080) (lf 1144003925751349272) (lf 91262283989014) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 9371846792941266337816) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176198) (lf 9371873829932193398836) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980598973) (lf 1107994368642302022) (lf 16980598973) (lf 16980598973))) (node (node (lf 6107389983) (lf 819754099167117364) (lf 9076689888258703278118) (lf 6107389983)) (node (lf 4228341815) (lf 8043699236229295472668) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 9371927884122838220872) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 1107960283042856968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 891789699013197836) (lf 1543626759)) (node (lf 57727112241189) (lf 7379400270195359711248) (lf 57727112241189) (lf 57727112241189)) (node (lf 22146564172) (lf 9371909846634584522782) (lf 22146564172) (lf 22146564172)) (node (lf 131957100478636) (lf 1107974028415385612) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 112711552868493) (lf 3219847) (lf 9224480000436622770190) (lf 112711552868493)) (node (lf 1071961176731410574) (lf 7822131139562495524888) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120410819158163) (lf 9297969756748374245422) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775440087) (lf 1157555957124677668) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46732801122309) (lf 774708756708950046) (lf 1107994367903711254) (lf 46732801122309)) (node (lf 8120639541) (lf 9372026936926361485336) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 8855337975369133785142) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106302) (lf 141303753916520) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282853224596) (lf 981884785264377910) (lf 115455700910122) (lf 990895282853224596)) (node (lf 12819226783) (lf 9372080982320913285148) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 9372062995410194464846) (lf 14966972575) (lf 14966972575)) (node (lf 3277083) (lf 9224119709167897591816) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133315338245) (lf 3440975) (lf 7748299121773691174926) (lf 40133315338245)) (node (lf 828755251310133384) (lf 7895918111459421437968) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731143) (lf 7379517376979811090472) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 141296774479886) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87420906365067) (lf 3473791) (lf 747678904822841364) (lf 87420906365067)) (node (lf 11879686313) (lf 8043555118842196099096) (lf 11879686313) (lf 11879686313)) (node (lf 1745107) (lf 9371846805035894243374) (lf 1745107) (lf 1745107)) (node (lf 16712130777) (lf 1071947978161569825) (lf 16712130777) (lf 16712130777))) (node (node (lf 810733705035423890) (lf 783718705078321192) (lf 8781397866791225835556) (lf 810733705035423890)) (node (lf 483371) (lf 9297870667660967264284) (lf 483371) (lf 483371)) (node (lf 8255135827) (lf 9150566945342316298294) (lf 8255135827) (lf 8255135827)) (node (lf 3227907) (lf 630578721601978376) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 981894680869027912) (lf 1126008766681907270) (lf 270365)) (node (lf 2105535) (lf 6862972508620426952734) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 9298239996915272777818) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 1125974681821446152) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3375457) (lf 7748371179367729233934) (lf 92919001325703)) (node (lf 11879686309) (lf 7896107262643771342864) (lf 11879686309) (lf 11879686309)) (node (lf 1071978771065200782) (lf 8855364989270316662824) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16175194289) (lf 1157540562887917588) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 734173610880778264) (lf 945837292588253204) (lf 1187857)) (node (lf 3557072917) (lf 7600878297068635340824) (lf 3557072917) (lf 3557072917)) (node (lf 65426781003847) (lf 9298140893534214635566) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578791643) (lf 130849266024481) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 84023517546408279848181766) (lf 837764099630121004) (lf 9076743930354720194596) (lf 84023517546408279848181766)) (node (lf 4094074909) (lf 7379517370382741323804) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 9298113878533520130106) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 6051198663690790535176) (lf 3260681) (lf 3260681))) (node (node (lf 3557138469) (lf 1144030864524427348) (lf 3557138469) (lf 3557138469)) (node (lf 1736908) (lf 9150404802561591132190) (lf 1736908) (lf 1736908)) (node (lf 1892515) (lf 141296371154952) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 89070240874630) (lf 3522871) (lf 9224110704167666089996) (lf 89070240874630)) (node (lf 127005875314855) (lf 6420151563962208682000) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 8043708244528061857822) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 747686058225090572) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143932933) (lf 3539313) (lf 8781541969884674048014) (lf 42333143932933)) (node (lf 91277957943850287122137102) (lf 8043483061248158040088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 8855364991469339918380) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 130852689133590) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 1071947978161569814) (lf 14161191059)) (node (lf 1107989974287311014) (lf 9298086838244058185752) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568553951430) (lf 9371900851529957670964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138711704186097745982) (lf 1157555960211685458) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 155037179789342) (lf 954862087988478004) (lf 9076743931454231822374) (lf 155037179789342)) (node (lf 4228309023) (lf 9371873816738053865500) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 9371927886321861476428) (lf 6376054815) (lf 6376054815)) (node (lf 3227927) (lf 7305649318299359805448) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 945832894541742092) (lf 4764917767)) (node (lf 89462576903014139050622984) (lf 8043483056850111528976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1495245659191222284) (lf 9371927861033094037534) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69826572574799) (lf 78067540344846) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891648401546) (lf 3342715) (lf 891794094777614356) (lf 918828891648401546)) (node (lf 3288719401) (lf 9150296712871999160344) (lf 3288719401) (lf 3288719401)) (node (lf 1089990970819895442) (lf 7896026214343152943150) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310192311) (lf 1157562554194542628) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10182981059645284720644) (lf 837759151492251678) (lf 1108000964973576214) (lf 10182981059645284720644)) (node (lf 12416639157) (lf 6420178592157042720796) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 9371864823832450269238) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 1157560360137310318) (lf 2105473) (lf 2105473))) (node (node (lf 2080563215) (lf 1144014371850010678) (lf 130849266532394) (lf 2080563215)) (node (lf 516145) (lf 6862945487022662680606) (lf 516145) (lf 516145)) (node (lf 778329) (lf 9298122900026426048596) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 1071931485487185928) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 738668406630432782) (lf 40133852274697)) (node (lf 1342104577880981547) (lf 9297933711458680799248) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197523471) (lf 9150404808059149271080) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773255855) (lf 1157562552718147598) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124972175) (lf 734173610343907344) (lf 9224119715764967358484) (lf 113810124972175)) (node (lf 16174686377) (lf 6715398552731947221016) (lf 16174686377) (lf 16174686377)) (node (lf 14564368533) (lf 8043708253324154880046) (lf 14564368533) (lf 14564368533)) (node (lf 2056315) (lf 1157560355305472038) (lf 2056315) (lf 2056315))) (node (node (lf 954862087519273109) (lf 900812295390167080) (lf 945846087204552740) (lf 954862087519273109)) (node (lf 12752224443) (lf 7895981168451274506268) (lf 12752224443) (lf 12752224443)) (node (lf 1126021967399051474) (lf 9372026953419035902006) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3318163) (lf 5460875831733246869512) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1144024267454660680) (lf 1108000964973756498) (lf 1319069)) (node (lf 2105533) (lf 7895990176750040891422) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 9372081016405773746266) (lf 1810649) (lf 1810649)) (node (lf 3408169) (lf 5460875833932270125068) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 9224110705267177717774) (lf 110511187435657)) (node (lf 11611185293) (lf 7822347307946563190800) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 7896161319033439420456) (lf 5436465229) (lf 5436465229)) (node (lf 2056435) (lf 1157555956050935828) (lf 2056435) (lf 2056435))) (node (node (lf 82208726765350394861289480) (lf 810737553325326360) (lf 1107966880113295380) (lf 82208726765350394861289480)) (node (lf 103915996881045) (lf 8855256894083166552088) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907479) (lf 9372062977818008420398) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372081034555501134042) (lf 135250735710250) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 84628054252200188107210772) (lf 810743601377476654) (lf 1125990074984235044) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 8855256896282189807644) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9298140900131284402234) (lf 8389369885) (lf 8389369885)) (node (lf 3162383) (lf 7748299118475156291592) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 1135024764781297750) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990151) (lf 7527109338470707314718) (lf 47834057990151) (lf 47834057990151)) (node (lf 133056612319394) (lf 74769609531400) (lf 133056612319394) (lf 133056612319394)) (node (lf 3359023) (lf 9076464693983683182604) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1409392645) (lf 3440961) (lf 9224119711366920847372) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 7600743184681767469072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399367) (lf 9371873817837565493278) (lf 14027399367) (lf 14027399367)) (node (lf 2056427) (lf 891801246301208588) (lf 2056427) (lf 2056427))) (node (node (lf 86321394720907) (lf 3375481) (lf 8781596013080202592270) (lf 86321394720907)) (node (lf 131403519221903) (lf 6346391613663047041048) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 9298113870836938735660) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 135248588226582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 918823944650850332) (lf 115454224187414) (lf 29139004497941)) (node (lf 135252682399910) (lf 9298113859841822457880) (lf 135252682399910) (lf 135252682399910)) (node (lf 8120901719) (lf 9298140896832749518900) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889919) (lf 1126015366369067090) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 6241361941) (lf 1135006073083625524) (lf 1125991174495862822) (lf 6241361941)) (node (lf 8523341855) (lf 8043744272225569259548) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 9298122896727891165262) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 9076536749378697986056) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 1071933684510949388) (lf 13355786375)) (node (lf 101716168335525) (lf 6420178585559972954128) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738445) (lf 7379481348182792060968) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367253550) (lf 747686058359308302) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 25840603766799) (lf 3441021) (lf 1125981278890541076) (lf 25840603766799)) (node (lf 3288702993) (lf 6715371531134182948888) (lf 3288702993) (lf 3288702993)) (node (lf 51132995624981) (lf 7600896323561772761134) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 891803990382395425) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108257235091) (lf 954852741804097566) (lf 137447141605398) (lf 117108257235091)) (node (lf 12416622761) (lf 7379409283991684235292) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 7896161326730020814902) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 5239505895649074839560) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550765582) (lf 954865386523361338) (lf 1126030756914511914) (lf 86441664369572614550765582)) (node (lf 466993) (lf 7895963155152276619294) (lf 466993) (lf 466993)) (node (lf 761945) (lf 9372026969911710318676) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 891787499989942280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 945833992576483342) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7822203192758487072784) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 8043618178033072422952) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762365821102) (lf 747686058761961492) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113811198697611) (lf 819744752043212816) (lf 1071938082556952596) (lf 113811198697611)) (node (lf 20535754804) (lf 7822203197156533583896) (lf 20535754804) (lf 20535754804)) (node (lf 1761367) (lf 9371873826633658515502) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 141300532297770) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447000599) (lf 963862690173468712) (lf 1125990074983727140) (lf 47832447000599)) (node (lf 16778756283) (lf 7895990175650529263644) (lf 16778756283) (lf 16778756283)) (node (lf 137453719216338) (lf 9150485882748046737466) (lf 137453719216338) (lf 137453719216338)) (node (lf 3449251) (lf 639585916695986184) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 1135019267223158860) (lf 1126030756914511976) (lf 1368227)) (node (lf 1450145) (lf 6862999530218191224862) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 90170759061540) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 7305550241306580729868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609030) (lf 3457381) (lf 747675610448707598) (lf 900803498022609030)) (node (lf 26941189349415) (lf 9371900831738748370960) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448841) (lf 9371909852132142661672) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 90170758299670) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 918823944382414872) (lf 747687700647411734) (lf 82209907429036952849055752)) (node (lf 846777897163456660) (lf 7600896311467144855576) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511432038939215052822) (lf 9371765743541136310324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372076526007534436538) (lf 141304022384682) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 828750302635262088) (lf 927837191689322542) (lf 891803990382428198) (lf 828750302635262088)) (node (lf 16980091067) (lf 7527109337371195686940) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 9298276008120105762874) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 9224038644374604775432) (lf 3375377) (lf 3375377))) (node (node (lf 98967590576290) (lf 1135026963804553306) (lf 98967590576290) (lf 98967590576290)) (node (lf 1468220762757849094) (lf 8855274911780210950174) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040911047) (lf 141296371826696) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 76968632696844) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 17314136068) (lf 3326259) (lf 6125057699778824273932) (lf 17314136068)) (node (lf 1324087980348211239) (lf 1135043456478969976) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1035945575865450695) (lf 7822320294045380313118) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108016365720617126) (lf 725160913262510092) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9530605707) (lf 3342703) (lf 945833992576647182) (lf 9530605707)) (node (lf 61026049810471) (lf 5829873772398985314328) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 7822230229749414133804) (lf 7583965201) (lf 7583965201)) (node (lf 16711852213) (lf 10804871190) (lf 16711852213) (lf 16711852213))) (node (node (lf 97316510998665) (lf 1080953530968047640) (lf 1071946878649925654) (lf 97316510998665)) (node (lf 7986405415) (lf 7600959361861928157208) (lf 7986405415) (lf 7986405415)) (node (lf 135804116164807) (lf 9371846808334429126708) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 1071965573770756166) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959676957) (lf 1116988376039227438) (lf 1125991174495354918) (lf 3959676957)) (node (lf 16980091053) (lf 9297996768450533867548) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 7896161336625625464904) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 945830694041600008) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1107962482066276364) (lf 1543577607)) (node (lf 26940786663461) (lf 5829873768000938803216) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 8043744273325080887326) (lf 14564270217) (lf 14564270217)) (node (lf 16980222125) (lf 1071945231396356108) (lf 16980222125) (lf 16980222125))) (node (node (lf 112711552835723) (lf 3506553) (lf 1125977980356329486) (lf 112711552835723)) (node (lf 855780697969049742) (lf 7379409281792660979736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 9372080991117006307372) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672231) (lf 891802894830452772) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29139004465157) (lf 1134996726765027356) (lf 945864778902454294) (lf 29139004465157)) (node (lf 8120639543) (lf 9371909843336049639448) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 8043618185729653817398) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 135247849914401) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121508719730837) (lf 927841589735833654) (lf 1071965570347876394) (lf 121508719730837)) (node (lf 12819292335) (lf 9298140883638609985564) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 9150666037728258162766) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 747672311913824264) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3490125) (lf 6124985643284297842702) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7526983229984559317008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 9150368779262130241576) (lf 5436465167) (lf 5436465167)) (node (lf 132507192058063) (lf 1157533965415399438) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 8781388850795878055956) (lf 9961593105863934074886)) (node (lf 11879702697) (lf 6862963498122637312024) (lf 11879702697) (lf 11879702697)) (node (lf 1531274456747122708) (lf 7600959373956556062766) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 13872528070710259286072) (lf 91266444738593) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 117108525703317) (lf 1134996726899245086) (lf 7305658340891777351716) (lf 117108525703317)) (node (lf 16711622809) (lf 8043492070646436053020) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 9298122883533751631926) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 630578717441228808) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619609742) (lf 1135009371618508858) (lf 9224317901636362715206) (lf 999903581619609742)) (node (lf 1564857) (lf 8043555122140730982430) (lf 1564857) (lf 1564857)) (node (lf 663585) (lf 9372026971011221946454) (lf 663585) (lf 663585)) (node (lf 3178789) (lf 9224317867551502254088) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3359063) (lf 6125057700878335901710) (lf 84122371432583)) (node (lf 90671650296583557193433100) (lf 9371765723749927010320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978771065200838) (lf 9150485872852442087464) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 111225898279995991730552880) (lf 891801246838079508) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7600842271574581174410) (lf 1080953530431176720) (lf 8781541973183208931348) (lf 7600842271574581174410)) (node (lf 3825639445) (lf 7600869289869380583448) (lf 3825639445) (lf 3825639445)) (node (lf 52232641470535) (lf 9150548926545760272430) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067229371) (lf 10805379114) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10256777031044749778950) (lf 1144006675268616232) (lf 9224263839749136498724) (lf 10256777031044749778950)) (node (lf 4094124061) (lf 8043591149838238384156) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 9298086856935755857978) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 9076437670186895654920) (lf 3178761) (lf 3178761))) (node (node (lf 29139809902597) (lf 1135020366734786638) (lf 29139809902597) (lf 29139809902597)) (node (lf 14228750536) (lf 7896026205547059920926) (lf 14228750536) (lf 14228750536)) (node (lf 9445732885817342951584) (lf 1157503178686709768) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309867) (lf 6051198665889813790732) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 738667311682322444) (lf 1204363)) (node (lf 100617059377319) (lf 5829855753602429288464) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442438) (lf 7600977379558972555294) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032777) (lf 141296639590412) (lf 8121032777) (lf 8121032777))) (node (node (lf 24740957921293) (lf 3457393) (lf 1125977980355821582) (lf 24740957921293)) (node (lf 34637770711055) (lf 6862891440528599253016) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 8043618180232095678508) (lf 14027448465) (lf 14027448465)) (node (lf 136355683926196) (lf 115454224113686) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 7674638256168252850316) (lf 734173611149213724) (lf 891803990382395414) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 7896134288639582126104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621101266) (lf 7896161325630509187124) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2089087) (lf 1126008766681628705) (lf 2089087) (lf 2089087))) (node (node (lf 155035032076316) (lf 837768497676632116) (lf 9224263840848648126502) (lf 155035032076316)) (node (lf 4228341791) (lf 9371864809538799108124) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 9372026963314640552008) (lf 6376087583) (lf 6376087583)) (node (lf 3293461) (lf 1125974681820774408) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 8781541968785162420236) (lf 2617368583)) (node (lf 26940786663433) (lf 7600761199080276983824) (lf 26940786663433) (lf 26940786663433)) (node (lf 22146662476) (lf 8855419026968287068190) (lf 22146662476) (lf 22146662476)) (node (lf 138554170245292) (lf 1125988426924900364) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 112711552966797) (lf 3244411) (lf 738671705165316116) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 7895918115857467949080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954121427) (lf 6863008546213539004462) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775308983) (lf 1107975676205760545) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10182836931263069331460) (lf 783715955963707422) (lf 1126008766681628694) (lf 10182836931263069331460)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 9150485880549023481910) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 137449758998632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224588) (lf 1080963977066709046) (lf 1071972167417741354) (lf 990895282853224588)) (node (lf 17114325167) (lf 6346436652957855711262) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 9372081009808703979598) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 891787497708011528) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541666164741) (lf 3457359) (lf 666610817155891214) (lf 22541666164741)) (node (lf 828759099802173576) (lf 8043492064049366286352) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5302181903) (lf 7822239234749645635624) (lf 5302181903) (lf 5302181903)) (node (lf 132507191861423) (lf 1071934784021995534) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96216999387275) (lf 3506559) (lf 7748380189865518874644) (lf 96216999387275)) (node (lf 11879686289) (lf 9297933715856727310360) (lf 11879686289) (lf 11879686289)) (node (lf 14295916693) (lf 7600977388355065577518) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 1071947981584711718) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848893111279762) (lf 810740302842593320) (lf 9076545771971115532324) (lf 954848893111279762)) (node (lf 8254873643) (lf 9371657643955939688476) (lf 8254873643) (lf 8254873643)) (node (lf 1007707) (lf 9298140897932261146678) (lf 1007707) (lf 1007707)) (node (lf 3260675) (lf 8781280757807751200776) (lf 3260675) (lf 3260675))) (node (node (lf 270361) (lf 1080973872671359048) (lf 9076870049835984470086) (lf 270361)) (node (lf 1548473) (lf 7379481342685233922078) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 9372026973210245202010) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 9076870015751124008968) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370119) (lf 3408225) (lf 738668411193950222) (lf 110511187370119)) (node (lf 11879686285) (lf 8855337954478412857360) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125265038) (lf 9150512894450206359592) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 81370840047636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9346855575561) (lf 756694357796782104) (lf 8781596016378737475604) (lf 9346855575561)) (node (lf 11363464596172608667668) (lf 7822239225953552613400) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 47834326425623) (lf 9371927869829187059758) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578791611) (lf 130852689133610) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 10256777044239291965446) (lf 954857689941966892) (lf 9224317882944665042980) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 7822239228152575868956) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 8043744288718243676218) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 6124985639985762959368) (lf 3326217) (lf 3326217))) (node (node (lf 3020201989) (lf 981902377450422358) (lf 3020201989) (lf 3020201989)) (node (lf 1630279) (lf 9297978755151535980574) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 738678858701897736) (lf 1990891) (lf 1990891)) (node (lf 3440941) (lf 7748299120674179547148) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 747674506776330252) (lf 872488965)) (node (lf 100617059360903) (lf 6641512492847125954576) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039095304) (lf 8855364983772758523934) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129453998121) (lf 76968632786956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 3211639) (lf 9076689875064563744782) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 9297861658262689251352) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948553) (lf 9371873825534146887724) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 141303216979990) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14094074003) (lf 810737553593761820) (lf 1107976775717404694) (lf 14094074003)) (node (lf 135252682408119) (lf 9371873814539030609944) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777753) (lf 8043744285419708792884) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 1108000967859552338) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1286173) (lf 963869287243235380) (lf 9224317884044176670758) (lf 1286173)) (node (lf 8523341879) (lf 7896161312436369653788) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 9372081008709192351820) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 7748371176069194350600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3490121) (lf 8781596011980690964492) (lf 4765048839)) (node (lf 89464347826477860678582280) (lf 9371648630159615164432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1712333) (lf 9298239963929923944478) (lf 1712333) (lf 1712333)) (node (lf 69826572574767) (lf 88520215674894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707914) (lf 3375485) (lf 945837291111366676) (lf 918828892453707914)) (node (lf 3288719377) (lf 9297870665461944008728) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970954113170) (lf 8855256906177794457646) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 135805189939383) (lf 91262283989025) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981059645553156100) (lf 900809546275553310) (lf 1126015363751493654) (lf 10182981059645553156100)) (node (lf 12416639145) (lf 6641539521041959993372) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 7822347328837284118582) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 1126030756914511905) (lf 1056895) (lf 1056895))) (node (node (lf 6375596055) (lf 900822190994817082) (lf 135247849914410) (lf 6375596055)) (node (lf 516129) (lf 7379454321087469649950) (lf 516129) (lf 516129)) (node (lf 778321) (lf 9371909876321398472788) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 1107960283043020808) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 747675606019391502) (lf 40134926016521)) (node (lf 163830319906859) (lf 6715398548333900709904) (lf 163830319906859) (lf 163830319906859)) (node (lf 100949364644900102929432590) (lf 9297978760649094119464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 88520618328084) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113811198713999) (lf 756694357259911184) (lf 891794094777778196) (lf 113811198713999)) (node (lf 16174686353) (lf 6862972505321892069400) (lf 16174686353) (lf 16174686353)) (node (lf 1810645) (lf 8855364992568851546158) (lf 1810645) (lf 1810645)) (node (lf 69827377979483) (lf 1157562554328760358) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 17044108140551) (lf 918826693899681832) (lf 90166933143588) (lf 17044108140551)) (node (lf 137451705696443) (lf 8043555121041219354652) (lf 137451705696443) (lf 137451705696443)) (node (lf 122060556427474) (lf 9372062982216054931510) (lf 122060556427474) (lf 122060556427474)) (node (lf 3326211) (lf 639585915353808904) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 927853684363739212) (lf 1126015363751673938) (lf 1319065)) (node (lf 1515697) (lf 8043564129339985739806) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 9372063014101892137072) (lf 1810641) (lf 1810641)) (node (lf 3424553) (lf 639588114377064460) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 747675606287958030) (lf 110512261177481)) (node (lf 12684992653) (lf 9150512881256066826256) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 9371900844932887904296) (lf 5436465225) (lf 5436465225)) (node (lf 1990867) (lf 1107974028952256532) (lf 1990867) (lf 1990867))) (node (node (lf 82209907356971112272592904) (lf 819744752580083736) (lf 1125981278891212820) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 9150404799263056248856) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 9372080992216517935150) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501134010) (lf 141303753916458) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 9076870031144286797860) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 9297978754052024352796) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 9371927876426256826426) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 666607518621007880) (lf 3211535) (lf 3211535))) (node (node (lf 810742502202319010) (lf 1144031964036055126) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468220762757857351) (lf 7600896314765679738910) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 860197) (lf 88519813185544) (lf 860197) (lf 860197)) (node (lf 3457327) (lf 9224038646573628030988) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 891789696731267084) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 7822104113566684741648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 7896161313535881281566) (lf 14564270279) (lf 14564270279)) (node (lf 16846282987) (lf 945844441829752844) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743115) (lf 3408249) (lf 9076743918260092289038) (lf 95117487743115)) (node (lf 105015105872015) (lf 6420178589958019465240) (lf 105015105872015) (lf 105015105872015)) (node (lf 50033618231379) (lf 9371900847131911159852) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537923153974) (lf 141303753916438) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 927831143905607708) (lf 6979665942) (lf 46731190542357)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 9371927873127721943092) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 1157562557281550418) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6241361933) (lf 1144013272338382900) (lf 9076870032243798425638) (lf 6241361933)) (node (lf 12819325111) (lf 9298122869240100470812) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 9371909873022863589454) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 9224110701968642834440) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 1107962482066784268) (lf 11208351879)) (node (lf 92919941079177) (lf 6641539514444890226704) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679501) (lf 7600842277067709333544) (lf 1679501) (lf 1679501)) (node (lf 1648379043718479918) (lf 78068144414734) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 43432789811215) (lf 3473789) (lf 6125057704176870785044) (lf 43432789811215)) (node (lf 3288670225) (lf 7600815246673852039192) (lf 3288670225) (lf 3288670225)) (node (lf 1531274456747122770) (lf 8043618181331607306286) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9372058511608756486326) (lf 891803996489564198) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626131) (lf 963859941058854942) (lf 1108016358136594454) (lf 99516339626131)) (node (lf 12416622745) (lf 7526983236581629083676) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 9298113876334496874550) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 5460866824533992112136) (lf 2105599) (lf 2105599))) (node (node (lf 104464343359630) (lf 963872585778118714) (lf 1126035154961088554) (lf 104464343359630)) (node (lf 466977) (lf 9150341752166807830558) (lf 466977) (lf 466977)) (node (lf 761937) (lf 9372081013107238862932) (lf 761937) (lf 761937)) (node (lf 3440927) (lf 9224263824355973709832) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 78072305074190) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 7600878292670588829712) (lf 26941055131685) (lf 26941055131685)) (node (lf 131406606491847) (lf 8855274917277769089064) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762097385646) (lf 81366679298068) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198828687) (lf 837759150552727568) (lf 1107966880112787476) (lf 113811198828687)) (node (lf 20535787572) (lf 7895990173451506008088) (lf 20535787572) (lf 20535787572)) (node (lf 48934106587207) (lf 7896161322331974303790) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702428837122097210) (lf 115454224187425) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30238650327047) (lf 981877088682983464) (lf 7748524313849688014884) (lf 30238650327047)) (node (lf 16778772667) (lf 8855220867485170778140) (lf 16778772667) (lf 16778772667)) (node (lf 137453853434066) (lf 8043699252721969889338) (lf 137453853434066) (lf 137453853434066)) (node (lf 3482023) (lf 7305550239107557474312) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1144026466477916236) (lf 1126035154961088616) (lf 1351717)) (node (lf 2105521) (lf 7379508364282998194206) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 10805583914) (lf 2105561) (lf 2105561)) (node (lf 3162411) (lf 7748272099076415275020) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294115631238) (lf 3211631) (lf 8781397854696597929998) (lf 900812294115631238)) (node (lf 61026184060971) (lf 8043744265628499492880) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965261) (lf 9372026945722454507560) (lf 7583965261) (lf 7583965261)) (node (lf 16712098005) (lf 91270269943830) (lf 16712098005) (lf 16712098005))) (node (node (lf 79724190736521) (lf 927831143637172248) (lf 90162772344854) (lf 79724190736521)) (node (lf 1499191) (lf 8043618169236979400728) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8043618184630142189620) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 945864778902454305) (lf 2072701) (lf 2072701))) (node (node (lf 972865490711117960) (lf 954858789453594670) (lf 945847186716180518) (lf 972865490711117960)) (node (lf 12685058221) (lf 7822257242551085383708) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 9372062984415078187066) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 738665108095549448) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 1144034163059310682) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9150422816960100646942) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 1157555955245629448) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 891789696731103244) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 1138823) (lf 3391797) (lf 738667307521572876) (lf 1138823)) (node (lf 1324083581899038726) (lf 1144050655733727352) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 963883583378350214) (lf 7896107270340352737310) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121098345) (lf 666609719321985036) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3375473) (lf 78072305238030) (lf 1155085)) (node (lf 34637770743823) (lf 6346382606463792283672) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448525) (lf 7896017206044386557996) (lf 14027448525) (lf 14027448525)) (node (lf 16980287669) (lf 17247322134) (lf 16980287669) (lf 16980287669))) (node (node (lf 114908697043081) (lf 1116982327987077144) (lf 1107975676205760534) (lf 114908697043081)) (node (lf 7986405399) (lf 7896107267041817853976) (lf 7986405399) (lf 7986405399)) (node (lf 135804653068487) (lf 7896134304032744914996) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711438235534327868) (lf 1157555959406379078) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 6107160605) (lf 1135002774548742190) (lf 7748524314949199642662) (lf 6107160605)) (node (lf 16980091037) (lf 9371783744745506291740) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 8855401035659521736776) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 74773770190856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 1125976880844193804) (lf 2617319431)) (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 972891882211819656) (lf 8855401012569777553438) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 138554573144268) (lf 1071933685786066956) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 95118293082253) (lf 3539321) (lf 9076870019049658892302) (lf 95118293082253)) (node (lf 1071961176731410598) (lf 7526983234382605828120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 133605092925651) (lf 7896017207143898185774) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204444672215) (lf 90166933094433) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46731190509573) (lf 1144003926019784732) (lf 108858631045142) (lf 46731190509573)) (node (lf 3825639465) (lf 9298140881439586730008) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 9297996782744185028662) (lf 5973286937) (lf 5973286937)) (node (lf 140204310257855) (lf 135250735710312) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 846764701413179532) (lf 954863187500105782) (lf 1107994367903711274) (lf 846764701413179532)) (node (lf 12819292319) (lf 9371927859933582409756) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 9298239990318203011150) (lf 14967038111) (lf 14967038111)) (node (lf 3195163) (lf 8781397851398063046664) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 666610812995141646) (lf 13745036271621)) (node (lf 828759099802173604) (lf 7600770206279531741200) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535523106831) (lf 9297942731852075089960) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 945844441963970574) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590043142) (lf 3408255) (lf 9076536755975767752724) (lf 81605370723245044590043142)) (node (lf 11879702673) (lf 7822194189957278826520) (lf 11879702673) (lf 11879702673)) (node (lf 14564368595) (lf 8855337970971087274030) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445145505848) (lf 91270270484518) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136316053) (lf 1144003926154002462) (lf 7748380198661611896868) (lf 117110136316053)) (node (lf 1531963) (lf 8855148809891132719132) (lf 1531963) (lf 1531963)) (node (lf 8255135827) (lf 9371909859828724056118) (lf 8255135827) (lf 8255135827)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144016570873266234) (lf 1071965570348154950) (lf 1318945)) (node (lf 1564849) (lf 9297933719155262193694) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9372081014206750490710) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 1071931485487693832) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 738668407033200654) (lf 92918464454791)) (node (lf 11068316686594672508940) (lf 8043618164838932889616) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 999913480378695822) (lf 9371846801737359360040) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13577380161131920359472) (lf 1157533965818052628) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7600842271574581174406) (lf 1144003925214478352) (lf 9076689878363098628116) (lf 7600842271574581174406)) (node (lf 4094074917) (lf 7896017195049270280216) (lf 4094074917) (lf 4094074917)) (node (lf 65427317907539) (lf 9298122879135705120814) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067032763) (lf 8657895466) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10256777044239291973655) (lf 783720904101576748) (lf 945846088681275428) (lf 10256777044239291973655)) (node (lf 8389107771) (lf 9297969746852769595420) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 9371873833230728282170) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 9224011622776840503304) (lf 3211529) (lf 3211529))) (node (node (lf 3557105701) (lf 1144027565989544014) (lf 3557105701) (lf 3557105701)) (node (lf 1671368) (lf 8043600158137004769310) (lf 1671368) (lf 1671368)) (node (lf 1925351) (lf 725160912994074632) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 6124985642184786214924) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 8781388846397831544844) (lf 1335435)) (node (lf 96218610196615) (lf 6198790635077291409424) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 8043699237328807100446) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 738678858970333196) (lf 8121032745) (lf 8121032745))) (node (node (lf 42333143965709) (lf 3482023) (lf 7748524301755060109326) (lf 42333143965709)) (node (lf 61026049777679) (lf 7600761203478323494936) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 9297996777246626889772) (lf 14027432137) (lf 14027432137)) (node (lf 138554707181748) (lf 115457378631702) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 7674638256168252850312) (lf 756694358065217564) (lf 945847186716147734) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 8043708241229526974488) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068102) (lf 8043735278220454035508) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827243729007) (lf 1157562556476244038) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 155037179559964) (lf 918833290969448500) (lf 945847188192903206) (lf 155037179559964)) (node (lf 8523341883) (lf 7896134290838605381660) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 9372062992111659581512) (lf 6376054863) (lf 6376054863)) (node (lf 3162391) (lf 6125057697579801018376) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 9076689873965052117004) (lf 4764852231)) (node (lf 57727112241161) (lf 7822122127965194256400) (lf 57727112241161) (lf 57727112241161)) (node (lf 22146662478) (lf 9150566932148176764958) (lf 22146662478) (lf 22146662478)) (node (lf 138554572898476) (lf 1157562552583929868) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 774704907479523466) (lf 3277179) (lf 747678904554274836) (lf 774704907479523466)) (node (lf 1450033) (lf 8043492068447412797464) (lf 1450033) (lf 1450033)) (node (lf 981902380739747986) (lf 7600878309163263246382) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310421687) (lf 1107975676944629796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10182981046451145187332) (lf 810737553727979550) (lf 115455700910102) (lf 10182981046451145187332)) (node (lf 8120639529) (lf 6198817663272125448220) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 9298059833138968330294) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 141304022384744) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414157133615890572) (lf 1116992774085738550) (lf 1108000964973576234) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 6641584558137745408030) (lf 17114325151) (lf 17114325151)) (node (lf 9371950412022486253726) (lf 8043744303011894837332) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326235) (lf 945830694041763848) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40133852209157) (lf 3539279) (lf 8781316789903305113614) (lf 40133852209157)) (node (lf 828759099802157192) (lf 9297870661063897497616) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6375989263) (lf 7896026211044618059816) (lf 6375989263) (lf 6375989263)) (node (lf 131407411798191) (lf 1071945231530573838) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113809185431691) (lf 3539327) (lf 747678908983590932) (lf 113809185431691)) (node (lf 16174686381) (lf 9371720692151699734552) (lf 16174686381) (lf 16174686381)) (node (lf 14295916693) (lf 7822347324439237607470) (lf 14295916693) (lf 14295916693)) (node (lf 16711884985) (lf 1157555957258895398) (lf 16711884985) (lf 16711884985))) (node (node (lf 954862087250813074) (lf 819747502097350696) (lf 9224119724561060380708) (lf 954862087250813074)) (node (lf 1007675) (lf 7895963154052764991516) (lf 1007675) (lf 1007675)) (node (lf 138003542139091) (lf 9371927874227233570870) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 9076428662987640897544) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 1117002669690388552) (lf 9224480031222948347974) (lf 270353)) (node (lf 1548465) (lf 7600842271570151194654) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9298276025712291807322) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 9224443968341068857352) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111943) (lf 3440993) (lf 8781388847497343172622) (lf 110512261111943)) (node (lf 103915460010125) (lf 9298059812248247402512) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998018190) (lf 9298086847040151207976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731607728) (lf 141297177133076) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 26939175854089) (lf 774708756306296856) (lf 9224317874148572020756) (lf 26939175854089)) (node (lf 101716973625493) (lf 7896026202248525037592) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 9150666020136072118318) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578660539) (lf 141303216980010) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1253401) (lf 963864889196724268) (lf 1071946878650482724) (lf 1253401)) (node (lf 4094009373) (lf 7896026204447548293148) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 8855419042361449857082) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 666607514460258312) (lf 3244301) (lf 3244301))) (node (node (lf 3557072901) (lf 1080981569252753494) (lf 3557072901) (lf 3557072901)) (node (lf 47834058006599) (lf 9371765731446508404766) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 747672307484598280) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 666609717644263436) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 7748380185467472363532) (lf 1409359877)) (node (lf 127005875364007) (lf 6715299469142098378768) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 9150512888952648220702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 88520081621004) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887652997286160605188) (lf 3252619) (lf 9224263827654508593166) (lf 9887652997286160605188)) (node (lf 97318524477583) (lf 9371648634557661675544) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 7896161321232462676012) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 135247849332758) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1125991174495322134) (lf 1220629)) (node (lf 135252279746726) (lf 7896161310237346398232) (lf 135252279746726) (lf 135252279746726)) (node (lf 5973401685) (lf 9298122882434240004148) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889967) (lf 1157560358258262098) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1946329101) (lf 981883685752750132) (lf 1071947978162110502) (lf 1946329101)) (node (lf 4228243487) (lf 8043735265026314502172) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 7896161339924160348238) (lf 6375989279) (lf 6375989279)) (node (lf 3293463) (lf 738665112659066888) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 9076743917160580661260) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 6198817656675055681552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432077) (lf 9372026940224896368670) (lf 14027432077) (lf 14027432077)) (node (lf 62129856700463) (lf 141296773808142) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828892453732493) (lf 3391869) (lf 1071938082556788756) (lf 918828892453732493)) (node (lf 7583703087) (lf 9371657641756916432920) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 9150404811357684154414) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363734) (lf 91270269976614) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86321931657363) (lf 918823944785068062) (lf 130849266532374) (lf 86321931657363)) (node (lf 12416639129) (lf 6715326497336932417564) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 9298086854736732602422) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 1157562559160598638) (lf 1056893) (lf 1056893))) (node (node (lf 6375596047) (lf 918836589504331834) (lf 137447141605418) (lf 6375596047)) (node (lf 499745) (lf 7527028273677414498334) (lf 499745) (lf 499745)) (node (lf 1056863) (lf 9298140914424935563348) (lf 1056863) (lf 1056863)) (node (lf 3490077) (lf 1125974681820938248) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3293523) (lf 78068144324622) (lf 40134926082057)) (node (lf 163831125213227) (lf 7527055287578597376016) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405666967751) (lf 9371765736944066543656) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 738678859507204116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911371) (lf 783715955024183312) (lf 945837291111530516) (lf 96217938911371)) (node (lf 3959873589) (lf 7379481339386699038744) (lf 3959873589) (lf 3959873589)) (node (lf 14832803989) (lf 9150512897748741242926) (lf 14832803989) (lf 14832803989)) (node (lf 69827377979451) (lf 108856349114401) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 927833893154439208) (lf 1071946878649974820) (lf 30238650343447)) (node (lf 137451705696443) (lf 7600842270470639566876) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051474) (lf 9372080996614564446262) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3350935) (lf 6051171642093026263048) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 963882481382768716) (lf 9076870056433054236754) (lf 1319057)) (node (lf 1515681) (lf 9297942726354516951070) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 9372081028500401651824) (lf 2105565) (lf 2105565)) (node (lf 3457321) (lf 6051171644292049518604) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 7305658328797149446158) (lf 110512261243017)) (node (lf 846773498580074636) (lf 9298086833846011674640) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 8855401018067335692328) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 1125988427461771284) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 837759151089598488) (lf 9076870022348193775636) (lf 82209907429036952849072140)) (node (lf 12685058197) (lf 9297978751853001097240) (lf 12685058197) (lf 12685058197)) (node (lf 103366625961301253300994070) (lf 7379517383576880857140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372081034554964132026) (lf 137447141097505) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 84628054252200188107194376) (lf 837765199141748782) (lf 9224443983734231646244) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 9371765730346996776988) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9298239979323086733370) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 8781316786604770230280) (lf 3244303) (lf 3244303))) (node (node (lf 94569275629730) (lf 1080983768276009050) (lf 94569275629730) (lf 94569275629730)) (node (lf 1468216364308684806) (lf 7822257243650597011486) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 23891607588) (lf 74773770280968) (lf 23891607588) (lf 23891607588)) (node (lf 3506479) (lf 738667307118805004) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 2483200005) (lf 3506497) (lf 945832893065019404) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7895891089861657165840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512009) (lf 8043735266125826129950) (lf 13490512009) (lf 13490512009)) (node (lf 16980517069) (lf 1157540562351046668) (lf 16980517069) (lf 16980517069))) (node (node (lf 112709673787531) (lf 3424633) (lf 9224317870850037137422) (lf 112709673787531)) (node (lf 131404458746023) (lf 6641539518842936737816) (lf 131404458746023) (lf 131404458746023)) (node (lf 185823237144659) (lf 9298122878036193493036) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684412239320891446) (lf 747687708901818404) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 29138736029701) (lf 954852741669879836) (lf 130849266024470) (lf 29138736029701)) (node (lf 3825655861) (lf 8043744270026546003992) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 9372026952319524274228) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 130849266532385) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6241624093) (lf 837769597188259894) (lf 9224443984833743274022) (lf 6241624093)) (node (lf 12819325103) (lf 9371909845535072895004) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 8855419053356566134862) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 747672307753074696) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 1125976880844701708) (lf 13355835527)) (node (lf 101716168335497) (lf 6715326490739862650896) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738445) (lf 7822203205952626606120) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740299874350) (lf 88520215838734) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 43433863553039) (lf 3506557) (lf 738671705568083988) (lf 43433863553039)) (node (lf 7583703081) (lf 7895963151853741735960) (lf 7583703081) (lf 7583703081)) (node (lf 12544200349672429731860) (lf 8855274920576303972398) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2039929) (lf 1157533967026012198) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 981874339568369694) (lf 1126030756914511894) (lf 117108525670547)) (node (lf 16711622837) (lf 7600770212876601507868) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 9371900852629469298742) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 630578716099051528) (lf 2105597) (lf 2105597))) (node (node (lf 122056529404046) (lf 981886984287633466) (lf 945864780378947654) (lf 122056529404046)) (node (lf 401441) (lf 9297915704756752678942) (lf 401441) (lf 401441)) (node (lf 761889) (lf 9298140915524447191126) (lf 761889) (lf 761889)) (node (lf 3473695) (lf 945830695518486536) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 1071934784021905422) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 7822239221555506102288) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439662223) (lf 9150422822457658785832) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372022478413690945710) (lf 88520618491924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6420178585566483398790) (lf 900809545336029200) (lf 1125981278890704916) (lf 6420178585566483398790)) (node (lf 20535787574) (lf 8043564126041450856472) (lf 20535787574) (lf 20535787574)) (node (lf 48934106587159) (lf 8043735274921919152174) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936633724986) (lf 115459526115370) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 47830836371463) (lf 1080956280485314600) (lf 891802893152731172) (lf 47830836371463)) (node (lf 1548349) (lf 9297942725255005323292) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9371864826031473524794) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 7748272096877392019464) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 963883580894396494) (lf 9224480053213180903534) (lf 29140078370853)) (node (lf 2105505) (lf 6863008537417445982238) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 17247830049) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 639588119879991308) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652502150) (lf 3244399) (lf 9076545759876487626766) (lf 900812294652502150)) (node (lf 26941189316623) (lf 9298122862643030704144) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 9372062974519473537064) (lf 5436448785) (lf 5436448785)) (node (lf 16309199029) (lf 91268122460182) (lf 16309199029) (lf 16309199029))) (node (node (lf 114908697059469) (lf 954852741401444376) (lf 891802890870751254) (lf 114908697059469)) (node (lf 3825655847) (lf 8855274908481676066840) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415303) (lf 9297996781644673400884) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711438235534573660) (lf 945864784204152902) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 972878685320454292) (lf 963865988708352046) (lf 91266444771366) (lf 972878685320454292)) (node (lf 12685058205) (lf 8043618171436002656284) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 8855365006862502707272) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 747672307484508168) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 9297996769550045495326) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 1157562552315494408) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 1071933684510277644) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 1204359) (lf 3424565) (lf 7305649320498383061004) (lf 1204359)) (node (lf 1324087979945549830) (lf 1144052854756982908) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1035941177416278150) (lf 9150485867354883948574) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584161865) (lf 1157506477490077708) (lf 7584161865) (lf 7584161865))) (node (node (lf 15944059559941) (lf 3408241) (lf 1071934784022069262) (lf 15944059559941)) (node (lf 61027123585067) (lf 6420169582758764707864) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448521) (lf 8043591158634331406380) (lf 14027448521) (lf 14027448521)) (node (lf 138555110080724) (lf 108862456250390) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 114910844559497) (lf 1134996726496591896) (lf 1125990074983677974) (lf 114910844559497)) (node (lf 65425170161687) (lf 9298059816646293913624) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571270) (lf 9298086853637220974644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 1107994370789785670) (lf 2072827) (lf 2072827))) (node (node (lf 6107389981) (lf 1144009973803499566) (lf 891803992664358950) (lf 6107389981)) (node (lf 1564735) (lf 7896107269240841109532) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 9298122893429356281928) (lf 6376087631) (lf 6376087631)) (node (lf 3195157) (lf 1071931485487022088) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 7748524300655548481548) (lf 4764803079)) (node (lf 22542605918217) (lf 6862891436130552741904) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107553869) (lf 9298122870339612098590) (lf 6107553869) (lf 6107553869)) (node (lf 138554573144236) (lf 1157555955514064908) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 112710479126669) (lf 3187075) (lf 9224443971639603740686) (lf 112710479126669)) (node (lf 1071953480082833550) (lf 7600770210677578252312) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 133605361361107) (lf 8043591159733843034158) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204444672183) (lf 90170758856740) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801187861) (lf 756694358199435294) (lf 1071965570347876374) (lf 46732801187861)) (node (lf 3825639449) (lf 9371927857734559154200) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 9371783759039157452854) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106334) (lf 135248588226664) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990879889489035404) (lf 963870386754863158) (lf 1126008766681628714) (lf 990879889489035404)) (node (lf 17114325175) (lf 9372026939125384740892) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 9372026966613175435342) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 9076545756577952743432) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541129293829) (lf 3408207) (lf 7305577264003856629774) (lf 22541129293829)) (node (lf 792726454291169416) (lf 7822131135164449013776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 9371729708147047514152) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 78072305164302) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593105864873598982) (lf 3441023) (lf 9224110708565712601108) (lf 9961593105864873598982)) (node (lf 16174686383) (lf 7895981166252251250712) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 9150485876150976970798) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070709319761976) (lf 141298385092646) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 117110136348821) (lf 774711505823563816) (lf 747687705076613156) (lf 117110136348821)) (node (lf 4094124075) (lf 9150296715071022415900) (lf 4094124075) (lf 4094124075)) (node (lf 745555) (lf 8855419040162426601526) (lf 745555) (lf 745555)) (node (lf 3219847) (lf 7748263089678137262088) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 927851485340483656) (lf 1107994367903989830) (lf 270367)) (node (lf 1564833) (lf 6715398556030482104350) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9150666044325327929434) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 1107960283043528712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 7305649321597894688782) (lf 110510650499207)) (node (lf 11068316686594672459788) (lf 7600959357463881646096) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1071971074416623758) (lf 7822347321140702724136) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194321) (lf 945844442366623764) (lf 16175194321) (lf 16175194321))) (node (node (lf 7600842271574514024582) (lf 734172511369134104) (lf 9224263830953043476500) (lf 7600842271574514024582)) (node (lf 4094074901) (lf 9297969744653746339864) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470487) (lf 9371909855430677545006) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578857179) (lf 17247830058) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10256777044238889312262) (lf 819749701120606252) (lf 8781596025174830497828) (lf 10256777044238889312262)) (node (lf 4094074925) (lf 6863008536317934354460) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 8043735281518988918842) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 666607513118081032) (lf 3227913) (lf 3227913))) (node (node (lf 2751766533) (lf 963886879429279828) (lf 2751766533) (lf 2751766533)) (node (lf 1736904) (lf 8855256897381701435422) (lf 1736904) (lf 1736904)) (node (lf 1990887) (lf 88519813021704) (lf 1990887) (lf 1990887)) (node (lf 3375405) (lf 666609713483513868) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 9076536751577721241612) (lf 1335443)) (node (lf 100616656707719) (lf 6346364587667236257808) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 7822347315643144585246) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1157515273583230988) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3506545) (lf 891790798524825614) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 7895909108658213191704) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948557) (lf 9298059827641410191404) (lf 16174948557) (lf 16174948557)) (node (lf 138555109834932) (lf 17247830038) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 7674638256168252833928) (lf 774708756574732316) (lf 91266444738582) (lf 7674638256168252833928)) (node (lf 104465954168998) (lf 8855364980474223640600) (lf 104465954168998) (lf 104465954168998)) (node (lf 1108007568621101254) (lf 9298113875234985246772) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 115457138711704186634616894) (lf 141301337882706) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 155037179789340) (lf 927840490224205876) (lf 8781596026274342125606) (lf 155037179789340)) (node (lf 4228309039) (lf 9298086840443081441308) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9372081006510169096264) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 738665108498317320) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 9224263826554996965388) (lf 2617434119)) (node (lf 57727112224777) (lf 7895909104260166680592) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9298140884738121613342) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 725160913396727822) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379338) (lf 3309947) (lf 81366679207956) (lf 918820095555379338)) (node (lf 3288719405) (lf 8855148807692109463576) (lf 3288719405) (lf 3288719405)) (node (lf 1089988771796639890) (lf 7822239238048180518958) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805995245751) (lf 1125990077601628196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645553180693) (lf 819744752982736926) (lf 1071972167417741334) (lf 10182981059645553180693)) (node (lf 8120639513) (lf 6346391615862070296604) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 9371846809433940754486) (lf 14564384921) (lf 14564384921)) (node (lf 9445881518900173848766) (lf 1108016361022341230) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302559) (lf 1135007172595253302) (lf 1126015363751493674) (lf 1302559)) (node (lf 9371806279240076607646) (lf 6715371534432717832222) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778333) (lf 8855401042256591503444) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 74773770354696) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 9076464695083194810382) (lf 22541666230281)) (node (lf 32438747504683) (lf 6715371526736136437776) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731087) (lf 8855256902879259574312) (lf 7449731087) (lf 7449731087)) (node (lf 131407143362735) (lf 1157555955648282638) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96217938927759) (lf 734170311808974864) (lf 9076545763175022510100) (lf 96217938927759)) (node (lf 11879653521) (lf 6641611576436974796824) (lf 11879653521) (lf 11879653521)) (node (lf 1777877) (lf 7896134300734210031662) (lf 1777877) (lf 1777877)) (node (lf 1153058410315055288) (lf 1107976778603741222) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954862087519248530) (lf 837761900606865448) (lf 891802890870800420) (lf 954862087519248530)) (node (lf 8254873643) (lf 9371702679952213475356) (lf 8254873643) (lf 8254873643)) (node (lf 138003676356819) (lf 9150666024534118629430) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293443) (lf 9224002615577585745928) (lf 3293443) (lf 3293443))) (node (node (lf 1319071) (lf 1135017068199903304) (lf 1071972167417921618) (lf 1319071)) (node (lf 1548449) (lf 7822203200455068467230) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 9372063002007264231514) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 9224479997138087886856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 9076536752677232869390) (lf 92919001391241)) (node (lf 12684992677) (lf 7600977371862391160848) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 9371873823335123632168) (lf 1712209) (lf 1712209)) (node (lf 2023667) (lf 1071945231933227028) (lf 2023667) (lf 2023667))) (node (node (lf 44531361898505) (lf 783715955561054232) (lf 1071938082557460500) (lf 44531361898505)) (node (lf 12416622757) (lf 8043600154838469885976) (lf 12416622757) (lf 12416622757)) (node (lf 65427317907527) (lf 9372026949020989390894) (lf 65427317907527) (lf 65427317907527)) (node (lf 138004481663163) (lf 135247849406497) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 13745439023113) (lf 1144008874291871788) (lf 1107975676206317604) (lf 13745439023113)) (node (lf 8389107757) (lf 8043600157037493141532) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9150566947541339553850) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))) (node (node (lf 10773132750418941878276) (lf 1117010366271782998) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 43435608825863) (lf 7379535385880762466334) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990819) (lf 747686057956655112) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 8781316788803793485836) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 9076545758776975998988) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 6862873421732043227152) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532535098593320968) (lf 9298086841542593069086) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1958123) (lf 141296639754252) (lf 1958123) (lf 1958123))) (node (node (lf 9887797112474236461060) (lf 3309943) (lf 945833994053369870) (lf 9887797112474236461060)) (node (lf 131403519221927) (lf 6198817661073102192664) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 8043735273822407524396) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 135250735710230) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15944596496389) (lf 837759151358033948) (lf 108856349114390) (lf 15944596496389)) (node (lf 1107989974287311014) (lf 8043735262827291246616) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 9371909858729212428340) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889951) (lf 1126015363751493665) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 4093878293) (lf 1080962877555081268) (lf 1107976775717945382) (lf 4093878293)) (node (lf 8523341871) (lf 9371900838335818137628) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 8855401038958056620110) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 8781388844198808289288) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 9224317869750525509644) (lf 11208302727)) (node (lf 97318121824421) (lf 6346391609265000529936) (lf 97318121824421) (lf 97318121824421)) (node (lf 1810637) (lf 9372080983420424912926) (lf 1810637) (lf 1810637)) (node (lf 69826438094895) (lf 738668412871671822) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 3416479) (lf 1107966880112623636) (lf 1171471)) (node (lf 3288703017) (lf 6420223625954293252120) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369429) (lf 9297978763947629002798) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372063017957968363702) (lf 141298384584742) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99516071190675) (lf 927831144039825438) (lf 135247849914390) (lf 99516071190675)) (node (lf 16711622839) (lf 6862900449926877265948) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 9371873831031705026614) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 1157562559697469558) (lf 1056889) (lf 1056889))) (node (node (lf 6375858207) (lf 927843788759089210) (lf 1108016358136594474) (lf 6375858207)) (node (lf 1056829) (lf 7822176178857304195102) (lf 1056829) (lf 1056829)) (node (lf 778273) (lf 9371927890719907987540) (lf 778273) (lf 778273)) (node (lf 3359007) (lf 7748524298456525225992) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 891790796242731022) (lf 79790579942186610048679940)) (node (lf 163831125229611) (lf 7600842263873569800208) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912858267791) (lf 7379535391378320605224) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 1157515274120101908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113810124955787) (lf 810737552788455440) (lf 81370840121364) (lf 113810124955787)) (node (lf 168229171806260) (lf 7600842268271616311320) (lf 168229171806260) (lf 168229171806260)) (node (lf 1745045) (lf 9298086850338686091310) (lf 1745045) (lf 1745045)) (node (lf 68727731871803) (lf 108862456250410) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 954855490918711336) (lf 1107975676205809700) (lf 47830836387863)) (node (lf 137451705696443) (lf 7822203199355556839452) (lf 137451705696443) (lf 137451705696443)) (node (lf 137453853442267) (lf 8043681238323460374586) (lf 137453853442267) (lf 137453853442267)) (node (lf 3416479) (lf 6124958618387998687240) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 981896879892283468) (lf 9224444009022999085138) (lf 1351843)) (node (lf 2105529) (lf 9371729702649489375262) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 9372081032898448162936) (lf 1810593) (lf 1810593)) (node (lf 3506473) (lf 639588115719241740) (lf 3506473) (lf 3506473)))) (node (node (node (lf 756688309946753158) (lf 3424613) (lf 7748380186566983991310) (lf 756688309946753158)) (node (lf 1433647) (lf 9371873810140984098832) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 9298122875837170237480) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 1157562553120800788) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 900809545872900120) (lf 9224480003735157653524) (lf 82209907429036952849072136)) (node (lf 12148056213) (lf 9371765728147973521432) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151126) (lf 7600878312461798129716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 137449758998570) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307280490633) (lf 918829992434565166) (lf 9224480012531250675748) (lf 119307280490633)) (node (lf 12685107357) (lf 7379535384781250838556) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 9372026955618059157562) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 9076464691784659927048) (lf 3293455) (lf 3293455))) (node (node (lf 98967322140834) (lf 1117012565295038554) (lf 98967322140834) (lf 98967322140834)) (node (lf 1468220762355195910) (lf 8043618172535514284062) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577847527) (lf 88519813693448) (lf 16577847527) (lf 16577847527)) (node (lf 3522863) (lf 747674506507763724) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1105927) (lf 3522881) (lf 76972793610252) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8043465042451602014224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 8855392005370522796062) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980517037) (lf 88520082128908) (lf 16980517037) (lf 16980517037))) (node (node (lf 95118293049483) (lf 3449251) (lf 1071934784022577166) (lf 95118293049483)) (node (lf 131403384938639) (lf 6715326495137909162008) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823505580115) (lf 9298140892434703007788) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537855774774) (lf 90162772344865) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46730922074117) (lf 963859940924637212) (lf 135247849406486) (lf 46730922074117)) (node (lf 3825655849) (lf 8855401009271242670104) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 9372080995515052818484) (lf 8120901717) (lf 8120901717)) (node (lf 140204578693311) (lf 130852689133672) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 85837127663781805736230924) (lf 900819991971561526) (lf 945864778902454314) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 8855419025868775440412) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 9298140911126400680014) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 7305658325498614562824) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 9224443970540092112908) (lf 13356032135)) (node (lf 97318121808009) (lf 6862900443329807499280) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 8043564134837543878696) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 891790796242821134) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43432789794823) (lf 3539325) (lf 7305649324896429572116) (lf 43432789794823)) (node (lf 7583703057) (lf 9297915701458217795608) (lf 7583703057) (lf 7583703057)) (node (lf 12544200349672429731860) (lf 9150422825756193669166) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440295481) (lf 945847192018108454) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 117110136283283) (lf 1080953531370700830) (lf 1126035154961088534) (lf 117110136283283)) (node (lf 12416524441) (lf 7822131141761518780444) (lf 12416524441) (lf 12416524441)) (node (lf 761947) (lf 8855401025763917086774) (lf 761947) (lf 761947)) (node (lf 2105593) (lf 6051162634893771505672) (lf 2105593) (lf 2105593))) (node (node (lf 122058542678175) (lf 1080966176089964602) (lf 8781596043866528170054) (lf 122058542678175)) (node (lf 96718788214909369626001440) (lf 6862963501421172195358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 9150666042126304673878) (lf 729169) (lf 729169)) (node (lf 3490079) (lf 8781596009781667708936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209030) (lf 3490133) (lf 1107963581577740302) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 7896026197850478526480) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 7600959370658021179432) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 81372517842964) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 927831143100301328) (lf 7748524305053594992660) (lf 7600770206283894702214)) (node (lf 1482805) (lf 8855220865286147522584) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 9298113871936450363438) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204713140443) (lf 141301337702442) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 47832447049751) (lf 1116985077504344104) (lf 8781541981979301953572) (lf 47832447049751)) (node (lf 4094124085) (lf 9371729701549977747484) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 8043708259921224646714) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 639585920856735752) (lf 3547567) (lf 3547567))) (node (node (lf 24741763391493) (lf 981897979403911246) (lf 24741763391493) (lf 24741763391493)) (node (lf 9445588753034933305504) (lf 7600878300367170224158) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 725156514947497992) (lf 2105553) (lf 2105553)) (node (lf 3244331) (lf 8781289767206029213708) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 9224119712466432475150) (lf 900812294652559497)) (node (lf 34637770743847) (lf 9372026932528314974224) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965257) (lf 9372080988917983051816) (lf 7583965257) (lf 7583965257)) (node (lf 16980582613) (lf 141298384551958) (lf 16980582613) (lf 16980582613))) (node (node (lf 97316511015049) (lf 963859940656201752) (lf 945846087204503574) (lf 97316511015049)) (node (lf 4228309031) (lf 9297996766251510611992) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 7896107282434980642868) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711438235534573628) (lf 141300532576326) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 972878685320454280) (lf 981880387217866798) (lf 1071947978161602598) (lf 972878685320454280)) (node (lf 16980091061) (lf 8855274910680699322396) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 9150512912042392404040) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 74769609441288) (lf 3457297) (lf 3457297))) (node (node (lf 30239321546759) (lf 1135039058432458864) (lf 30239321546759) (lf 30239321546759)) (node (lf 113812943986823) (lf 9371783745845017919518) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 639588115115261964) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 1107962482066112524) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p36032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bac54c836d25e24bcc7038fe31c063f9411b837f07bd4bce70b837305e24bdc5504e17a592385c97992f507be08dc97bc34920094bd61a48e14a5e70d248094e178692385a978c14903f23f8a707c2c906f607c47078e0d07bd4bae58681491fce0d245f74b0d85920dec0f882748f63064c9588b0d0a2614d429c853b0a5e2f046028c03180e0db42b58737033e1ebc3d887570eb221ac42e84dd0979129e25380e90326002c94c52cb82f24ac496581370a720da45ed4eaf9d5e3ac41ef52e983a64ac42ed83dea59f07c412652cb83a605e49588137027214e429d8bdb1806301c194856b257b067c17587b12523227c4034e618cea17c2586c1d325d205e2373c0b7039e2c340dd44a78362011402380b725d64b2c2f78793032606c40248045008e03b40e680e9016e005400980170086398496a8b0d152e2a8c97886e7094e02d4056800525c619bc3388673030e4af2373c3c1217a0be41a48a9d0dc62a82253c1f1153a1b8c5508187259e2ab437383e9094e15cc33885588dcf17bc051848d0aea004401f820f041a10941d785c90dce155a371c36907820e1c1ac839b0dc62a7c559831d25212c369698187161939860c992dd25aa2a5c9788e6125be431c33a8313218a0c1454f4e6197de0b24730826d069242f2978c14b0cfa052296ad2b10a6a4b52965c1b1008a011c05b92cb25d70f0c1e592dd06a24b4496c8a9706720ccc54e92e785aa2a7a96cc33b067e0cd45d682d5175d4b2e9738793032606c40248045008e03a405b8015002e010c96c90bd21764b841a481d925d602d4056800525c64b749658aa315420f841b983790d194bae05b8bef078a4baa96cc19300864bb40c992b10a6a4b640a752ef8c0217c2976c4d702954bae969824d152d4ba60e992b10bb614d429c814f17660dec16483de97df4b74964837517dd4b9e138819301d24a12972c19f0f621ed43ac875d10ba22f426187010a3e2acc3408ab0a5c70f1497081b1016e4b4c54b8aa3154212341cd839d179602f4553824b043e18042fd8466a5bf4b840eb92dd25be0d8c9678a99152e08dc73081f906ff0dfc559857125054b860e98178a5bf4b740eb92cb079e05e4550837303f12c361e380b7037a0ea42e4859f0b524ac456e80bd16194b760e781baa5b718642f852d9828a4b5e95892d58a720f9a969c3c7016e06f41cf83a90b9216a49588af9017a2b4a964c351259206ec5f7caa102fe2fba968cbb1067e2a82967c349219139861a48e60a59b17ec14e871d0cb94b2e1a892c9037605e455052c9839e074c55052c7839e074c54b52c58e3a1952961ceb51d6e0f7a960c39b06a14afe0eb82ed047207da5e5cbcb02fe2a6a95ec00121ee43b4276816325771284927d24f0f1d4ae63d492b790fe1f8295ac42f0855398672e8e6107bd4ace214920f04a905fe0e9853902fd4ac60e9817ea55f127c956c42b255720e442852a990ce22ba953c5f90be14a961b89290a5471f24389c8950ee9139e399858f0e25137627384dd0b894a862fb85f0a53f208c3a3883708514a7638a85f70d754a6e28184b2a53310ec057528982224a2294bc5f922d94a5639985930e254a4e3998712a5231cd42b883bf033e205c947c8b70f5d4a361df888b111a206a3c9c1b1008a011c00083010f254a2e13881f8a513132c258474d83221ea43a6883b08594a1e42888ab912a22aa942c43b01691e4e0b087930e9a1f2c10348639186218a422c8c310894a0e0cf87b30eb61fb41335281a4361f7293fc2f703f149f61df88170eae1fa4133527b8bee1ae293cc4d7029d49de43f879298bb1d0439e873b1b5618cc6d24c5b8bbe0f741ed80a90215315e3a0873f18ba315c3078c5aa4eb219c41452738502095a938c6970c2a0fda937c42507cd49b600c926ba48a000c90f87a69b7f004401a824a8fcb1d0439f8dbe8eab1d543f252698fc6499e001874f8ea21d3a932c42d24c7483c12b5203a4060fd2930c7550f9d497e3e783f924bb1d54415477391521dca916d22d0411496e25a83e8a4b30fd420683e49a9f1d0439f86130c2a353a92bd25107f136fe30986151b7d495627483f924a71284928c823249f22a44274839912a20e291dc73d0e76186491d924d8ce21bc2925c30305b9492613a8626a48f214424f4785914e1e12922c195031d490e3028d50a4830c0c2749234a47f0b6c919849e90ab219c42a523d90fe214a91dd2130baa17342a952398066081a91bc28304a548d625082dd246721544338800a46300ac1468208a45f22a43fd44a989520042099c195003204ca909c679242548b63e387470ff60b72915c3011d3548a608892288f87229c3e152298996053a913c73f0e7a1334343522590fe1ffa911c42b2443000c41c921f912a1d2290ec0fb006a0204070521ba3d6081290cc7e3242f1d4441e842aa42b1a6467852138e7e1cf48fe520b8102482a908d20d0859483e3f1920d90ce20f2905c03d002148262249207885a48161fc9203a3ea20da900c73f0e76140c35a51ff86920b728fec4c90d0d47ee0408035002147e60408010a3ef1f8c12b51f59152208a3efc8950fbd47ce01780331d1147c614191e723df08248f6c7dd23d722a43e351e99d260a0c74251e78506095a8f2c3f7081a0f9a8f1c449085947860ec82a2a3bf11fc15e86130cc5) (ReplayFast.packedGroup 6 0x3bc0768047009204fc0bc81bb15060a141be81d115462a5c47480b70276051c55486e715321fac1ef82c3179602f45538acf0fde2a942bf8ae303551fbe2b387ee95c7121c050801107fe1094568c5c908c901061ff8040959f010c0228049008e2a5c541837d002e004c0a386e715320d8496447eb8e7a1cfc5598ab10ad20dbc28f84c304ce217444f87ea8dcf383c05583e8850b010c00b8013002a073407780ed008e011402481b1027e05e40dd8a9711d22a0c54e82850dce2b3c0e881a907be15fc2c082c9154a2acc54c836b10851b9e0d880450086005c0098015039a03bc0768047009204fc0bc81bb152e23a454186e7159f0f341c08abb83f20932421c56d0fdf099c21887ef10e6210a373c1cd01da01140d8813f0086005c009801501de011c024817903762a741428a8303a22a8c54b83df05920b441618a99155e2f2c1b38739017a2a9c55d86e7035615742c08ab304ce1c143f6888d11751b9e0e881a10dcd2aee39c83670026005c00085830b36169c2d08aad156a2aac1cb8633157605843c787470f4a062c12786d904c61c443c987e695770c7434c83bf25262ade40a879391862302373c487153a178c289852b0a6e14c45558ab1029a2aa4194811104da157c2a98aac850b005400b80010e621cec39e873f156a2acc558836b06520bac4028757102e0efc1c68393031605843d281f391521e3a0ddc043002e004c00a81cd01de03b40238045009206c409f8179016e073c0dd81bd074a0ea496983c10b8e17242e585a903e606a40d5879305aa0a1456786e7156e02f455d4acf95aa02f458146e7878a010c373824c900f151c8b546e7828e04ec02186e701420fa23c9cad1017a2ba2373c1d70022129e125803f08490a1656780bd15c507ce54380bd151905e605b81d302f24ac428985c90ba2176c29a85390a7614bc0de8bb3180a300c6038b390e6e05045ed832903e609b42b38569180230241c283df03560e1c0558bc106ce0bac1df8805116e205a136c7370986216c3ab886b1136171427886c283e70b241618bc117960d9c1758805100e1d5c3ac88170fd60efc1428262827f06c40228047016e07cc368813f07860f2c96e826d152e0ce41998a9d153e0b541aa92d084db0f2c1e1833f25b20d545d8413f83e61e4c0d88049008a011c07681cd016e0054009801700861b9c96a8a97154609b409f8e071fc638147018fe5046e129c1ef8bef153a07c454c836d25e64a0a5f7c38706d22fbc554856b033e1ebc3ab8817077e0c741948a9f15620c3470bc5370d9d2fbe1b483870a620f84552856f033e1ebc3ab8817077e0c741948a9f15620c3436744a791d2129c94281f8894f0dd4550834f1fcd04fe00a8013002e010c25383c5049a2fbc0c981f1153204fc9764bef83264baa253c013002e010c25392851c2d129e0c98013002e010c0a48151022212d42539009069a15243d8c49f03221e9e42886e3912a1e9a253d2f5069a2fba136c043008a1b9c0d88049002e004c00a80ef008e07cc96a8a970f2603b413683c50dc6093407481cd03621b9c96a8a971546129c474819303e202d40568a9907c200141b68aa90ad6067c3d9875b0fda098c1a792e28dc7010c0228047152e0f14126804511d24a2a253c3c5094e09340c981f1015a2a64005836d25ca052a253c193094d09b602180450dce01240238a97032603b40e680e9016e0054009801704da1ec487a86e306e62a841a790bca1eb43d4942c37306fd43d63688193250a052c1f48111087243d2942c4cb09aa43d61ab85591542061c55647b195462a5c0c981f1016a02b400592df07c2052a136c04500922a8c0238a9701d2005400b804304da129c37183cd04991b8e72a8e5707be0b2494244a78292054400583e1015d09b647486d103f209b41ab837f869a2a820f9c793032606c40248045008e03b407781cd016e005400980170086129c1bf83c325ba43d40f98a9715460ce454e83690dc608e49788fe28dc72a741b4819325e23f920f9c00f000e0f4c1e5833b067e0cd45d787b103e6400c371821ca1eb064c87a8a97067205247f182391fc943d61ea83d30796064c19d833f124e2ecc5d6853906d205ec0a787b117560f8487a8bb48f6307dc13a46e3860a17fc807437f894e1e4c0d88049008a011c07680ef039a0054009801700861b9c1bf83c50f624b2c54b8aa30dc62a6497b836d027e3fcc97e9282827f0db409f9283955215ac94146e3961a06c49658aa3153a1b8c54e836903264bc60a892e587c22a942b7819f0f661d6c42084308f63010c00b8013002a073407680450092129c373819303624b544748aa30f622a64978836d25f23fcc70292fd155215ac97252fd87c21a1497dc6190c554be60c9814b15324bce1b683e1154a43d62b792828f63011402186e70362011c00b8013002a129c96a8a9703261ec40f892ed1fc51ec602180450dce06c400b8013002a073407780470092129c076879306fe4b540c98149153a1b8e7f98fe5036223a47f383490c322a841cd839d0dc62a7c5e585f1060a0a242ff85fb21e90dfe0d880b70f624b2c54b92f315320db470b83cd06fe4bde12692f5801e07e2979d2cb016e383c54e83691c2e0e0c55987350ae2067c3da875d117a1c02975c4d702a14b2e0e992ca8f63064c3d888e9152e)) (q (ReplayFast.packedGroup 6 0x315415e86110cc94a162f5873f0e7a1a22693c73b07920f441a98d270e7e354c3a08d511a5e183c773834b1e594a0e2f5873f0e7a1a242f5873f0e7a1a1c30c873b0baa17341e883c9028e2dd41ab85571a4e061c6a6525d84e2196e21d862c8cb3196c2f28658a45f176c1ee83d702f9478678684491e6943d61a592349caf1d0439e86170c49383e25088538006214c43f874a9c0f17dc32948a78bf2102a3b1c8a70ec51f3e3e7925d07ed301e2a2849e980b1cec2d385e2980715dc0d54c01871e0c741df4bef877e1b145efc0ef103103b6076819e97b72f7c05e8bc6979717342324bc1879217340e04bbb8a520f9a5dac5c51782130a5d8c5c517621c3a5d9c5c525262ec63c98868975b0df40e8857b1757051c0d447e783a215dc3f34b0386ee2b8e0e881a8957707441bb839b07bd05e61d18178956f12f42a94a9d87a60f0c8f04805817a02ec54d47ef8ce217c23f5c82307ed1f9e2cd85e28f1f15cc2ba83e88ec3395c72a83de8e8f2a9c05c8ad68dcf205c1df455d82be2ba225ec4ad095e19e42ab446b8a6a0f9a1ffcab7077d0ede0eb81d904850ebe33786b6837b073c0de430787fe0042147c301219d0a1633a86b484db0d2c16e417b8ebe21d20bcc20b061d04fe917878e81df1d6444e40ed8b8a1ebc45b886a80830124022804701da03bc0e680b7002a00040d8813f00820f0c1e583d525ba05ec5418a9706720ccc1a08a9d153e2ac439b82d503161e943a3878f02c605e40d4855d0aee15ec5568aa90377161425e4179839a03bc0768047008a01240d8813f008202dc1e192dd02f62a5c1a08ab10002005c00a8339153a0ccc54f82d503161e943a3878f02c6146418d8179039a03bc0768047008a01240d8813f008202dc1e192dd02f62a5c1a08ab106722a745518a8307aa0f2c18d8015008600041b3836b06be2a64559818b118216043d28aa503561d1c04f878f02c614640dd8aa90ace09b20ddc8e907a60f0c05b8531027a00440d086e71535068610682a282f70f541e5831b002a005c021800106760cfc19a8343165a2ecc5d78bad177614e40bd8143176e147c0bc836706be2eac0c588c10f4a2ed43a385670f1e09b40b141798e6e0bac4028757102e226c1df83070d85010609f81b10092011402380ed01de073400a8013002e010c0bc81bb1506074414283c1008206a42bd857f07d101063f58285078a0f040d880450086005c0098015039a03bc0768047009204fc0bc81bb1506074454b814715524b3c54c8041154a1fbc1b781a1156616040d541a18082010c00b8013008a012400a81cd01de03b402381b1027e05e40dd8a83152e0a141e287eb259e06840a38aa9154a159c54c8001076e0d841b78aa103162acc1d0839d0f4a2ad45e58747017a1e3c55381630b1e12f4556859b0dca155a020c1b1008a010c00b8013002a073407780ed008e012409f817903762a0c54b828507820f143f592cf1532051c554813b070e074455188e9016e15fc24681ab014200445718b03154e0ffc02081fb041e08345e58abb068a093c1d782630b4e1f9c23587610c5e1fc41474abb802a0004550818b07421e9455a87470e661e3c55d816296070f1405e8bcb041a092a571c043002e004c00a81cd01de03b40238045009206c409f817903762a0c3f5813b11d20a141e081d10afe06ac0508011152e0f149678a99028e2aa455180b700020edc1b08aa103160e841ce87a5156a2f2c3a380bd0f1e2a9c0b183ff1577163c55d859b155a157c25e4abb891a1192460c1d10afe02ac0d547eb850a0f040d880450086005c0098015039a03bc0768047009204fc0bc81bb1506074454e87eb035215742bb857b0afe160455688c115511fae0218017002600540e680ef01da011c0228049036204fc0bc81bb050a2a741e28a9711d22aec14283c1036201140218017002600540e680ef01da011c024813f02f206ec54181d10fd62aa457181ab0aba15dc2bf8581155a23065528ab311821cd458186d70e0222e43ac885d0a8e1302571c1b1008a06ec0218017002600540e680ef01da011c024813f02f21fac5548aa3050a2b8c5e580bd154e121c1e48a8303a200040d080ab154a159c4608b03068a2ec455a83af0e660bec0b0878f0e8e1e940c68589097a2aac29585a10bc512f628a849b0b8a12f45e0c86b10b722dc42d4bb1874e4b9a581c38700022a840c5839b07421e9454f8ab50e8e0c74399878f077e058c40e85150b1e21c63ae88710b892b8e1ce8ae3154123062b38285070e06ec0218017002600540e680ef01da011c0228049036204fc0bc8001076e0d7c550818b07360e841ce87a5153e2ad45e58747017a1e3c0b185150b1e1a642e288690ec22304387854b0e991fae14283c9078206c40228043002e004c00a81cd01de03b40238049027e05e40dd8a8303a22a8c54b88e9016e15ec298813d0356027c00887eb068a2b8c5e580bd154e121c02085e3041e169c1d74ae387464b9a3f5c043002e004c00a81cd01de03b40238045009206c409f817903762a8c298828515420e745e586e7817a2a9c24383ff08490a160d880450086005c0098015039a03bc0768047009204fc0bc81bb1506074454b828506fa1fac0d4857b0afe16043738aa515662a64567c36f10851fae0d880450086005c0098015039a) (q (ReplayFast.packedGroup 6 0xf741eb83c9037e30d40aa830f0155019e03280671cfe1d0439d8e8501e638d41838cef23d2117c32c43079cfe3a140798e350e761d041ed83d707920a9422f85f9080e1074747824b1bd208b463d40f38e821cec1ed83c9016e0a041518cee80cf39fc3a0873b07b60f240338e3505460c1c74240679cfe3a248f9806900ce09dc98b80b700ca1cec39f87411ba601a4594832f0a4e072c042804301f605cc53f807700f21e74110840d0eb208143be87cd01e61d4423b882907e9019e39d874100d233bc033931683432f7c1df4067816e1cec39f87411ba601a4594832f0a4e072c042804301f605cc53f879d05661d643be80f080cb068403493190e761cfc3a08dd30bbe17341ee83db07920434033806503864c4a183c28119dd068618380350072177c0d04307860e177c6a992e903432f2c0d052e9800e00143a0873b1402315601d8c5483430c1c39d874114fe369c0d08cef0cb202f472784491c85378e2b685c483430f6c1e481a09aa70f6c1eb8d52860f1cec3a08a7f00d22ca463d92e91bf2013c2ef85db084a001c00287410e7628042e683dd07920c1c01e8da71bc6070c05d8c34a5d31cec3a08a7f18f60aec0348b29009e1cfc6e9832f0a4e072c0428731006a00e401b92e901f21df43ac879d113a05cc98a86910d854ba639d87410bbe4ba298ec1cb02ea03e498dc79d113e1df298cc03d006a00ec98bc5df0bb60f6c1eb824b084a37e298ac7410e76176c2e683d70792143c18b8dc302b202aa42fc75d10bd4ba62e6847708ca369a408c75f102120261448ecc8147230c40440a186a235da034c3db07ae0f441e4806925d1026e39e8741014101a63a0873b14021cfc6e9809b01460044034806b25fa00d4989cc65186a395e74781b11c91028e1ee83d70bb605f439e873f027204dc347409b87ba0f5c2ed817d022a1cf439d87410b9a0f2404081c3186a026c5d380a18142027c316409b838e021439e873b0e82375439f8dd30e620f442b8837126121ebc3ab8817013632840518c7b065a0adc1df8391071602ac9608d7681471cec3a0807500de362c53f82b92625026e39e873b0e8237542b881c7010a4c243d787570ef6020402183db0792026c0518a7f171611f407c82b319de395c15453138e821cec24081c90ef6176c1eb80f9008601449588b28a623228c987c8730f414c3615a8664a6173bfc2248f20a5970ca496585b90d8d4c261b8819ea60f0444257526f8bbe176c26b926ea5ab1d0439f873d0d0e17ac3134c658e821cec632860f25a931963a0873b18ca362a967c3db07ae4b3a6c8c6111b214c163a0873d0c4d4c0e2e280f50eb621ba980c7b710d14bfe3ce889f10d91d6e3ad877ea5fb173497cc3dd079206fa442c8850f6f230c3db525da4ba217297bc175116e067a97ac69f0ff6224e4548892a5e708ec0fb52f1893a48cc16c52ed8e7e1cec2fe86b6a5cf0f5c1e4830ea5cb081c971c7cb244a0b6296fc1d904894b662a290f4a5ab185463d41f783ae07da632c61118c94b4e34b8dc2a593051c3434df98e821cfc39d8dd3165231ec6c5861500aa37e2915d22b1da104ee39f873d027a04ec34752bd89ae0fa2942c6971d354a0e1eb83d109ae0be26dfc75f0f0536460278df89abb177c1ee83db016a02cc040810c894f072495e406d8bbe176c1ed83d700da129a6a9c03f049535362ef83dd07b601cc0874d2f860648ec79b4d2786220c0c0554b8b97162eae3a0873f0e7a1a242f5862497171cf43a0873b0e7e17541ee83d10c4a17ac30c86871a4e2eac5c548b78f5e22dc3cd4d278e7617542e683d107920d5c2ab8d5d030e3642445c75b111520c63638417114222344184cf9905e227c4444c5587b60f5c6df47d98ebe1f62531c0a3002102ae693873b0e7e354c3a0873d0c4a4a1405581151a9a1cec39f8d530e82354439e8d550e62177c1ee83db19f22dd40e4857106e24a6438283b9065a0cbc45a88bd18aa2bdc3ab875d110e1ed4332819f08fe120c0428d2f14c601d40874cf9815604543a0873d1a4e18943138d4d0e761cfc6a98d510e624b24363889b113a228c3ab87590eba22d444487a119f22bdc0e5817500864a0c53192d1857e120c3324cf98e7a1cec6aa87310286050469e8cf90ad24b2e1b58704a5930cbc1948af7028233e2055c7410e7a349c31286270e7617541ee83d125922dd405581aca593353439d873f1aa61d046a8873d1aaa1cc42ed83dd07ae15c41b88705253222d41dc832d065e1d5c62a8af7110e0604332807508fe34ba94cc3710ae21b1c382889b251722dc45a52858a3e148c69e83e11a5d4a0e2ef83dd07b602a408751fd8e7a1cfc33991fca4bb227c45c47a38ebe1e8a921c1f10489353639d873f1aa61d049214d278e761cfc6a987411aa226c42ea83dd07b60f5c1e883c90bca185c9418d2724ba3534308860f18aa34bc126824500e601b410f82a9010206a494c4d4d8c321cfc2f5873d0d0e1324796873b0baa17342a88f0f0a8a353292ec73f0bd61cf430c8d270d0e1cec6a987411aa217542e683db07a209d431683e1099234bc2a8860f1a9a34c679685451e1d349e69387410e7a4972693d285250618642f5873b0e7e354c3a08d510e7a355439885d507ba0f440d68b750ae20dc438288b50eae221c3438d2707c218b469881f108f6) (ReplayFast.packedGroup 6 0x1dfe0e4856f011a03e43c1877f1042223443a879f0b8a13c40b947a180ca120c15f873d0e761cfc6eb852703922274451889f10e61df43d080f902ea023408d8d9307c236ea26ec73d0e761cfc6eb86c11656149c20e804323fa072440c80650e62176c2e68e6d1e1e1b1c08d889d114636ec44f887307c221b43d08d9302e611ec2b784dd0a123712360c41d008647f40e4873d0e761cfc6eb80650e6201c403a8a8118fe0afc24186111e1e3bfc4218f290d8219bc44e8687113e0f843be8d93011a03e2421c73d0e76176c2e6869109d2141c6e2482d8e7a1cec5d488190e7e375c032873107ba176c1eb82df06521a3c4168b2b0302010c4188d8f07c22eaa418c47f0c1e148c418482d8e7e1cf440c873b1bae019408c86051cd9206626b873f0e7a1a1c2e686730cde1cf439d83dd079220640df8c3684c707241b8826290331cf439d873f1bae176c2e683d70792142c1898dc501561a5c0af8e9a84c715c41319308902f10741f247c183960cbc293817126221b1a3dac8730f691ebe33785f08eaf107403e4701a516205a033d23b00cd1ace0ec860125b5019e1e483d106aa019a254c7af0d661c02033c5d500ce1cfc39e873b0b9a1d5c3e0855509ca19cc4e284a90d0d1f063ab85d500ce1cfc39e873b0b9a19c437985ed0d0e12a42a947578ebe13942ea83d107ba06ac3ab873b1ae617341ee83c9030a06fc5ff44e5869a13923abc73d0e762ea45d28b850dae13961a48ef880cf1cec2ea83dd07a20f240d5808300ce0d443ac875f0f8213941d780d50ead13961e883c906a217541ee81ab00ca1d0439d82770cb2139441688191ac920b62ea83d107ba06ac1e4835109ca1d0439d82770cb201940c38da1103318d471381951ce113963a0873b04ee1964032873d17522e445d28b850c6a13923e0c3d107920d443ac873b01ae1d5e3ab87af96962e940c48b848ebf1cf439d80688eb31cf439d85d50b9a155c2a986190cf21bca3abc3d107920d443ac87568ebb1d7c3e047598e761aca3abc73b0e0335cc0c28bfe8deb184419686efa51a1992359c187030630c21d7c73b075e2d7a357c34f04a9139636b8f34875f1cec675818719810c1e76383031e51019e39f873d07b60f4426b868f25aa0bdc13a40658e821cec2ea83dd07a2019403381ab174d01a630c86f480cf1cec3a0806900ce36e2131c7b50eba22f438240678e821cec2ed85d50b9a0f741eb83c9037e30d40c181851aee372c2ab85530dde019c59484cb02f901a639e873b0e8237541b885710e7e374c39885db0baa17341ee83d70792147c0df8c35030a372c2ab85530da2126438088b90eb2217425f8115023605f459440678e761d041e485cd00ce0f740df8c351402176c0ab81551b8602ac251850b0d6601a209dc8b901431d6442e84c280d31abc2f840678e821cec0338757116a1cf46ea83710ae21cc438240678e7a1cec3a08dd506e20724032873f1ba6177c1ee83db0f36019c68e80691652149c197817302e2010c08d810f1b7229fc027805118f6362c05081db03e2328404582b907c22e2c23e884281430f6c1eb824c80d31cec3a080671a3a226c39f8dd30e7a176c1ee83d7079205f40a28db90a3e01a419180ab062619bc343406987ba0f5c2ed817d07921cec39f87411ba61cc43618691062602ac40c8673244d019e3cd873b0e821cfc6e98067165201a428f8db90bb60f741eb84d702f901a639d87410e7e374c3cd80671652176c1ee83d700d204540be40698e761cfc3a08dd306521cc444d86c30d8e1e6c0338b2905be01a4050873d0e7e1a3c1ee83d70bb60604021869110d620b439d87411baa15c40e48dd30e6217342648e6902760f846c58c6500de29fc24085c5082613941f585071b8504ee39d874117160f94046807114fd028639e873f05be135c347406980ca382a033c3290392149c08c817080cb1cf439d87411baa1cfc6e9808500d22ca40e58527065e019c68e80a100ca0c1a050c73d0e761d046ea873f1ba6019c68e92fd186a01a4594832f0a4e021439883d70792055405583130d221b0c44d87570f5e026c0328ba68137072c2b881192611019639d874100ca28042ea83dd07a206a404d813b0021019e03280670e821cec50080a10bbe0ebc2ed8263084a180410e92fd186a1cfc6e9806916520cbc29381cb0e7a375439883d707920c4c348866f0d6a1b0c34383fb113a0f846d3875917161654238886d1bc51f5644687d484c70284032806900ee098c8fe80a10e761d0497e8c35140217542e681f5014a2e9c2a981851b9520a60e592f6875f0194034807d1bf1028605082f704c71cec3a092fd186a01a4594873f0e7a0f5c1e4928323fa1a1c33783130156055440c40a18e761d0497e8c3500d22ca41eb83d105f2076c0f88ca1014202ac0aa826323fa206439f873b075d206639d873f0e82374c2ed85cd1d36142c96947e98ce61a1a131c73b0e824bf461a8069165202ac0aa80670e7e374c39e85db0b9a179c30085ff0d0e132428392851b85028639e873b0e8237541b792fd186a019c39f8dd300d22ca419781cb010a1cc41e883c9041633bc1ca82af077e205c3ab87e904c6093c050479d877e05cc40c8751913e1e72183cba70ae2046498488b702e103ce40c83be80cf01a4033873b0e822ca43a0873b0b9a)))) (q (q (ReplayFast.packedGroup 6 0x34ae45886dc98731cfc61c4c5f8e821cfc62f4cc19b423bca62bc73f1a56315a621cda71da13106227844b1e0930e66208cc11886183c61c480990120a041468eec9013202475b4da79d7a13a47604da19dbe13a476c4d9f87920f441ab4d97a3ea1f726a4c70d1d9a3c441818d489b2735bc3088c589b1b17cc7544d89869a06545be4cd1869a33426a4c0ab0e7e1cf42a28d4b1a921b543499234989f1d0439e80651b921b546b647e58e7e313c3f24d538e821cec6a94d85a44210b2627c6050c12313a6bbc54b085935963028d6e98831d0439f8c409ab33b341808e929a9f08243a7c0030e9e1f32695c6111ab134a60198d7699cf0b6416f868890fb1c3444a887d0c79333e3a0873b19ce333a693c25f04a91f963a087e498fb13ac0188caa875f1cec2f385e50e7a0ebc3798c7587a20f241a84c5198a239fc182922a8fcb31d43f28d8498cb1cfc39d806518ca31f43098d8c998f1b7494384a0998318443098cc6987f1cf439d8c47188a1b4c61f4c4199da310430a8cc4997f00c42798caa99732d6c3a0873b1ac218cc6b24cab87f2208e001882311521d12631c7410e7e1cec65c8cc1197e32f465586950c623cc23f5c8a90fd531263a0873f1892353c69486111a553146181922a989f181c6314c498e821cfc6278c510c1e3122635cef307b60f241eb83d11a4e4b0a634c73d0e76336466b86d50da6499262fcc6918d6183c62f4c7d8e7e1cec6328c7c97bf1cfc39d8bde99871d0439f8cd519a6183c6614ce79b3618cc6cb4bdf97be339c34a86931961339e39d873f17be02ac34b8ce690f722a443d430787ae0f241888307015535de92f82089ac747f478a4d2589b20fe2668c73d0156348c3698d2483531b6436b81a88f8f1cfc39d80650c12181463e43af8baa17341ed83d107920d5c2ab8d77075e3be42a587c71dda358c30085fd054a33447794d639dda1cf439d85df0b9a3b6423184491a3b358c6d086d51b3d1f1e2f287410e7e1cf41ed83d707a20f242fd85f70bf23b9c9618ef31db200cc312842f085620dc45488230f8e082410292710c12371a1d7c5e50e821cf46c983ae99a31c3466843af9b120f441e483570bca1d0439e83db0c4a189c21788c104b2094c3f18867107a10a41d78d1d23c136262f287410e7a36246c9c6250c4e10bc12c82530fc6219c41e8d8b8a9610aa6c4c5f90bee17ec2f287410e7a3b4c7868f370066189c12c82530fba22a43e38303041135de2ea85cd0aae0f441e4835704ee35dc77c854b1b163bb45ad8d891b26357a6c4ceed0e7e1cec2ef85cd08c617f41fe8ef30e1a36246e7860b1dcd364e5ad873b18ba1b546d04d8b8e821cec1ed83d707a20f242fd85f70bf219649618ef31db210fc019925523fa3b7a6bbc27707a20f241ab85e50e821cf46bb86250c4e10bc46082591b15358e39e873b1abe35943698d629aef09dc3a0873b0cb210fc2f2873d0c4a189c217825909ca4aca668c73b035233ac36b8cc0978317542e6855687bb0f6c05b83c9055217542e683d106ae155c66883dd1972357c1448d8e87bb17542e6855707ba02dc5e0844f1b1e2fdc0608cba99a317542e6855707ba02dc5e08d810512113c6bb818919a1364690c82549b170ebc41e88670fc6362a1d7c5d50b9a155c21584291b1e0ebc5adc6370c6a01921d7c741075e18c465e818716b5363e2a58f349b17139412a4d81869e3cd2537d1fd1e35295652a8a6f0182290a6bbc7410e76306460986331799357621d86249aa7330c6c086331af9347630082a48eeb031c001921f0ee9338e39c82bd0c261992650c2cb0215220631d8429241a2202600c59d0e5d2f7e65a921519c52f2e8f68250975712142324ba7891a15d42f146638e72198a5d2c49502152e1615a8660835b07440d64a8186e21c0a53fc7b70f31280629585a1090e178a45bc6170cb922d623c8430913b071c23880c11087171498081b88e030dac39a82af18021c043e744138a3a104a418c62307d120b628d815702e120660e4836d0116067a3e7c7350ad21c123d0c67325111e0e2e292ff02e11e06297817c8eff00d407f823f00f51d7e79082831d8d1d663e782068d831d643af456f8bfa19dc9004541911e1376439878083870afc24180f4835320641ee85d507a206a440c873d0e761cfc6eb806507ba177c1ed8541245e2cac0e1856f0d82363c087806d1502364463f41c38e7a1cec39f8dd70a822ea403283dd0b9a0f2401a81c3186e13746c7860f1cad1b0639d873d103215049178b2b000a2ea41ee85df0bb60f6c2b78d8f084a1b0401e810d015d15be39d873d103248bc595873f1bae0cbc03287310c1e20c4736816f1d1d150639d873d23fa15046c780650e7a1cec39f8dd70c1e3c3c2ea85cd0aa6151c6e84541a3fa1cec39e882d1a3e2ea40e488190e7e375c032873107ba176c2ea85cd07ae13740c08b2b00ce0cbc29386c11b26357423d856f259e31fc3088f0f0d8e227444f886d0b8a15042a98dd08d8347f440c873f0e7a1cec2ea85cd07c236ec343811b0ce239a473b85510a8a374226ec73d0e761cfc6eb84dd065a0cbc63f80751655137620e804323fa206439e873b0e7e375c03287310bb617343608b2b0a4e13743088c7f00e62a0415f84830f421b0c34885071b8a1dfc6c983e11b76046c73488431cc9) (ReplayFast.packedGroup 6 0x4d961419364a6ef40540409076a6eb0d9438186e7a5161b9a9b9d26904a91db63b68748a42b008c90a537183ae17c29b7c30505b94a6612c9298a6db0dcc1a8536b86f60b041ef4e1d8bf2101a70dce1d1c360f7a962c61b053a4b129b4d26904a5080e1818202a6cf0c0c16c53658606080c3e487cb0fbe489412993639cfe0b629b0c42f102d4d7e20e824a8fff07dc0fa82df04b20b643ff8252a6bb14d40be535b85be07da9acc0ef0d8d39c60168e70a6af00bc10343199e1a2234217884f07ca47d418c532389da0c2499152fd89d24bf292dc02524b50ffe1ff8710a6ab13b41849286a6a70bbc0fb5351892232829a5c4ed26954aa6954934f8fc62004747534d907e1d5441d92251d1d4c7e98f883ea6970c149435349869238d29a3c27704ad4d16912874aa687115498b53418dee1bcc1d38c009ce3112c738533f84aa4cf63ff82daa67710bc1f45339895613641f38319881a4bf218ac31907860c52738ce7107e94cde1a4924aa66b14f495a533389920f9a2a6c54d0a9e178a998c4c907d14cbe33c84b2a65b008c00a874aa55710b4955849ea657186c3f753298a8e11b2993c7770fc54c96429849ca64700bc0b5532186be05ea104c309005e082298fc75504a54c6620e83e6a62f106420353158512094a989c48507c90fce22483f29d7b005c75e530d885e4a32984c3031c694c0621f81af01cd497e92f83e6a5ff0a040158208a3df47bc12952fd80660fda97bc3e707ca14a42bc85e2a5d3127496ac40d25a712d41f352d18d3a185410352cb8a7a10aa95bc28104a54ab620883f6a553215490692a58a8e37a294cc22103e94816016844b240a10a2946c3e507d2103425a928987ee494424e528782de0054011928582ce49dc3a55271a4ce200416c525f896a127292dc0150ea549361998312a45f186c2fd81d90fdd48ae177823903ed489e16c81210939488629d814c85e30bc40fc521fa5161c0a14bc5fb052e08dc10d443988720fa290ac01524cd481e01883f6a40313a427690fca3e70bec10f51ed885a47a626c843f0815477e2a38407081210fc26c846c9e1b151c763d2ad11193b0615a80f29d7b008c9334eb7853e086a754c547111a0d2442892350fbe0bec12b8277043d3a4e1a4881e9d1f0d247424e898c3617e45c2489d872a2272742c25505b639fe12c82df03f139de6bf83f69ce310a46bec40d085e0f923f5c7eb0e8921fe016887e970b075c3f7411f800204a408f8a8185b204fc0b348b5883a00e403c48a98a8e0d24216889f85ba2256401883e911b151c250487f88960fe243cc42f25791bd615e86f481db072407647e58d221f92253c369094d21de39a929882f30ccc0bc4875806235f2402c73725951d1e402874690e70724952486f8e722e123e0c7370f81104e23c8412905b072c41648678ace22d2419c7351501208639c930c8d8f1cdc36346c58e6e1b120cfc1c9033d1c3e399870e8e231ccc38840f1839a03c2361c7370d851bfe39a86fe81f3073407c40f5839a03d2332c7390cc905d60e5817482e3072c0b84173839605ca382c7350e091bf639a86fc8e071cd438146618e7219823fbc8210fed204e43988328f7f21cc3df475390261d4a401c81310051eb640987ac8f2f204c3cb476b90261daa3d5c8670f551e5643387948f17219c3c5476f90ce1dba2fac88d0be9212e446884a9083223442047f3911a1fca3f6c88d0fd921b644f886c90cb227c432485d913e2172417c89f105d203644f880c8f5321fc3d4478990fe1e223b6c8950ed91d9645487648beb21e42fa486d90ee17d22e2c8750b8921ae43785c490d321b42e2481d90d6171240dc8690b890efe40e83be8e87206c1df40038e86000a3a9c75300051d163a2800281ef073407b41b9838e06e2671c47f19c52eae2cd8baa98031cec6004e178e7e385a650c1d519412e960ea8ba48f03074c3c04e6d86d61f3a0e1c1cd038539a639c92d0980707446014c5d96b63172087c1d5021d04260ea8108821b0754086410b83aa042a0d3c1d1034d06960e881a4835707440d541bf839e06fa336c7410cd9399639c91de8303074c0c0417d83a605f210bc1d9042d086e0ec821a843b076410e421f83b2087a10cc1d904311cbe39d872e8d9f1cfc36741f583ae07d20fcc1d703f107060e781c08e5b1cec396472b8e761caa394c73b0e511c9e39d872691830e0446047d3913e1f4a40fc2dd0ffe09520bdc3bf0b8a05ec40f4815902a0efa72bc3bf1042207a71ac2dd04ae1ffe95b87fe9c1717e422f803d081537e604080fb016137a6215849f085e496a6f1c0fb01bd375e25a853d093d374e07d80dc9b9713a4461c54508db10b495584a088cf0a341449178855711b42e58466854f0a9c1e282aa8fe3230c3f8475980661d626e4c5532499371e33c85f09b4b00b4903483d8dba4aa441e4d659aca313a3a5c74b0005358603287410e7a358268ec73d0e7634726b0cd610daa36926e1c0eb018535fe8fa87fa8eef219c3bb4d7d89e60fe260ac549094129ce60a80b914e51d263a4800298bf00dc0084c498e82317c62486150c2235f2624c7410e7e368c3098d7e8fcb31942ed85cd07ae0f24287831718921f926d3c22d040d3686656873f0e76336434a8cd4915b21fc4564c498d32312261dc7410e7e30ec66a861119a5)) (q (ReplayFast.packedGroup 6 0x1cec39f86b509b20bec2b793970e821cf496c8f1106960f7671a881f05ba2d6c12c88010c5a48342178428860f01b405583af04f617c430c83d107920d4c39f873b1dce3cb41838f290ade4bb435a8f0f05f6136496c430780da3cb41a593971e4202ac1d787410e7e1cf4348870d08fe0c1c10d83dd0d0e1a24217928303e218b21eecf2d0e1a2e2c21d806681571dac973866f0ce619c42ed83dd094a314405544a58baa17342a885df0f8e1cc43868ed1050612923e3c6330e82151c6a3476b875e1dac03645db80da0ebc2ed876ba7160f5c1e4866f0625176e03685db0ce21f1c2b7806d0e7617542e6855119d634c439f873b19e201941ed83d70ed51f1e39f873b0bb633c4032806d07b60f5c183876b8c22183c623935f1991176e33892e70bb51cc66978ed28bb719bc39e85db0b9a314465b873117be47f4285473198a23cdc7688e9b0daa00bc91646c195e2055c5f345df9e2a1c3478d44a59df21c34779447f8bbe17341eb83c9007a00fc23483171972318a1eed39700da0ebc1ee82fb271635621eec66f272e1d0439e85eb0c4e189403683af0e7e177c2e683dd08d211fc01f821b080e0f84347841d259d11fe39e87410bd6189431383dd18b64e5c72785df0b9a11a479883d70792070418b847f17b602ec05c8da088ff294c52d80c114790f769cb8f310e7a1d042f5862500da00f41ee847f08764e5c2f583af0baa1734252806723fa2e1479a855125ce352223fd397075e11fc3af84a59b1a3c8223fc3af00da00f410d847f00da0ebc20487410e7a17ac31386250e7e0f84967868e88ff01b401e9397075e0fec1f384a523be3c421eec06d007a0ebc203873d0e8217ac31285df0b9a0f6c1e4843b083a043c0df80e487731dac415406d80da09ee3a0873d0bda3574402406da72e09ec79085df0b9a118c1d7806d1c9e310423f83b91aa6202461d43b9a72e310477685df0b9a118c9d38f3518d21f1c404406d80da002c002939704f63c847828eed0bbe1734231873f0e7a1cc42ea83d1016e47e471381ab07ba010c360882100e601d491d8c751e6a363c6c085571a3a2df46b78d7115f6299422384410ae2065429383b890433bb43a0873f0baa173491d8c751b1e36042ab8d931ad91f96217862c8d834e5c36047c784763632360ceed0e821cfc2ea85cd247631d46c78d810aae35b46b7860f1aad0f769cb827b000a3bb47908f050bbe176c1ed83d707a20f242128dfb07ca104421783dd049a0d449a686c11b1e10aa1eecf211dda0ebc3a0821b273248ec63a8c611b02315a036d39704f63c847828eed0bbe173423187410bb60f74036803518aa00ec2128dfb18721f94766939918923194208827f18c2110494a886f0efb222c464406da72e3c842ef85cd08c6393c620847f006e2024661806d187511fe7278f211e0a177c2ed83db084a37ec08683e5082210ec53380eb1c4d0f769cb827b08fe393c77685df0b9a118c9d383dc88ff177c9cb85cd08c64be4073427b8bbe4e5c2e684630bb611fc662842504f6113c9858b5b089233b4721921d006a1df40708d4d100a4e9c3e391e0900b1d0439e83db07a2075c2f692488f8f3b643a083d107922f0461f83530c220d2c65e477d9db24e5c2ea85cd07a20f2400693a723c2155c1ab854b069e32ea13dc5df0bb64e5c2e6846308fe331421283af0e821cf41ed83d1100a09ec30c86250c4e10ec13a81d70be219e433a8507199e33041418c430ebf08ec6a9427b900a177c9cb85cd08c609ec77c8ee70e7e1cec3e380650c0a36a213dc5df272e1734231880518ba176c23f8cc5084a010c39f873b050e09ec144875f00e601d441087c700ca36a43be8605243a39223e3c3d1079218cc6b0475f850631741d787410baa17346a9875f1da61f1c31986d323fa15446ce477d8e7e1cec39885d507a201946d48a771626073424180f7065e149c3be84dd0ea20efc0ba8371022a06b45c8482185060a24021873b07b60f446488e511da618cc90e823b1c5a09d4758825f192520162ef93970b9a118c3a0873f19a6335430285df272e17342318979075e201223fc5df272e173423183af081a3bfc224847f198625e4402cee718d24e94796447f9dfe11242ef93970b9a118c1d78da31dce1d7c1448e490076086c23f93a91bf911fe773827b050e377462e873f0e761cc42ed83d708fe18cc4108da9111e224444388890a46204c94580ef082e20140218d0924de4b3c0c08c9316260dbc1978e569bfb3cb41e883c91ac30d4c6b04c918e820f6c1e88ef91bfa0a241418e511da6487411d8e2d04ea3ac412f8c90a7531d044f093a7875e4e9630c87ee9dff3bfc6d1c5df272e17342318da2a7471f7c12b4ced96b61d0439f873b19da18c46784da38e821cfc303860b19da2d6c6d153a18c322e129cfc6190de1354e01b821a998b1d0439d8d5316b633143188cc8a73b0d2c40f4c55800e31529cdc02727094e666fd8f21045a3b329cbc3af0e821cec30b8654a72b19443975393866e1b3a1dcc1cd10d621a43ad875101ee0ee40ba5391834e06ac1be814ca71f15ec1bb81aaa71b15cc2ab538b807e087a9c4c3a903814e1e20d83e6a70b208c1fa5383866a0c429c0c0e701be0b14087537f804a3eda8f9c27723e54df62248428a6f70e8c189530986924c229bcc5a708c5) (q (ReplayFast.packedGroup 6 0x3cb46fa82291bd93cb6113822f1d853ca6144863a9e4316940df4f1b8596043a78ac4cf09a60f7a788c0330ea53c3e204848708153c161c182c104e93bfe33a86190df13be630c86710e0e1bda779c6431ddb12243364ee784e2202421d862918ca18aa1eec41d07b93b7e010844f1b093b6641f842c9da71ff442882db093e0b7c25a814e9da316ac3954cb9873607e465c81f69d9b0d1491f4d4589da175269fc1d5039e0f641e380e301be00ec1524c25839e074c69f8c2502aa2c7a614c1cf03a63514614815516453ade27692349d6313ac18092349d3707540e980769cc3103403c4e5183aa07440564e4f85d20b6a724c75101e5390e1168ea69c5b4d1416e4e2783aa074c110804f00fe377a6b9c48b1ae537f619c83310439202613881f881cb15cc2cc880881c7038c00280e49bf715dc0d64df980ee01f424a8ca09bbb06c48204dcf9492055450e4dcd805a112c6554dc9866207da6d4c2bf0906198a288c32f0a4e05cc98d80f68a1b14442e4850c9b4702e41ca81b89b4311f42b388689b3f0cbc3614d9d8a6214a4204426984de09a41ad4d938816195c32c861b17bd363e01d85fb1d6d20c6678866d092e01ea347c8310d1d36362ff8e609b0313ac24e4d7b8bf600dc11d80670ebe0a5c0fb829d00ca35e601b8d79067607da6bcc077174a0eba6bac3ad0b5607026b9c2c501a6042a6b2c59d0dda1caa6b1c5371ac314cc1f34ccf8756333a6aec3a70e5535662cc83df1a9b14ac5dd4d49940216841f3852907bd32f62cc8cbc9a8f0cd41874d318a8a4aaa697c57f0359090612081f69a3b1eb441f4c63807e318a678c4930cd933ae11d8cea99db00ec2fd829f043d33ae0fa837b03ed339e01f840a99a3169c3964ccf8b4e4e52664c6012715331e0b7805c998b166c2d084b2998713a49944cc198aa059a65ec52b15751a869c986a10be132e61998c90996b0e942d281c0996716a42d5865c992710fc07480e099230b241ba835a98eb152c36e4c6983aa074c01b8c6898d7065472c4c69847601da632c61d0d0a0fa2325c4890c960b1c3364c638c02101a630c5e50c56189c62ec48f0cd9316e2d281bc98af05ac1fc8c558f2e20aa628c5f70e2a1ad2627c39f1893167c0df4c478602310e3a782069883020407d8df9015e0e045714c3f8a5a1b3a285c5290946142a61dc1190a3605c261cc3290d852f7e2d18bde97ff03945f3c5a5074a06fa5efc3a70d621caa5edc2d3021d2f0e29d817c8c8b19143364bc18cea4a825dfc43b07c92ec61d5865280cb01949b54ba780ca4bda2a6c0650a992aee0328ba69403019450047e780ca1f9a2f1c06515750f7e03285e286b701941ef435986b20f041ad4b91805a0fd239ec73d185d2d966878ae702362d925c5cdb51a3204845924b83830a2e0a128d29904a12d6e11081f69513165c1cc8bb094ef0e643884a6f8b2e0e640bd4a5b968205545474a53966a055c544486f8f261c42410cb2f1786061c5df48098946154a402c75b0f651f9613b8e348f8f0cbc29386c50cc6222c450476b869e095a3a0c4f306121d6239fc4cb07d11cf66b8818317451cee2a58731869e499232dc0ef10d117ae01f821c8bbf06bc13b80e68bab1c3466345cd8da62ffa1edc40d07af112c01683d1a40610a21e4c03f08110ebe01b823b00f90c1e931842884f708a41024067847607d2032c0650e7e1cf48fe8f0f1dce019c2f586170c321a1c7908f2d096a1514183924680cf0194773827b23fa3c3c0338277075e1d0439e93050c4a1fbc12c842f1e5a094c2a2921880cb1cf439d85d50b9a177c24c80650c323722032c0651df201942ef83db07ae0f441e485f325523aba2efc06514de484c30c806704ee1d0439e873b0ce24c1431286f104b210bc29e8edf263e10aa2edc6710d1115be110935a89cb185c2f841a9a63e10a2032c6d11782367c03281a9189e181427241a98e821cfc39e81a90da635d43028d7880cb1b4403244e58e7e1cf46e686d51add01960328bc11b3e181439f873b1b9e06a46bd44a58362031a23fc28d005608121eec03908110c1e3a0873d0fbe20e4216842b16b6094c12c87e481574a2c40e406da4221f8a033c06d075e0f5c1e4847f0d220f741838311007e086c252870d01561d0439f873d0d0e1a24033928303e2196a252c3c908fe0c1c17d83dd01560ebc13d85f10c320f441a993970e7e1cf439d85d50b9a3bb41a584e51af635e436984a51add13961a5873b0baa17348fe85511e22151487a86931ae50c1e1ee806d01560ebc13d85f10c320f441e48353272e17542e6938b060e356466884a5a3fa1542183c47f07ba0c1c34880ab075e09ec2f8861907a20f241a9873f0e761c340328c6b0c0a0d2c6bd43dd88fe1a44183806d01560ebc13d85f10c324e5c3a0873f0e7a3cd477c83dd27161cc476982830d0e1a2465a8cb3250618449b243dd81560ebc13d85f10c323be49cb8f3505f613941ee447f80da02ac1d7827b0be2186439f873b07ae0f2423f8ef91e6e15bc97686b51e360c3c26c803f1d510f763a0873d07b911fe23f8ef306960c1c05583af04f617c430c83d107920d4c25284991ac5129639f85d50b9a154478a85451ac911fe03680ab075e1cfc39e873b0ade4bb435a82fb09b211fc76f85450942215c4018ce688ff02ac03692ed075e) (ReplayFast.packedGroup 6 0x181435487370c3a187c6068821016a023415c8e2b0e860d3c3f682648c0b1cdc30286ef857e120c3774565836606d45d087371df207540e781c503a2074c4908b7d14622a445a18527065e0d1c25485970aca0d841b2835f16a62e8c5b186230c3e1a145c486a9172a368430293588acb1d840e781d1036a2d0c77c8921068e12a42cb8b7d071606cc5d081d315220cbc29381d514621cdc0e2873b05720afc2b28b530d521cf431086ff17124a2c23e856d10391cee39b81c50bc20f64079881501de1e4c36387110c0a18bc39d476183a206d41a68b7c8e7719b4354456583a207545188b7d05720afc5a9861f0d510d1e2e783c70ac906d677c85cf039e07441e381b5030e062448583470db212a42b2c72d0e560fee3378bee868f06d40c381cf03a607440c48a8303662d1c29381d514463be40e283fb167611f42b28b491e560f540e781d1079e0f641e385f30c0a3abc1a38b448acb158439b8761117a150c43843fb839e074c0e88a83168e0cbc29383fb0d8e18143058b450aca2ce21fdc1d103aa073c511889b11424a2c4458761169218745a286051cd106d60d98ef903aa07449018b810a4e0cbc0da8a270a960fec5bc873b0d8e226c450928b111639a45bf861d17061d862b186fc8e7707445c083fb16f218143058b7f16ee15961f0861d0d0e151c3398f1887f7073c0e88b370b1607545139203065e149c39b83d5038a0f3c1ec83c708fa158443888a3117a1b1c37e85f30c0a2e0c757834716fd06d690181b317020cbc2938185036a2e0c2a581cf03aa28fc77c81d107f61b1c450888b1cd22fe430e861f016a2fc4410808f1c550fee1ea81cf079e0f641e385f30c0a3abc5fc83478c3e31940fc41b5839e07540c28a3f0aca480c0d98b81065e149c39b8ef90b9e07140e885e107b20f1c1b8870510ee22cc45c88bd0c0a1e4c0778bf90d8619b4348862f0e5612a40da85890e2221c41cb84771792192c5f941b39df2073c0e8834707f6480c39d81850aca24c46b784a90ec22e0c5fe86fd117221743be8bf50a4206ca3bec1cf0d062f6408c84d71ce91d860e781d11df20fec39d81852406074c33f868102a22fd408d87608e770fec9018ef9039e07440e989171ade12a439d867f0d0205445bd8b6102421d862a58e748e77073c0e88b370732162c2ee83d517062ff42b1873b0df90fee77c85dd07aa073c0e881870312242c6b784a90db216241c683fb16920d9437f873b91661e4c38786910d9d0fee0e781d303a22a0c33f868102a22cfc59981211ce90d1e2ee83d50d9e0fec39d86a90e7207540e783470306292c15f834d039e074477c8183127a35bc254924906c61a448fe81c50ec21cf46178705116622fc3c98e570e1e0c842c78be50d56308a3b0c1cf03a2074c33f868102a2307408d8e74868f1a441fd873b0d521ce48fe8ef903aa073c0e8892114622d0c6b782bf071612a42cb834d0e1e2314466928b0ec20d1c77b4761838a074437f8e5717460c9c3408b628e770fec0e8923b0e76060c4908dd88e77073c49e8dd88d53073c0e88b9f030630aa1fdc9bd07f635b46ec923a87f717741ea86cf03aa299424181cf17ee074477c89bd1ade12a42cb92190d2219bc5f7873b0c12181c62c8d570d5217941fd92930efa19821fdc1cf03a212a42e785e107b20f1c31986311976357c152846304160fec35d46a9937a19bc5f78761039e2fdc0e88b7d03aa29940e98afb26e217fc2fe86a91ad63b9c0ab8e871cf63a447048449010e3cda3b0c1cf03a23be44de8d6f09521d842f9923b0cde37645f7873b1ad937662f083d916cf19bc5f7866c8ec3073c0e88ef9137a35bc254876116cd1cee7958f1f1dc618cc318873a9adf173c1e3872d0e561a8c30b87ae8ec307445be83d5079e0f641e381d30cfe1a040a88d6719f6049c3b04b6787aa177439e86cf03a22df42b883710e0a22cc3c988bf039e2fdc2cb8dd92432075453281d315f60f540e285e107b21a449498ea70c5e19b46b682bf0c1218cc72b8c5919760c84122820b16cd2e865d08d6e8e7b073c0e8873ca51b13a45eec5471c1d2e860e781d117412d9e0e781d11a462f740c28b66a5070c0c4ce526f89d64ca2931c4e9251930c62ff87ae985b17dc3d74bef8bee139253bc677253520161ec83c7054617ec15446458bc20f643224661857e19822e6c80501f1070e2278289035106de197852717dd06d60da86d70daa30c20dac5cd17ed06ce08d84c28333165c53b417b8366120c15f817b077e06640cd84dd261e070c0d8817083670afc0db81b503660efc26e930f185948660e78bf703a20e641c884a92432348a924c1cf03a20e241c68be5243212a291dc5dd07aa1b3a90cc5dd07aa1a9c3675213810a03e25fdc86910ca13da5c0c1cf03a22fec0c28b809707073c0e88b82a407073c0e881d3151606145504c2d838606540b84ba19742060c6164c2f830615c461751fd839e07440e98aad03062a4232dc737065e149c32d86c4a3c3073c0e886d90daa1cf25fec1cf03a21b4c5c1cb8317f904e609c817ca1eb0a0c984483d869a152c6bb870d10793cde788803310560fd21f9c44907ce0fa4206842f253e0fca79ac57715c537766ee90aa9e6307240e681c7144601c459c4f2d8396071c27581629beb1b8c0c641818676051429a81809bdb))))) (q (q (q (ReplayFast.packedGroup 6 0x48c23d3c7a724894f1638393c51df14fb6383868ca7d70c0c91853e98a661b3a2eac83d23d217526d3c0251b4d4f9e29e8ef8a7cb154c05047f98ff20b629f1c1b103214abe2a392ae9c5b00bc1808e2ca7c30b740ad8190a7bf0cfc95853dd8512095a9edc34b1c594f6631b86dc8e63151439853d790c613e20cbc00f032d4ec6015834b27614f5607d8f88834306843614dc78c36371a9e9c301060a46429d7d3af225d4d9601481b126ca1d2a9a6d34d0d694f463ef825923c13a3e3a592671d1d0d561aa80a0858331a416053cf8cde452a3aed29303721d74466475f8506094c94c8204858333ac3af823b00ce08740fb82c1074637f41ad53cd8612081a9e5cdfd00c93a3e91287e31d1d4f261d3830ea78f06c43a653c58de24f0e1d0872e998f008c66353c185e607e29dfc68d0d0e0cf461f53bd80421d4a9dcc8031d1d1bee37d93b8a7770d241a69158a7730b7c34651f1805e0d2418091f09a9f00bc1808d4ea76f448c08890b0a74f08a401593a6a47f00ac91f53b58756194466853b38692151c75484d9081610fc45491f324c94ec69349272a75f044485a53ad80561d4a9d5c30124e1099618f8264a7530bec664443d886a10f29d3c74f08fd4e6622e845707bd4e5e282845d081534762158d1d03214a6e94d82dca3db151c42b883f23da223291fd267247d4e562278880a71b03ec057538b80524dae14493688f671fcc3d952199c16117c14f8ced1b1e4dac90c8bfea6d7382c22f829f19da363c5ff8073080d4d963d48190a3cf0d248f3535f87460a8a9adc1b10f614d661809230a69b1ae41d38cd0a63f13f4204405d806210440b7822d00b94c6e1168204a6170b4c168807a9db3112c9038ed8a60b0e7c0df4da588963692980d119022242ba97cd10d022242b297bc27726014bd6275888c9bc706bc6f152ef8392072c09552ed87e22232973c02d0ea6112c967c83f08514b1641f937ca55716a40df4d25887e3492950cdc924a236023fcc7850ff149266b2834924912e9603b8ba500f94a7e3d188bea49b1034926529d84661f64448529b83224a563d58800a4ff0bec6765257806243e2929c033004e3e82926c0e900f549263f18254a47f1f8c95b523b843e0ccc10d5233a466128290cc2cf1dcd481e0168752a40708ec6c751fda4ae12728f0c34904a93cb618093569e5713ac9298dc89e3313a41fb4ef7844201da773c21b043e0ccc1264ed1860a4bd2734c0311cd12f6e2a38bda9243248403d4eaf9b4201da753c02700623e0a73ac0fb1c56167c06f4e2b800e002c7154e6989d6495c6c04e2b81f6487406f8dd9875206fa6e4c4eb240d3686970817d0a7201ea6cfc5c70ba214226c9c0ad016215fc571443d887a0f7a6bdc59b271935e626c8b629ae3103421f8c629adf08a41138f5e9adb0b3416980b09ad7064c0c74d658062499a537c1c714dd357e919849c9ab70de41a84d5787360d6a67dc21f249a086a673c39b073a332211ec037047a0872645c3ed20ad31962cf81bc98af0d2482a4c5183a607440a44c47858a0432139c3ab0e5909ae139826b06b530ee2a3849e985f151c1a4923e9857151c2154c1da49e059a608c34f23cd3036141908297fb151c9114bf985ba1b7417d870b0d752fd62758bf3869a152491a4bf1869a152491f4be58a5e100a5edc853093d29be3998a6e836b14840da419d83960672377c1cd0ddd06de0e581b697b300bc6234bd38062315a544c1c715111bd639b86f489530c7c2544265839a099232dc1cb0cb52f2611d8d78978717e46c94bc198d235ea42dc48510b51cee15a873a974700c47964ba1866637225cfc61b17812e261938c3a84cf149c13346618906198209cc5350271092626b83e6848f09241e982469707149c6cf4b81866a05f2285c5990a152dfe33a929c96f719d46284b79806608125bbc5fb25891d5e01c8756906715c44194b638c02339a5b0c3ad1da10f2630083c896a7125c5ed4b4386862f0a599c3a11ac9289e0eb927e92430cfc0be489b8916042a43bc1d925dd216e24383e49043105c40987d68ab70f141e9830e8ab3156c2e385588fdb13cc1fb479d8a46183c362477d85820a8a3b0c2d11de51cf613881f48e7718d433146a9a11e112484f460585860e8c10582a28acb0f4c1e682f889530e5c28d81590d320d1e0fe81730616028c3cc4267865e1b12132c3610572395a0dac11b02ea130c0d9c85b0f350676293832f0f39065e33a92da82f715c438240a183aa073c0e281d103a63be40d981b517421cdc2b28265137a2fdc57d8a65068e149c254859702f60db41b4819d032e0dc46458cfb1ae21a143118d671ab602846d0417b836a073c1328bf703a23be44de834709520e640d98ba103a62bec197852703aa29942b28737038a05ec64582b9011603cc3a180ef0fda1b1c2f9826682f706d413281c5039e2fdc0ea8a650aca074c57d81b317421cdc19781d11df226f41a384a90732149c0bd8d6d0b2e187c310873d1ab615c4382847d015509962b281b3036a2e8439b8ef903aa073c0e281d10bc20f648fe818306c60cbc525893d068e12a41c686050d52099439e91e1185e20cc45988bf0cda1e4c72b862f05661c445e985930c963042132c1b5038a06cc5d0856506c647f419781d5039e060c52581d11df224f41a384a9071a) (ReplayFast.packedGroup 6 0x50c2c08a3b148e293409d8e6c813f026404081cb039a071c04f8a0b146e0e04977409f813202040e581c701fe033454c83811182027c13a8c0329162a9c55284271559522e037814103ed2a6604c80810396071c54c807107ca521e2bf81a702860f9a04cd489290e01c4a458143291e02641f1849128c20f34085548f838e5224a438063291604d419a812f18be156c2f18349291b24c4008548ba912521ca4580a700e20cd49ae83e2a91706940d383cd0ba6042aa43c1cd038e521c0a28a3ea5df07340e381a5180606ac08a8143149616045238a4d25de4b0451f52ef8b8216f41da86d725dd52260e381cb028a2a84a43c349025d4e3e0d2938f02995186053946098930e946245485806a4b72a2cc03525e93a962e581c09cd73a941748e6aa5eb0e9496e424186620902977c4c324ba1c0a93cc49107c9497e18783130bfe086a6facb810b9206fa6c0c49728b12e8e11f81f4966f0df4a2e4a93866a0f9c038807500d63682097c12f1d011fe626b814c827f0e041ad82c9027d12b66fa885082cb10cc1f2414586ee4b0209fc2cb00ed04be09f8edb05f6051472d812f00623b540148e3b005e3acc0e2841d07ca318c1f38579099e4e62097d40d0f1a49dc3c28827025e05946af412fa81a49dc413878d0f0a072c0e4801d1d3e12b416f812f02cb12d41f3840d083a3b5427583f6828b04fc76d82fb0ff205940a247a58c020b020b2c1650f4a3b520b2c00502c91fe600387a51daa059620e816509b213b43f3c4090bfa3bba0b2c1cb038e05940f9884f24bd1e965d181f3031b213c97a414598be05120bbcd8125aa37220a2c2fb1d6600bca0681f30ff6051416f82d8828b49e417d813f1db63acc017940d03e6213c18a814505f63acc017940d03e61fec16e8345069a3be477a41458a7a127c25084b509b213ac0a68ed502ee00e42fe8f0f0fce102a09fc1cb038e0bec0a2813f1d021e9472d8673099a1e8498384d902ca1e44371853d0392071c0c647a585d23a7c256d2f303ee3acc110802f281a49dc3e59356813f0e0404f81a486ff132c0a6413f85f607240e382d910021eac09f8ef5069a062a09fc2fb027e396c08886791d020b6440087ab0ff607cc0e581c9038e059426c818d0a7a12ca0a2c2fb05be051472d813f86fe3a040e581c7000204fa1bfc7f925dd051608882df0392071c17d837f028a0504256853d031a1b8c3fe82d8895b07240e384b1095a19e45f383591dea0d3459b437f82220b7c0e581c9038e0bec1bf8a8317ce0b6440087ab031606341a6853d265e3bd21bfc11105f6051c1be92c106fe14f42bb8c030f4a2f9c2cf8ab68f4b072c0e481c711d247ec0c68e3b1d021e9401481f302c10dfe0e581c7096212b433c8be706fe3bd2548c1cb03922a4454986d31529520e00c8744a90308b420887409aaf0cc46ab547f86924cfaa3ec283040915ce38386191df21bcc2ce85730aa551ee1a494798fc620048f0947783d20b6a968c89323d647d401984e906064b4497e5475a68a4cdaa39c1f903ea0b7c11092e4827f0b6409f8160829305240a6857b035551c60a2817c900f152c403546fa40213ac8b0546d8a92456a8cec54b233951ae2a3854b232551a663085f0a5774aec0b5546781ba4aae95580e0a8bf0d7ca2f5465892e19b2a31c5810355204640888cca8c315fc0d5545f864a2052a2ec14115c5516e3fb88cca8b30b4c08554578ce6001ca2084aea8ab19cc258545385b21fec8fa87eca8a30e8c163835aa89f19c434686870a6e0cf4367413182de0054098544d8ce61324257539b88224e6aa25c5730a5216641ef5441a8820f9aa24c3a50621511e29d83430d9d51160ec81d72282510e2f9917ca8830fa465e84b0a87f0d348c1543d85020a248c74c5f83b2317a6e1c7131b8550ee17b81f6a8730b7c5adcb5b17b150de2fe916e913b165444e405d802a017290cc5f9243106d62b581b48ddf1ce43774a898e662a22618c1d918610b0601b82c0998f00546634bc987a62f22131c73504c5503e2ff940ea72f00f49cb473b88ea1ceaa1ac7390e6618e25f2c53917c950ce1408d4ea84b059ca1282d89b1b07646c65431850238d2a17c1d70f5d1ace33886b2a85b17242a9542b86ea0d42a14c7070de1509e1808e92a84b0b7c0b6814ca7ef00bc9fb542383ae4b6a9d5c02f275550862cc8554a6b70d342a4935aa5f71c1c97d541f86064bfaa0ec54709d23692a0dc7070c4d0bbe1778240a83311246615413904e20ac912926126ce504c925528980664a22928d25107ed4fb633893eca81700c4a055417a29e0b047d54bcb89d22f2c24e884f10ae47ac401941326cd5056019828304a1357e0e48d5ea8270b7c16a81f7044248e26afc1cb02592f2e2748d5f249509465e582df05b61fec3fe91eb0fbe09441024bcb83ee07e4110825917960812a08c5290d71503e186829b043d50360e381cb02c1502e42992f4a8134a2c38247b38df61d2a0cfc7b3033d501e25a94058cde1bee91288ad05b61bec36d4eb7860a3adaa01c345248950063838624a7ff151c21653fd859e0432927d24f093930062f387071df21bcc63083c518014fa6344824127d14fee1998310a7f30d2471653f789da0c143a58e0f24ee48940b5818926dd4fd6007932aa7e70a243b553f1801e4e929f7c02b0e9e)) (q (ReplayFast.packedGroup 6 0x1bc5968b310b8617041de83bb076616dc20b8335106a1f6411981fb05064a4c9e48b4a820b071c0e48099008604bc06c80631e620734511810100de2cb40818b4501fe17041dd80ef02d22cf41208105062a2d2c34886a7168e18543624169905e07240e385c30b82105c0a4c90b0c2a05a20a2c82f0b86170420b410581de02640e481c7166203640e68a2300de2cb4031810101fe3cc405b83350b8617041dd83b30b6e090431b83150d224a4c464884b08a60fb45a083830d561b145a341038392071c59885c30b820ef41dd8613020a08cc1418102820b184c3eb87d31026222420a873b1cca0fac59e862f0c664de45a5406381b2026409785c3077a07240e681c70086018c97a8a231e6201bc6c08b2d168a184c0828b3d113635cc1658b31165e05143e988890cc905161de83bb046608d4140825f1bfd041630981cd038e072451185c30b820ef41dd810516960e9c0a2873b1cca2cc431782c5055105161d38335111e224440987d9082a08cc1f681fb16821ac418b41058c26170c2e083bd0c62040e3318145111d018e0318103074a16a40e0410380c6036404c81c9039a071c5118f31121601bc0828103165a05243098615168a05a65a3866d0c8614ec31f86a08293072404c81c701b20734511806f02063cc40978043029207ec9af8b310502391a0a4c1c9038e2cb42e185c1077a0eec4108232828b204c20b406381b20cd404c812f039207340e381490462018c03792f5165a2d040388f310706051470e8c63054e3c747618283166105160a481450392071c04c92f5167a04bc1f78168870718545a386ab187d09060e481c7165a2cc46a985fb0cda2d1431a86131e3905a60e381c903960bec2258e3102d21e4437183490315051697a81448463288c65a8a2e8293136409f80d9013207240e392f51e622cf41f681459c7e04bc06c81cd0132071c0e48a2300de051417d9348828b09dc14082891d723c042fd8d52827f036419a8099007210142058b63081a17f4a248f3081b302640e581c9038e2a0c1d292dd0392072c04c81cd1412071c54180cf150e04bc06c8a85049e2a2c1d280ff038a04fc1ad8379189e0c4c0df83590b5619d49cf413f8392072c04c81cd1412071c54180cf150e04bc06c8a85049e2a2c1e592c0826b1c1c2ed40d98392072c0e68099141203ec06c83cb048103660e481cb0132071c54183a5039a282407f81c506b60dd41c1830f062617fc0df81c90396071c54181cd1412034454680cf150e167c2d58eff152a2a4445b86371e6502660e58099074a15ec09a80d90016001c62481bf17ce4b742e385ab0b5206ac0d383cb07020ddc1c28111027a01a41878145027e2b245618ac7158a2b3424d86d91e2d051603b820b01c104fe097857b013203641d281bf0b8e06ac1e5830f062617fc2d48be716c6001c62485ab06ee0e1403483cd0b964b7409a81cb019e497c45b80730cda04fc1278add15aa2b5c5708adb07da1b5c785413f80d2072c5698afb15f22bfc57e8b010c6a1b4c79940d98af602641d281c501b20cc41be835b027e03fc0e085c7035504fe09a809906fa072c0e6812f028a0e940e2833106b604fc161945100ee00dc01a82a7038235d418b85a90c2e381a09fc13f1495036609a80990b7a0ef41dd83b5039607340218a3f029207ec5498377070a03642bb8a13141e285c5068a2103ba31241188a1f0fa21b5c90f45778c0a2a4c1bb8a4c81b3181454983770292036451f8135013204bc0e581cd041615dc525460595260ddc1e68a3f01b204d42bd8099074a04bc0e581cd146e181454c4a37826a15ec5d24149826a15ec0a48aa101b228fc09a8099025e072c0e68377149a233c51b8a4a949b036451f8135013229340974577819215da550ca3f026a15ec04c83a5025e072c0e68a93079a0ddc9af8a9994963a940854a93826a15ec0a4c1490349293606780c9039615de09d85770021292e5088a0f049e285a51fc1350af602641d281c50702090409fd485027d28ee2f2862484830f4c1208274842308cc3ec88a4826b02641d28335147204d496e8035042228de06a8010842302641d283350af606fc2e381ab061e0e141c083cd0b5216ac2e592dd006a497c03a9487042218b445b866c8af702641d2857b066a28dc51cc1d9061d28de04c857b026a0e948fd92dc826b0e9409a8df48af7036404c83a50af603ec03b81bf0b5205e490e457ba5ea02622bbc8ed049e23ba09dc8f500210366a2c809881970b2c13a409f8ce61a3204cc09f013200d40e581cd038e032c07d8a0b01b20cd409a81391525032e04f8099006a522409d81a7026a050c06c8071290e032a06cc1cd038e036209dd4890af615fc2bb81a3019604ea2bbc5d11702522206cc8d10021032e03883e2813f026409781cb038a07340e3800b0102027c06c8a0b01fe032c54d824f15420ddc6ab938e81b3026404080d900e2521c2bb81a70af60f8a2bbc09901b20204038948702860f8a06cc09f013202040e681c702760ddc1c2837d149a0364521857f146e069a06cc1c7039a026404f812f010204ec1bb8a3f049e28e406c8a45070a29341be8a37034e15dc2138a4a946f071c0e6812f147e093c51c8a3b07760ed408a814302f2291c51a8e6d03ba22e494882ea827717042de81cd038e06940d581150282) (q (ReplayFast.packedGroup 6 0x18fc2bd860508ce193414082891d95193600281d5039e074c1298ad714ae2f343ee91f517220fe4206805102ae01e46f3446787b20f1c15281d103a63c0c2338e631d0e2d5456b8117271518fe225863f1e0518161ec83c7054a173c2f08463039e07440e98eeb1dae3a0c72e844b0c0a2d5456b8bcd022e055c65543bb83aa073c2e785e108c60f641e382a501c638e47268e3d0cc638ba0e2c3bb04b2071475a8e7b06ae186c2e0834923c219e43f086a1244a17dc9b78ece838b0ecc0e28e871dae0964a1341c58c9a0fbc0e28035000e0ecc1dd85db0bba173c1ea85d707b20d5c2a9861b0cf21a842fb824b0a1e07dc25e864f069214f412c81d5039e364412a842f0fc64834216843f01c619143428a3a8c9f3a0c6f98ee329023bc2326c1c5077607540e783cf078e037406f864f0c9a0ed42e785d706ae154c33c86a08d7f05640af8a9a838b07141dec42f079e0f1c1da85cf0bae4cc42a941c5838a0964145c3ef0a7a0d246c8427d90462e420e2c3b30b9e178423283c70efa0eec1ea81d5039e07441e783d903a64b0c76b8e3d08961f441de8a4514321f4c76b844b03a2075451581cf04fa0a2c70a81c514aa024432cc3e5081a3cda0e2cee30c2e07440ea8a2b1bb617742e783d5039e07141e386230c4229d432c865706e215c42fb872b0d9e3bc43688a730e061afc37343bd8fa2112c31785cf039e07441e381d30e8e02e459e87d51c2a185c0468c0b0c46188460b86590cae0ef460947d5889600cc0ea81d103a602bc21783d7240a10a42068051106e37cc8f5807f04423a0c0ac82068fa3112c0ea81cf03a2074c56b8bcd0fa21f4e057842f240a055c74147d183aa295c0e88b550c5e173c1e38e150c2e023466586230c42335c32c865719a60ef61b885710bee198439588870da2487a1ddc3b30bb609642e783d503aa07441e785e107b20f1c23182a51a7e09c41dd8eeb258638f470a863f051a2d5452b808d07790eee2ed82710b9e17841d984631a7e0f641e382a504b207540e883bb0fa23c0c7658e4d1c46112c14087d28fa30eec1ec83c7054a07540e8863f0fa238e470082830fa72d540468a568fa30f641e382a503aa07440e9860504a62d5456b8a570fba02348fa91eb1c2238645bc8e27081a2e421ddc3bb1c82070c78143bd87b20f1c15285cf0bc2118c1de43b386ae0ecc2ed82590b8219e4a1185fd0bf23bac7658f2f0f030c0c74946eb8c2e4dc236bc3451b21190e182939c87670f1c2e7862f0d5617f439785e70bca190c1ec82a504b207540e783cf0bae0ecc071835107fa02842ab86b18de6188c1f243b39c7a38e4719828306020ecc6a746638cc638ca355c3c70bb6173c1e785d706a202842ab85530cf2508a331c28304a61f748f587e303aa074c017921528fa3bdc6f0464386ae190c1ea83c7061e198c28185c08d434dc42ed46638cea17f42ed86bb170a1bac37480a08b83173c1e785d7078e1702321c3c70b9e18bc30285e1016e11a41ec82a507aa073c0e98317089e2b5c5e68cad02aa3a5c1818e7a8c0b0f541e783d9078e1a822edc1d503a20f3c2f083d904ea176c5df80af001a0d5c30286190be2198c35585f90c851aae2ee85e108491a86144828d258519962ee85e110ee1092331c1d503a202bc1ab8619001a18142f8800507aa17841ec81d300ee09142fd86438cda1c1c51d463f8892113c720460586ae173c2eb86790aa60fba036c06d04a50d5e2e785d70aae0d5a2edc3d9079e170e21d82748b830d449f245bd885e2ff22bdc02b005239ea2bbc22f045a3a7220bce0d0be6387a20ac28116f10d5e05083cf078e0d5a1f7c3cf078e0ed21dec3bd1e0639040e18ed6877b0f540e783cf07b20f1c0e983bb1dd64b0c71e8e83089e0a349028ad702ae2f321ddc3bb1c9a38e40d4c283089206a21ddc44b038606a41408eca876b0d4405043b3800247ba1c1c38308724e1c1ef438389a213541ef42cb867e1e02154cd630d9d09062999220846b04fc10f83a906b508ce097817c82d307dc64881f8828b087c01b824c827f0874161821e827318649a0412f8a5e14d425741058a6a51c2081c2cf021d03fe83d844920e903660f8868c81af0f0c1e082f881ab1cb493d872a8193050c3c040998a8e152c8e1406381b20cd407f83a5061e036407f83a500c600d419a809900de033c92f409981b203fc19a81cd039202641d28a3900c600d40648011027204bc17d8a2d01aa368492f811104ee036c5f381bf145604fc517859f1462126c77d8e8b07e250341a493a30f21035607f83a500c600d4064820b255503260fd80d901fe0e940318035016e0cd404c85c3077a0ecc2db81c9039a035406b80c9144a497c5158be7037e28bc03a85ab145228cc1f6863708a60a443fb884c81ff018c06c8335013207240e681c70086288c798806f01f603fc0808103074635cc59e810503f6363c18981c9038e2cb40a2866d168905261f68414828b1a440e481c70b820ef41dd8613028a08cc44487d51cca228431886c516961a9c5a341058746351a081c1c90132071c06c81cd144601bc5968063020203fc79880b7025e170c2db804302062d140828849029205a434883151b1e19b20a4c335070605243368b41167a18bc118c3ed08a505a608288c7038e072404c8043025e036479881cd1446) (ReplayFast.packedGroup 6 0x74c0ea88b50c02092c0b543578b9e175c30c855683e307c414543178aee37dc6f582291bdd07c60f8815f02b24b1a0f8c28b039e074c55e8155177105ae1ea83c7062e173c1ec872f054a105c0f883bb07ee0d5c319816a877717741ea86cf078e173c397828b077630a46588d41189a18cc3088f1e877717741ea86cf078e173c39781cf07762f1c5f68be90c661a4c79743bb8bba0f54367828b03a6055c3fb83bb1572184479241f18516073c0e981f10d82309220bc5e107b219b20b5c28b039e074c0b5887686af0a2c1ab8eca87ef0a2c0e781d31852057c0ac8ab486af0c2479741f18516073c0e98c2502be0564557416b8516073c0e986be822f11246bb40898a8a10aa043c28b039e07440e9891511ce0554485407f8b820f541e3807f061e173c1e785d70cee0d441ab80a109920fa421780870bfa140c35d8ab70dd2003c3f74087879e0f1c1a880a10a7a01243b0922280ff07642ff85c10cee17c430c835680930124026c43b109901260f8804d003201fc024808902d501fe03f804d03e20fdc043407f809a00640f881d700020a2c0ea81d30d42045c45a8c690fae3964264933107ce10bc206876d04420f443a084491ce60fec737404d83e2075c00081d503a6105c08b8e03116a31a43eb804d00fe0fec26493311c46119e1f3842f081a198a03fc1f1082e074c0ea8117116a1f5c701828b07aa0f3c1ec83c71c36221c275807e882f07440e9857a83e3105c00c801b07ee395208bc5db0cc9021e00c80131bca31a40e981d5116a398c14585dd0b9e0f541e38e670a1213ac08b830f03aa07445b6808714bd045e14581d5039e07440e9815f14b6021c6e7407f802a377c6348e1105160c0400a8ddf18d238441458467006a06c4700404d9c220fac14585dd0b9e0f540e883c703a60c5c714850f09e60c245b6811715d9012602483e7009a01fc26b8de480ff22241f281d503a622d4634888f00f200d403f86a11cc6396471781f10896398c145830117a507c63508e630516136427983ed1ce607c433b8bab096522260ea81cf03a229040438b3883e307540e781d1167a021c522407f83a6075445a828b0bba173c2848891141e074c0ea88b500fe223c63481f118a101360ea81d31c06377c35088b5110d01260e781d3009a01140248aa2910f0f1c1ea83cf07b2386c14585dd0b9e142470c84eb1135022614585dd03aa073c0e885e10032004c04483e1141228342128c69110e1a844448e58910f0a2c4438a0f9cc613ac733488798d207440e9814b02a2001c74d81f183e200041458a0f09d6221c75f4a0f80020a2c4438eba941b07540e881d3116a379417b815094130f541e3830f18d22822044c1d5039e07445068a2301122cea506c1d5039e02440438a4282d72244009801903aa074c0b588b5141337941fbc6a10b8105ae2068001051617742e785e10a1210943508c691cc6396418083f718aa05aa44dc28b07aa07540e783c703a6292455580451bbe31a41878e1106022f8a448c1d5039e074452480871681223e0ea81d3000e01e2444c301166a021c51e4887860251ca43bcbd102aa2b6a426c1d503a2001405a48498a964d92411c4ed1c1d204e93391f6900b185c9534761851600bc0188eba8d63370c3a443bd8f564912145c3bd051519169748f188af70bdc975428b800a0d5c14586b1274a0a2c74180050bba173c1ea85e10c8a39440408e33104610a441b883f23ea47ac3aa87610bf617e42fb857b1cf63a1c2328e970d9e0fe414092ff0d2e33523b0ce330b9e073c0e885e11d2211a41448bcd16aa060c12b46b1801a3942322c0050d622012145c64505163a0a322ce0906ae3a0c00281d5039e097c73c81d7144e18643838e530c4e00643f7876d0c8a1d840718e331046204a1aac55706a920be26494549047112c2278e870bf23a423b6c00503e91a8608886a0812f1db404b4813902620863a992ce902707540e98021005a379c45a8e868fef2bcc0ab8d40809b07540e781d314820134505405b838a016a3eccc6b1c211f5e70c80191cc51f56019874f16f11f4e22793fe8f03097c95945778f0215dc76247d1988a31b40608bbc8f03089c721477d8f5249123acc42f242d1ac60408e5082670ba409946ab85024c22332c6651bc91a860e881d30996052a332c0131c05198e22483d08c9f1c1c379463fa68a0b6a233c1d503a6119c03b45db802a00646ef4005800a18fc2ff85db06ae193633a94228c7f0d5c2e08679000a176c63485cf079e0f1c1a883ef0c321cbc33286b088c713ac2798f1287df17ec37543bb95e62bb43498af6876700540e2c7650e89001612c80051d6a39ec0e28ecf060a3a4a0e2c0051cf63ad41d98ebb077638e422583ef0a7a0d249e34005838a0ecc12c85cf0bc20f1c0028e831d0e00cc3c08e9707761df42328e330502112c32643bb8766173c0ea81cf0bc20f641e386ab0bee118c15280e2800b0ecc2ee85cf000a0eec28781c5001651342e043bb8bb6075c5cf8356800b0f541e3830f038a002c2ed82590776314416f81f10602074c00281d500ee4eac31f947f1be518fe0ea81d30c7e293c0228ab88c7f07540e9804b008e2852302c42f1b21119e1ea81d507b2074c110824b1cc21d621ddc1c5076609640ea81cf0b9e178423183d9078e0a9407180050776)))) (q (q (ReplayFast.packedGroup 6 0x25ac47e891d02b204640ee90aa921f075c52081b5122a243c489891f03ba22440ac90aa9483075c47888ed11fe22440ee90c5240243024bdc5c7001201f403b849503e20c6c04280a9014e03ec54e800f029a2824004807d0086076420e8a3f0a1a29044bd89a5132223f44f3891d03fa04645214a4183b2290448889151226247c47381fd1122290e0ac90ac948315ac0da88f111da22440ee84a6947f255c47581b5121928f60ec93fa946716442cb89f28ef71dec45a4a0d83b20c523f2c34912e91dee3bd85a90b3628a43f28a0d147e0a04141909308b64292506c7e503b20c542f7800f0ef616842cd84b30b5228a41808a3f134e0a04275909a8fcb1f943bd846103b20c542f7800f0b42166c25985a914520c0451f89a7050613ac8ea47e58ef611842e485c707aa16a42cd8a2923960a0c51f477b8bde003c00481d90bd228cc2058a0d0b3e16ac25983150ef60c044d389a313521f942a391c08fcb0c0451485ed0bd213ac22491d506921f9432e477b941a28cc3bd4a0d8bd20024519840b04ca28f45069128947b0024006826501ce09dc51e4a3384ca002400685990b4a039c13b8a33147f076418a8a29060226a449781891c6928ce004800d04ca169407385a30b3217bc2f68a330df21bc41ce8d5a94670d6489f859910ee28a2132ca290bde07642f685e904ca16642d18a3304ee0a9c32982c705460e7437c8a3d10ee44fa51eca2906024d22519c2650b4628a40ec85ed0bd2197451e90a5050628ca51eca2903b20a04519c8b5062a0c044b9426584ca28a42f7800f001217b42f4840b21260a045198979089e472c32e871b0b3a4734259897f0a8a4702519ca2904ca17a4004840b21260a040ec82a7062a44a41808a330b3e06c44974a33945217bc00785ed096626a48e085451c6a47341a2871b0df1099651e826503b20a9c2f785ed0bd213642cc85a50b46194c16382a3073a1be4519844b1b4a24dc0c489b6946728a443b90a884cb076451e82a70c5e17bc0078a3f0896099425989df0a8e076418a8a332261099622582770066160c51481d90a7a16742cf9265085a279449b838b106e20fc3999293062a1dcc8f58755119a268c0618b7904ca4ada51fca3f213613245044a3f83b20c5482f830109d6269a51eca290bde003c2f685e9147a0a0414190a50cba1c6c2d1859d215212cc82f834b213615147584a3d8bde003c2f685e912f2112c22490a50cba1c6c2d1859d215212cc4bf85452135287e2f7800f143d28de17492e494670c044d14a2983ae455c510c5f32365287e298852b095d285e2e380090bd2102470e85a1142b11540f84a1388760fa2507c54706923472506c1d9222600cc88f81d7220a002400680e701be09dc44d87d527aa3ffa504c5ef001e12bc2cc84b0940317bc00780090bd213fc205859b096522d60eb91050be644da3eac227002e1f5244dc25f00364da23bdc1af223e075c88285ef001e167c25991310a8e0d240c887ab28f511f623e856d01ea1c0c945877a9123049c09088e6911f003c004800d137a0614a46488992ba257c3078950910f271431b897490ef152c1a789bc909b1f8c3d5818e8fef075c3f4c37504e91f6609081748faf0dd41a883c504e91db601781608ec3151c8d7441387da104a3a0c80323d9171e2e3843707d103e602980f88ba7010c0b945c78ba6171c1e7456583ae1592374cfa306063f1a362c32d0c221b12360c2bf01ed1afe19d92e08d43044426580048ccb2f7c32e46458c022d8c78785e18b3607c22efc7fb109e489a2eec4e90ff620048fa88550c8916062c0838515c5176e2d083e5090a0d522ebc4af1af612ca2e7c6730b831324002457b934600422bbc44b1185001600284ae87b70fa41f3842f07b51536005800701c10016002944088c700149e5443d800a51421c1c0050705105e002945687ef0014a2543df800a355a0b4c00502d108d6002823487b3001421e43d5800a4e62135c00504d50f3e0028f1484d3001413443c7800a32f21ddc00519710ed60028c9086b700146ac4357800a3522032c00500c90d560028ba6862f00142a6428b800a2aea13ec005140108260028c0483e300141ef41d5800a0d6a0e9c2cd19e107462a28ec6839f4c8c2ef820882a702a478d40a19b6a36dc36a8d66811b112c016827c810f18646c6407f8bfa1ad2002c5cf079e175c1e3800506a9013652d8b6c800b01340024049889610a2002c0870992021c25a800500fe17742e7850f00920a2c0e785d703a6154c0468f071dfa13b49928547163a054c611408d80fe0a2c23180310b9e175c2a980a1068a012493387450e961f8c8fa923d093a0a2c018804903aa073c655843f10fe391407193471db9021e03f85dd0b9e0014287808702d60a2c0ea81d103e23c1c77e8e1909da151c7868a7b011a2e620f8c28b00fe012401884630e8a47d4145803123c905ae33c84aa810f01fc2ee85cf0bae0f5436785530e0e1fa2002c3cf078e0ed42e785d706ae155c2a98679000a4a9c2e785d70aae154c33c835700fe05ac28580050be210041f340058b9e175c2a986a1078e01fc1ea831303a6075445a828b07b2075c00681d9010e0edc0028e51062e1f64180894c82d70f1c03f83d50626074c0ea88b507b205ac2f881d703b20edc18b81f1129905ae1ec807f07aa) (ReplayFast.packedGroup 6 0xf4c1e1845b08ba0a94086898711ca07f405c804f1ead053642d808e8137171c4b1885b0411023e36586cd0b8e17bc00485e906820cf41e1808f0b0607c404d89550b2616342c3896312b2256c39586df0d1a128c98b850681371b342e3808f0b0607c42db85b50b5e1b2c2f780090bd20cf419b831b0786026c4c4898f0b2616342c3899b132626543958b330dbe1b444c5868d13320e241b284a30e06141c45f84071cae125415d88d681370f0c19b808f079605342c9809a829b268c16a8351136d026e19b83410d96023c36685c70b0607c418d8343067a026c1e385b30b62161c2dd8495029a0fdc15d811502ea1e7c3ad844d01ed16ee04785870b1a0cdc1a086cb0d9a171c2c181f107860d0c19e847b01360f1c00780090bd2101c2dd87f911b916ee2f789a91362269c39585070dbe128c34643c780aa013c07685930b0e053424a810f13a2272416a8b331365053646c88e511c20b5459988da81db271c24a88de816308b4181916e8137003c004800d11e623c447d85930b0e24244808b3301d9023e0eb834307960f4c04d808f119e23ec23b80b111f205342e188ec835b014c47b414d8686023c04d88fb119e11dc05888f9068223ac19e88f1066e23cc23d86cb0bde07640eb81dd029a1a341f088f700a616ea0a6c3410686023c475833d11e2077412c809b119e003c00683cb0cfe053447e8d930b8e075c0d688e71122022c7f140b186860d04475833d11e20cdc47983cb078602c40078009001a1c1c1a980ed85aa04ea058c8cf057607340eb831b07960f4c483873506d615b405888ed04ea021438288bb117e1d6c72b80f5071e02dc54e88ee816310bc2f682590c55023e04d847b0d9a075c1a0833d06860c6c1e583d3121e24444a5895511a611dc0588275128e0d9c15c83c712a6023c076867f122503b64a585c7001e05344ab81ad0a4204842b3890d1c0a03b21e3c5c7001217a424681f1084a0f842058957078e16942d1852112b6249c4b1855f14dd02c61a0891112aa026c4698477016210ec4a940b1810a0d04469833d12960cdc4a681cb001a0c6c1e583c3085e02c4489867f0e0e187c4ab835312ba14842b3894f0e720afc48c491392462582488c91101360cf419b83cb0786013c48988d892470dac2b689a092330e24990491391ae0b541a888da9223243c04d800f067a0d0c3fc83f68bbf26a44ca82d513790fde23d86cb0d9a0d0419e833706360f2c1e183f70cfe24640eb891111ba177c4d281211ee608a47b449118b8e07644c488d7131e24444c8847705763e9c7b58521060a046c0b989130f3e06b43ad921287ef17bc34684c907ed24664a6894b11bb075c2ef830311ba3e622efc1d903ae3e341748f6a87ef07640eb83f7084a177c2e58fa71f3e3e347b58fa10a0e0ba4274899287ef171c2f780090bda17a4205931707ee07c42d285a30de20d4c423879b133a0554498490f813611ec36580090bd20d0419e8337080e0f9c26b9333123225443da890e9233246402a805111a524662f48009080e243e48785df83ae24442ef88dd05d225341148f728bbf3da47c88f991f2a3e4c18184e925a2177a488c1d71312252c374830304523e62487c1d903ae3e342f98fa291bb0ba41818f768dd307643744847869a0d247da47b5809e015446e479b9f1621dc7bf409b801e0cf41a187f901351d5e2d186f08b773e641818f8c89530c0418190b6821f253402a899e813711ec04d849107a610ec087409b81360f92229c5f31f7110c621889a702aa24ea218c15702b224ba04dc47b0d9a171c2f7800f0012076400685ed0bd20cf41a183cb07a60f0c24a81f1021e04342128085016e0fac20583e90b3216942d1867f0de2039c1a982a50c5e2b8c2548431013624044748189027510c64ca892d0312262a04dc36b0eae211c2298705117622f442087b50136246448d84710861114e2dd856d08a6274a3abc36b25164a3c382809b0ada2462254c9431386060c491447b8d961b342e3800903b20d0419e833706860c6c021807700fa12540f88583121e19fc23d875707c2132426b850d095224443cd89f1120e25840ac851b12f605cc0fe8799130a1edc54e80cf016e250c1c881b88f37002403b83cb07a60dac4c6879b11f223ec2b68471132e26863828431108222ea4cbc5c703ae021413a81ad11da024c473498d8b8e075c1e583d313ba27542b684710e0a22ec4208431010a09d40d6896d0126247a3cdc04303b20c6c1e581590a3625ec0b9879b25161c142b685630ae2254c4eb891903fa37ec4bb80fb1539244647989a1135e269c4d181cb0ada11c439a836b0a36502440e44a98b8e17bc2f683cb0786166c2d485a70de20d4c571898d095224544d48185125d12a62548910931b034c54e4911922225fc0c2892a895317b42f786f10952256c4938189129d12a60ec81fd28d627ec48084a913d511ee2e3800900fa01dc24a81f10636252c4cc873511e2072c4c48583008607641f0841d09922634286856d1326056428d81730ea225ec43481fd08e211ec4b8898f0c96265a4bdd10b222613a4886490f8d9a0d0c1a086cb067a0cdc48783e892d723ac0fe88ee923b259c0528914921f003c0a685c7001201f403b849503e2282402181d706360f2c1e9897b04ea34bc20e8a3f0a1a243c4f389a51322)) (q (ReplayFast.packedGroup 6 0x17a031c0051daa018c6f881cb00ae3b6c74084d9038e008c0b1878d0ec6017c99940978cf21a82031c0051daa015c76d8e810a063bbc26c81cb0392071c03181630f2207cc3ca86e30ff6225c0c5834d060a0b6477a869d05be19e435e84c90d15018e0028ed50072018c02b8edb1d02140c77784ff09f600bc0148eb31c761804676821f047a087414d872f187e06fc04b82cb00ea01bc0d18c62812f072c0e38a9f156a1a545584005895a384c20180571db607240e683e9085e00140888e5b1d0200640188096800b015c76d8673000912b6509840380ae132476d4057895a015c76a84eb1d01015e0e581c71d02015c20e841b1be2008c02f87670ed21c4c93b816302c2136417d80c5025b0c0475940c59d0237c401181cb039a071c5b185eb199210fc13b87f9018a38ec06d93df1415015e74087e71be2015c1e484d90259015e3f38df11d02015c77784ed025b2b341f340579d660f9c2fe87e71be23a0425a8acd09b21024201803d087e38ec02b8e5b09a213541808abb1dd2116c50a40578046072c0e481cd038e005409687870eca1dcc0f98057018a07f43b64acd896a008c0e581c715991f9e74081c700721f9c74f83e707ca1e9425a85791d662b4477785fd07ba101c42d835695a313b492793228fcf1f9c1248e5a959b493c0b147e780723a040e581c9038e00742ed8eb3005e4c6425a812d0f0e07cc0b1932309b21f9a2edc3c90bb6318a564c41d07ce296c1f24061a5a6357a02fc1cb039a103402f8ee1044208b41178eb30f6a3a7a02fc0610002017a256c1c9038e151c256888c946f009451b41a3839207340e380db052a0f5451181a303a91fe624587f8958b13a424e4ac38ed249dca064abb805607340e3828d24624a8c062421b89f607c2109c21d03ee086c10981f495730d249324aad8076503a552c5ff0c992a8e2cc855695430d2c99f4a9b8bb22b4254cd275241a39c254bc30509da4aea549c03324d52a46190815902e11c0e381925d097d0ed61ce83b487bf0dcc1ef4a8b8b1a146c0e5847307da206c43184f4950b166c24281f094f716841aa4a75a4ee4894a124a738a66504252fc411198d296e25a842f255d295e1e083cd054526862fb89a094ab112c5c8413183f207d416f822102624b54663487590ea35fc9b74a4f802217a46ce83e6949b4c542288d9717211fe60698c4688c70b0c12183c30545117e22f87f916a62f0a10ac1f700fa04141f342138426085423145eb8c0217aa525c3031b4d092e19f824a949312342124a4590ca231a2bfc57f0295290e9c8814a9483040406f4a3f88163c3c10449078ce6133425748f9875a241a40cc58f11f1173640c808b0b9927561688b66938f508c13a49a18e2a186c32a49998e6a0e2c9ba4997863e07f41854991890203da118c47304611e0e0e5856b02361e0a4c6c73306be1b641ff42118c220844362405399c6014c309929c8ebb165c06086370eb925ae949945b0521141e39d80c1072a141a254c3910b2a06e2147c4a9051e42b24adc3ab0e5518a63128f050c51251e1818a3692630c0c93845419b521504241417b86e205ea491c593123311cc43840ab839215c4055883292270b446784911870a5182194c3290d8d03de05c82b301ed243e0aa832102e5147e28f8c38921b16544214343868614ec95849078b5606fa47ec49102a523e634c870e91ef23dc47c8abd02be2ae247cc15502ae313247bcbb9152e05645d742318b1a08c2360c7391d81120e24186c08fb30c9c3ec48ed82ae05ca25dc8b910ba12ea473c6cf0cde1a3246ec5630e09235e123824b0592289a467d077287a45ea448c28d0506422a442c373073a07523fcc45f17fe382a3dac03f0c02086c2f581f703ea118e1d184628f3f112414192648dd30c242798166882f132420b46cd9da24dba365c6dd04ae1c2c13b88b68b7715141a58d31093e21443ef88ab27b2095a2dbc537090e07c22dac85b03e106b63da81ad119d0a3e182828e821f076408745b3934607f44bc45af92d623ca2c3c6490549141e44281b88947002403b849500f911ee477804f11a90f1e8ca822f22910d4e05e80fe866f124424a83e4821b123c24983e48137234c004807712aa23ac4a6800d124e037c0aa80bb1ea5023e2e385ef001e17b41a0833706860f2c1e186cd0d96023c04d870b021a253447583c708f607c42cd85a90b42256c259843112b21a6488f91310692126c4a7895706a619fc378447b8916121c22ec8d307ef01444a843c786820d0c08688eb0136023c23d86cb0d9a171c19b83f703e211bc24583c7090e14944a843f791d625342d485a10862256434c8f88878f04341a088d3067a252c1a188eb011e17b40eb831b07960f4c244848512ba0afc1e382750c4a021433f931d0242255a1e3c5ed0c510436047847b0d961b341a0833706860f4c42d810c821f0c141808fa6821b171c0f885a90b42043447988e911fe057c1c4410d8b8e07c42d085a908620e240ba804f021e2364212845d021905d60ec81d702ea3e121c4c1d903ae02c437481759ef608a47be40b183b2075c05890f9029b08bc88740b1844e02c204dc08f08f61b2c3668341066e0d0c04d814d0b8e17bc00781d903e208242cd85a90b4224244d884b3086227cc0ba842512f6274402a83031f1105d62d4894503b2) (q (ReplayFast.packedGroup 6 0x178a36ac31f07fd154697d86190e0e189c24786710d0e15442ba81f10a5a4c1c2a9467b8ad615a45cd464b897e216442f8793117a1bf461381991b89178e33683c506a1157e30c87070c4e2ccc3208c008aa34fb417a81150c321c1c31386710d0e0cf436881631df20e840ea86690e5e1a9435185f104cf279c4f8896d06de15a4381417184ce149c98881708a1f166428785d10aad139e2a38ede897715243d38c0687931abc1a7884c816b2efc21d880904e21cf41f48073175a02d2082c33b02090c9e17b814e85d70a0495b802b2501093e279802302de104466087ec841b0c0c103420ba3d611fa0e9c70707ca4bec0e9862483d30f6c0e0c4b51a6106ee06f8dd901c103ce33b8bee814f002c2e740a1a16221bc85b409d85a219b443385370a7614cc29685130b9219ec30b862f06821e1c364868d27da1e342f386731436027405080f303822b945828b211cda15a445988bd0f2607a432580a715b606ec58e41e98e661974585829f1246071c9c48aaa83830b4407986170a2617242e8862f0382327468a8d87024207a432e8d990416350c106855f0aaa36f2106c39308e6164c19381cb0e661f645d987a3060a05c20f4c32702420d9c0e587330a26192c0538ce51b7a0e5c157855f1cae218426141c183961ccc28982d10ad21e546428cff06de1f3c45988bd0f26248c682864b014e329468981bb872e1624369871081e7371468b8795164502863c383410cf60b4433688670a5a14cc29d85370d921e3404e85c927da1a342f38a1b079207ec33985130ba218bc050864b04160a7414f81d506ba03cc0dd81c103d215446e841e983961cd42b487cf0f2a07a445e8d090b1a24620e0c1d506ba0704106824f0aa2352a127c733039615a43e78795117a248c67b420d9a5a1e5467a41c18d320e4c19081590366204418541bb8376070445987cf0aa22c920e0c7930366154457741bb8aa22c9a0d9c69909cd03ce0ea835d0abe126c07981bb0e6606cc5838af516221a641f691c0836707040d98d011516341a0e0c15702b207045f541bb9aaa347c5958159036503ce24d855f041902860fd85130b9218bc45b8a15014e02842af849b01e606ec106c4bb11b907a66818795161106ee24d855f03d2340468f8ae70e66072c10685e302a22d940dd420d995232241068cfc83d303cc24d855f03d20c4c1cd83a5049e072c0908327036612fc0ab885d186e2f541578790849f2cac5708aff041b093c36c91ae837706ec874840f21bd06ce0908327097e06cc0b841e98936157c5658ca3191e072c09083270e6606ec25f848110c229443d1882d178a0e9406881c081e70d740ea839b01e607a41b3835f191907a60798c8906c233f2079c36f06d60d9464040a1814203cc1b7836b190d03ce64f83671a3102860508b8b19d22c946e88c9f1a320e5c15781cb064e1ccc079929103d20baa050c5690e0a22cc3c987f10142329c68d8c87072e0abc14880b7153502863ca8add164e0e5c2c787110daa0d6457d409d85a219b42e493ed0d1a179c50d86730c5e027410580a7041a29744c68c97162e36d46868db719ba072c39a83270b1e0e5c1578e5707fe22fc050817b0bc62e5252eca5d19320d9c6874a5d86de0dac641498d94ba072c4c64a5d963629e458c498d931a326c6dd8d1119c21cd446e8327055e22fc52e8e56931b1614168866d0c5e29e464c8d0f19be0c9c1cb82af131a35a41cd831294f31614168866d0c5e1b4c46e88b30f261c4452ec387062508366d88c951a1636cc58a8cdb1b5a0dbc0e58327072e0abc2c486d307fd029e2e485d10aa10276168866d0c2e18ac6768a15041a07e41268079021602740538c5f02a2044a522c3ed0176424a516c15702b22f8250dc2d10c92357450ac1f90289219e168834110cd19ee168866d142a19ea433c8670d9d285616883411c2e219e33788668cf70b44336867b0c420f8a33dc3410cf614cc43386ce828b0514122479582420c9c736836b0f2a22e40219291049a076c175486f89d242ca3cac795253e39b2435c1cd039228b2433c5f70c2e4dc496f8bee90831c5c38d86cf07a619b23fcc3950eb9117629b83e6813705b422e809a8fcf0b44122477188e61ccc2c987708fb31ccc2c985c48f2b14843ec47918e660e5c07943ff8e660ffa3c6c34103f209123c3c61d0cfe0fa23b8c5670a3a21ac42088668edb29e45238a1b14ba0e5c0aa875c8ed3089c1148fae8ecf0a0c1469054878f1d8c1e38fa48ec7089c1148fc48b9b046c54844e78726139a27bca4509ed13460fe896a871b1ccc1c6886f28bd12b61cc870e8807172c2ec85088597123c0f842b9885e496211ec0191e8508760158f588347166c2cf80e682c719c430c942882c300c43f6413f827e087c6fe8884825b0ae42e640c5869a152c216883b107e1ea491293e1031e0b6c091875280c709c421a92fa80c3121c24a80de80bf19d42f885fd0849015e03180051daa015c76d805f007210741ee83c9080a17f42fc8e811d6610fc98c8eef1dd2131c262830907aa2aec71d405f9d0237c40e581c70046017c3c68161025a071c6f881cb0046017c3c6816105f61dc403180051daa0f2420d80c480bf058c72d8015000a3b543b1878500be01820b1c02300c6001476a80571db6044426584af0cee0f9c77783051586) (ReplayFast.packedGroup 6 0x189436484c103aa1c640b1854f0de616642dc85e90b06172c6189243118215d4542839f110a0f7c1c386910da2013402a805f01b21c3c63c8ac118fe31bc63d851b03960b4206cc8c5118e4a2c3a885bf18ee0bd455f855f18a5017e6398bb7187a1fe463340558d221b4406c81cb0236010c02a804f00be23f45348a6714da29ac2d884be82370cac08d815302e61e643c9870f17da0d1c5eb41538a36148460d411b8656046c0a984ad118e1d440b9851b0a4236520a9c32b1b36336469b851b068d046e195811b02a603040dc87bb0ea220340b989970a36148469c415396be33cc6708cef0e6a148423a8782823712b43fc88c70ea205cc28d852119b5036606c8a83150e2a343fc8a9481b306d406c8ad916361fe455440d9839215ac06c81530236145459187f915b506d60e48b1116262b5c5748b0f06e218cc15886d482a711d459487f915bd046e2b88a89165503662e18aaa809b4fb433887070d0e022c1bd833d0c32189436484c103aa1c640b1854f0de616642dc85fd0b06172c44289a1118215d4542839f07be0e1c61886910da201340e480d902a602a40858043161a02dc47b811b036a13442ae85c395662abc55385b188ea1902268cb23163e2bb456d8b0b056a18d4268455d82be14545748af515e20b4623a8570836b2bac58a815f1551046e19581b5145a306c0aa8d3881b3022c9f6837b0ce21c1c343833d03aa186437988c1073e0f7c02681630aea2a14442811b0b86036447b83e7084a010c168411ba7da19c43838687067a1864379888501160dec0ea839f1182058c29e83df085e046c17b85c28237038c1a282590b62046c6c890448983022c1e286710e0e1a1c36486190c4a10dc21981f10e2e50ac37942d1855e130419581b48237038c16880f9055e130437e811b0c961b62168c0e3009a0b4435180ff032a3f7c7ec879f1fad0b461688b0b0aba2a9a168c2d10236365237ec2af0982046c59e8a2b01722d5236ccb3101762892351c2af0236130233dc5f31fb9192e15784c1018202f408d8a228c8314542b845e38172427a2e6c1af09b210c40af88f28b7f15a437e45718e6a15a42b845b9867a19c40ea83df0742058c35d86cf0ba250b22d8c37b04e20be22b8c81d0acb4a2c37e455f8a2a1732029c31f03fa014a2a8c66d0bb21b3a184c4ed0612269a260c4bf0982303c05c8ccc898302ec05e8bce897f29c43b68a58855f1d1c50c8a0b0182284207cd05d20a6415c3cf9054809b0134529815f02b22a0a045d2fb01f20abc30c87070c4e123c04585e90ce21a1c9f6833d0d9e2d9c1e2936d0de50bd65c78ba916922d745b983930eb90abe338870708ba1a1a045d2fb01f2058c9f687070c3219c4379837301161264157862681f34bec30c87070c4e123c338868727da03e42ba84be81f34bec30c87070c4e123c19e86711df20dcc1d081d50cd203e49e286c905e9022e97d86190e0e189c24786710d0e4fb419e85c70116058c77c83a106e6075433480f903e21b249e240f98b922102045c6710c3203e42e3808b09b24fc425792fb0e0e189c9f684c10de60dcc15744f789e646fc8cf91f1230909960ec826523210abe2478351055e178c1ce88b6898319c430c92fb0e0e189c2478687097f167422e81f088e7456c1b6c5f3237903e630c87070ce21a1c07c86f70de61a8c2af40f981f21c1c30c86270bd24bec247836d078a2d9ca27824886db4db49f642d1823628b2157c5750b36154a07cd3ed0ce21c1c3438373067a0be46b180f8836744a4225905e825b1a6427b81b281f34bec9f686710e0e1a1c30c86270bd2123c19e86cf13aa07d2045d2fb0c321c1c313848f0ce21a1c9f6833d025a13042ba808b03e21674379837301f217a436789d503ea0be2133d0cb21aa43ac3cf90de81174bec30c87070c4e123c338868727da1b44289853b0a5a022c1e6837d06e619b437986410be2279c13388ff0236247a045d3ed0ce21c1c34386190c4e04b4260833d011603e69d082f8811719c438386870d9214b429b853b0a264bec2ba86190c4e123c9f6833d0da2157c3798b030116075477983df110a19b41cf862f01f236c46d98c9519b6360c58a8b931b2a34e460d8371055e15c416840f98cf6192c07c8b9b173a2e1c5478b5116b22e345b68b4106de0abc168c473064229ba07cc1c902362c145918b2116161ccc37e89231179022e15682d1058e0b4c2a8867b01f2361c64e8b2118ee29f45cd832b00aa022c1b6811b105103e639a86fd117222ec45f885d0eb612fc07c8a8f16a22d345ac81cb06de0cac72b8397173903e608d8b05158e287455e808b090203e22a8cdb110d636cc64a8c7119b62c545c9873506de0cac1cb86e71065130619e86190ce2058c77c83a106e6075433485650be21a8c36785c9278904b697d86190e0e189c24786710d0e1544289812d02c6210417ac5c703e104b62a885b90b62144c9f682f5022a4bec30c87070c4e123c3388687067a1b442ba81f10b3a167c2cc812d1b62306c6d986fd11661e4c3678691095904b624785130aea07c42cc85bf0b721b4428e8521025a1bf445c885d098104b619e8d87193a27c45908e1700be51740388043173604b453e4551a7da0bd408a92fb0c321c1c313848f0ce21a1c19e86d10aa2092470b87170de6058c2cc8267173e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76418a82d1056e17bc2f686f30d0202844d889c505aa266a050c0cb000a076418a82d1056e17b42f786f9050a1bcc340808f00d6003c34c867f095e269436781d9062a2624007853b04821734479812101410c46210816485a31a4c34b89b0856f281434c89ac850b00242f484090a6e0a12145d27901bd088e24b8652839700cc0a0d26728f504160af830113760d24a2240cb809a17b42f7864f068a050403580050da2072c0a0800503b20c5403589a70b9a04144c481d71452032c8a582e909ae433a065c06b036200140ec831513620e6451981c70da247c471a827704f2076418a82dd1c5a1fec8f59357001200340eb832503c60ffc837835d06d20d9c06e8967123a032a0e5ca3303b20c544d884ad11961efc1cc9113223e06e405b828102e625ca0a0c06b038e00140ec8391028227cc0af911305fa072c111896f223e075c882825b1d321b443838a0706de1b9c37f4223a23e07648898009001a075c1ba942b07860f141ce8275130e07f4140896320be374c1db41cba23e0d244e24141946617bc0ec85ed0da212b446380ef0396444c88f814105fa0d2437989bb0cfe270428c86c2839707640eb815502be0c0447f914b020a072c4c94141946612b446587bf118e1d441c881d903ae444c88f910503720bf405b8281028205cc4b881cb85d2135c147417383b20e7452b83508283075c1b9810506a20f0c1ce82f912fa23bc08a882c80d700140ec81d70da224ec4a28315125e0e4c34c8819118e1d440e5806b11d210c428d8321152205cc8899105022a089c1748927125a0ce41b982f880d700144a2806b1272072c49d86d103b20c5449783931032233434c87330a6a04144968223060205048c4828502c5088e0ec8315125e0c740eb8e95222644141728e57223e09e412d8223125624a4493833f0769050649d81d9062a24bc34c81d7060213ac8a5814105d2133414741cb9276251400281d9062a24bc34c806b1272003c004800d291a072c21888e9020a0b5449642858b8e00242f48f0f0bc2102a0e5c00f001a0024a468349223d01ae383806a828324ec0ec892f0d324644180913080d7251449d80050bde17b436886f30396023c035892f0726206446288c725161d44035892f1286145425a85ef03ae1a341b9883305f2242c08a8141152223a2035c1d900d5072e25a85ef0d0d07262db83e6800b072438485e90bde1aec96085e9050a00142e385ef0bda1be42cd85b703962a141f241cb8b8e166c038c5b71ac100162f481c90bde1aec2f680050df20de496040058bd20024205828503921a042f786bb0d22003c0ec800d0bda1b44372828b070e0f041e283a30cba039c038948d1276251449b892d1256163c31b81cb124e0ac41c68f01000a392c1408ec88397023c078c1d903ae0912038c08f03b2075c1228a33038e17b42f4865d0d02072c4f989c513ca266c4b1898706be0c9415880c1056e517c72b83bf0f6e20d426e81b90306055c49289090b02300c1a18143010a010c4f480f111ca01c448889d10826276a15bc1d703ca38da0e5c1c703b2075c39984ad0f260b440e580c10c6e0bd4836907b1316253c172822305c220520e5c9711292072c15e82b71302187c4b242f5818218dc1a4908685a326dc4c7895512f20ac4a2f428b8bd20a1404785ef14721aea0e5c97528be25220e4c5e9050a023c2f786bb0bda1bcc1cd8a38836b4f5c40d418788b207c20bdc88f030e060c49e408b8e721cdc4fe404d8116013431083e882a717c44e3895312aa255c4a88963010a1dc209bc3ab073a1bca08dc5a3278503e637b859d0de503d62428a850412058a06cc1c7039a28d2051d34100d70e6c1884065873a019202fcc5701f101561d680e680a706b40ba404d8e0e0134a2783e6809b1c1c30c862527da022c1bd86710d0e0cf436484c103aa1c640b1804d05160f9a026d3ed0ce21c1c343833d0116186461886250d921304921837b03aa1c6437988c102c615d4542839f110a0f7c1c386910da2160c2a785990b7217a4026805f01b2014c02a80a316860d0c17b8137008609d453180a900d603d438788c90eb6222c08d8c0919c630ca08dc15f196e34b44c88a6081eb35540af8c368147145417a81c90ad6028c07a8c3719e63754060873908ea243207ac7330e1e231c46588650f7e21c427c844508ea06e461940a39a6a36ac66b870f1022265a02ac5150b7e22cc3c987b70146218c38780f500aa071c0af81b90ae213e44cb844519b1015639a8b4b186a015460c40f58e6a34dc5ba80551aa1014e1bd8b430686045417b813704ea298c04280a900d603d453e8ce51b0e37046a182bf00a503d62df826311762e345ac8a2f16822e1c3ad80c10562120407a40d986f60cf40ea83870236036460d8db11b5e34e45c981c70e6a05ec15e831f06e21b9a08dc11b063e054c3878b9719c236ec6dc8371132e20340e486c082a72314463928b101a265c5ab883319bd046e69e8be1195e1fe469940d986f60cf40ea83871686045417b8275010a02a406c8b6b04c634ea06cc15f063e291c59f8c21183e0afc439405f81b231c46258bb702be017a06cc0d90e1e2314465928b0f7e16fc63b8c53177a1f44636815f0951036663c8c7f18de31ec5a785150e6a015623a80aa809b4fb433887070d0e022c1bd833d0c32) (ReplayFast.packedGroup 6 0x6e44cf87bb0a2e0fb443284f481fb1a440ec83150bd2002403b8f0f014a001400685ed03ae05d4181892f044a05c427482d704ca268c16980df01ce124424b80fd0c510b4e0ec905705020a3e05d897311b20eac143c2c5054509960ec831500120034667848b12e60374140905682e307640ba83150012003488c912302e2267c1f689a3199e122c4b980dd050241620b8c92f001200340308495090e05c482c4225925e17a400480771e1e0294006830909e610cc1f28061092a121c846817191b202ec4d1407780ee0894235817082eb25ec132918909d646420b8c0090bd20894204800f014a00142e385ef03b200340f882090e2e167438f871b096601f4073817112f605d4132c4ed09e646120bac1d9051e09920b8c5c7000a07c438b877b000a171c1048171060624bc4d1800d0b8e0014104800903e21c7c38d807d01ce167400785ef096617a4112840902e20294181899f12e605d41f680c106124232112c077001205c405280050b8e076400685e90a720a1c51f81f104121c5c38f871b00fa039c112892f134625cc06080ff02ea1dec18484f3211908960ec822506020c149e9828f89d64622112c1d912f60c0c45a41758b8e07c410489a3125e0024006871f0e3601f44b980e701821d9c82e407d8012076400682a5054e0b1406f407782e200142e385ef0bd201dc03e871703e229cc22e407d811e0aa203bc0a502e206dc2f781d903ae17a435c807700fa091c4a6892712be0e4428c869706463e2488f9113220a05d444c86c282eb16443db8863037213e414087d480fb05c405281b703b2075c08c85e90bde05c435c80a5036e01f489b80770be6089203ec04300ee17a42f781710d7202940db800500fa0c0c49788f3135a25342c8851b065e23b40398a7f02e90a1e007932f143e0c5a03ec17100ee089405281b7001200140ec81d70bd2102403e8079059e091419c8009001a0c0c49788f3135a267c4c482e90f82183c4d594650c92191c4b980e7134603046454225808617a42f786b9014a06dc0078009000a07640eb9105060624bc47989ad129a164428d832f11da1e643db8175059e01cc12284090672480434490ff0dbe4cba0bac92f0012076400688d91b4625cc1d58ccf0586037c15140778bd217bc0b886b9014a06dc0048005001a075c110814d00ee01f40ba8225220a43ec8808303135a18444d582d31062191c324897301ce0a048284225836e053402185e90bde1ae41148225226e0c0c49788f3135a146c476930f11461b1a0bac00f0012029400285c703b217a40ba8a3f03e225ec2ce932e82eb076420f8a1f12f505360ec8175029a0be20dbc5cd086223a20b8c0a5000a171c0ec83a7051e0f4c18d808f06660cc419a83150d221c5c38a81f1054a144c004866d02e2022c211807c811707640eb8325078e022c0ba814d844e0532045c1d91bda022c19582b1067a5114143834702ae2504496893f0c220b940db4347811623c448289030d8a22941728e56867b0a0c3b4432b9256055c477432583b2075c17c832b02ae25044958325127d0cae0ec81d7120a240c47783258c22454c8b68283228d0be60ec81d702ea43e4116910082e307640eb892711d625240ab817121f6440c14190f882e323ac4a5895f0bde05c444485310d1505c61748170851f00141d38a38848307640eb8241045a08bc831428585020a248ca424183b2075c835822720f10676004800d033904860ec81210549067608080dc8243041c00481d9001a0a9c161806100f502962f485ef033a0294002871914721ae44d38121137624ec36882d513261a044f883490306511448f82fd038e075c1be82f903aa051c15689e70ad226620cec1211376076418a89a7033a0d24119d4450606447a0cec93b03b20c5408289a6816317bc0eb837d25920be2052c93b024226ec1c580050bde00240eb85e907860f4c1e5808f13de090447f823313260cc419c89a708621ae44ac819d01620d8c1b0891f12da09d40528077071106760ec82b1057a25f42c389ec81631cdc058819c84670b7c0478121000a17bc1194241811e048400285ef067608ce11986df0d1108ce4dd893b031227aa0c2c5f32235048649d800507421bb44f5818506a20ddc48f4119a1f2032e2f9910e80d712d402640058bde003c0ec85ed000a032c03589f3062a269c18183050d2a27bc08c89930d021bcc37883450a7a1a0c257910d24660b6a08cc1d9062a269c18281d7060643e42f782df05d20a3c38384d70d1902864e28693138101ae0ec8005062a032c0509445060601ac00285c70bde003c2f682d1056e023c120867f0d061bcc3788989050a0b5c090890704662c0c2e688f3122a046485742d789d213b488b42418bde003c25789a5024213a4276849b222e0a144d44121a232511c2e640a1819601ac00280a10e0e076418a82d1056e048434c824105be023c2e385ef0da21a344d7853309ae05f458185cd11e62454419929f1711090634c8399068a0b4415b8a330bde003c0ec85ed0da2262416b86810d061ff437889af095e26943ef8285048223143dc87110c5e4f740dc84ed09ed09062b485648243076418a82d1056e17bc00785ed13620c0c182812113361a0434186f1095e0a144bd412183ae076487c808f001e0b7c174828f04821b3a050c0cb000a)) (q (ReplayFast.packedGroup 6 0x296445866081371164004800d0bda17a407084970cad022e2e58005075a06fa03bc5f3232d001603b85d90116023c00286ce80a700240ec800d03ae0b0c1218a4105450016045808f0bd2002403b8f0f014a00140ec87190e2a1a9c07e80ab00a6026c07b82c3054903de0b882aa81db076407b409b83b201f40b8809b126e25e44f08739056a03b446f80b901ef4154829828320b903b64d18979071e071c0eb80e9059e03b412681d50a2e010c037835d11f6243c1908e48813701f40b881d70bd2026c05e82cf028902f60ee892b017a234204dd05708924172029c0770bd20024787808b000a1c6438a86a701fa02ac0ec81d700a604840ce810700f6121c04d80f7029205340b981dd20a208a482d41dd818202ec46a41738896414a0a6c1d911be25e42d980b920a5041e04580770bd2002478780050e2a1a9c07e87190156014c04785ed0922041c0ea87090c4905260ec81d7221643f4114912480a70d0c19b800903b200340298061090e0a9c04d814d02e60524027847b11be18d4471414983b23df40a48f8082e707642d782af20a505360ec81d72222440c1138f8681370764153892711a625744aa89490c6a02ec82e405380a64c4c04d40ab83b2122424b849300fa02ac1a1810f013606b47be8f811f0e052622485b28137026c475410f811e043a055c08f03b2075c3f380aa81fb001404586a70e2a1c6404785e9001201dc78780a503b2075c0db8343008604840ce80fd00ea01bc3f38149125624cc468893f055624dc31a83ed017a42420a4c15f12e626ac4cf88d9017226443bc884502920aac4d141498c6a08c207ec19d008611bc004814d015603dc0af8973135603f403d899f0916145c30989a3029233e439d40fd83b2075c24a848711b2268c05c86350a8203fc114906c81ef0764497892b03fa03dc24a848711a20d4c49b40f7927e51140ec89330c260a1483c40ab8012125c249807a811702ac2f4800900ee3c3c05280050bde076407e817301ee1c6438a86b9054e28e4199831b06620cd419584a303ba055c28d89270116122424b8493126e06b4468893307da02f47ad41dd894623ac4828519021a022a07bc17301fa02ac2f4800900ee3c3c2ec80a5000a076418a81b701ee0cfc958807500de07740af899f11b208442448a45134508464cf89ad03b2075c4d582450c1e0b0c8cb90a123660a044b941dd83b224bc4a08933021e24fc3078301232d043e0ec81d70fcd03de0ec8315029a043c02180f7125e2504191851903ba24ac0fe82b10422465c49f8615092624ca0eec32303b20eac15382a30c920ab449f8301042103de02181d902be26b428c81dd01ee25cc1d582a70546333c3178649058a268c4d588d90c2202ec2a040f7865a010c2e5800904ee0ac407b835d044a1cbc1e288311356184410890a1050246ca112c0090bda17a438e81d50cd6041c32b848700f503de1588395065a1cdc0e3846f0e86395c3ad88a501ee1b1446c8497135507760e385cb03b2075c1e183d307960cec54e872f131207744b9410f83b20c540a685d90b96075c95883c307a60f2c19d8a9d0e5e043c0e3815f12e626b44c481dd872a08944b381dd229641bc1409156844b11bc2f785ed0bd2271c21a86670c4a26ac37086f506be2672087c1d903ae24bc495810f03fa452c117919682e7002403b85cb000a00340308171075609920a6c94d02be249a07ec0ab00ee172c002800903b200340eb80fd00c205c41d5822516f6116432480df020244dc0a68247111103f6055800503b2075c07e83ab054e0a8c5bd865105860b14882911320be44dc114892712aa02ec46940fd81fa02ac0b9911f051e1f920b9c0fd00ee00142f785e90e321c5435c8a3906660cd4251814d129e25241a494450ece447207ec0ab00ee00142f785e907420a2c07e817313060a3c35c8a3906660cd44af84a302990a3e0ec911f22260a0482f417382e60a2e03b800d000a0e8400485cb00c205c4132c22508b20a2a112c5ef03b217a439782a50ab61ae20b8c009001a037424580e681fb02ac0ec80fd054e2dec45a40fd814a146407e858500ee17b400285ef07421b8405585e900123c3c2e5846f03b208941328485091a123c32b81710e5e158c35c855b14720ccc1ef831b066a128c04588eb1112196a132c5190e6e16144ec8935116a25dc2b181c70e2a0e5415588430182274a112c0a50a321cdc07e8077000a17bc1d080ab0bd200247878561116a1c5435c82ab14720ccc19a84a3029a249c4aa889d129103f600286ed07421b84055807708de029449e89f713f2071c2c887370a3203f44eb856d10d203bc61c936d132903f605280050dda24f42c889f700ee00341d080ab0bd200247878485091a123c24889df01fa037c03e8b7b036503f649e89df139227d407e897e82e3250c50189cf13c627fc4c280fd8c1e141a055c6910bd2002403b8f0f08de029400285ef001e076418a80fd09324cbc257853d0dbe1bb40b881b709e2138411286d1060a26bc39a80ab122908960a18f3507964d720b8c69108de07640eb86d102e20c0ca22910b1cfa43e426f84ef28f60d243d589c30156063a0b8c1d9062a0024006892f133a05c44d18ccf091625cc46c80dd0172315a0b8c92f071607640b88c5701820a3a0b8c92f0b22002400680b700c2) (q (ReplayFast.packedGroup 6 0x4ec4dd899d12ea13d40ac828101d913c6002855906b2003c004800d09e226f4a46854b09ef151c84e81b1226513d62a580050ec113c6002855906920d348d791212116151c0d8893c89df00142ac835903b251aca228349137910c600283590bda17a432e84310ece25e44ba849508a2315a218c00506b213bc89e911d06960a044ba41b788620c040db8aec89df00140ec9091214e426482e908720f60d2c75841a3801200340d144e18a9226f226fc0050b8e166c2ab44dd8bde003c2e044d1800a171c00785590aae1664a2644c788763102209c5a70825117e2fd81d908bd0fe6144881283e7435400e9150839f00cc2768007001647d40f991eb07f210fc0e744c18122063a22dc45b114d0e161c29462897f3e847de82291f2512f61a682da895b0f941f482c10a62109218bc62f119e0a34606416b862e05aa255c1f10a5a14cc25e44a5807a10121e4c1950791128e2648673095512561a68349234d124e2659318890319cc9df857d266110e6263843888fb10641f341078a0a041a0a7cd6b029d11ee21081f088d70d3c3b592b927c5117e33984e488bb132402642859aea0a1222cc6770d4111162758da4886b1074124441f8032006c0098f6888271ab46ae44078afe290a1ffc5f323a50916140824487ef08dc11c81d482ef2094428817687db07d40fb825905be2a821eec43f116d0f662258dca87a70c0c1a5943087970a349ac92a306e10dce0028b9e867f0dcc960406f867e01bc95840a981524d42084c49102110f1e295850886f70f141bd40af8502486c3a240ad815a02bc12c8604877f113c1449264876f009c0198f8c876b00643f5439f883613ec204439d802a3e321c5c0151f2d0e268f9826c86fb4c9c061437b859e519a1b8c02909490dbe1b8802f06dd0dc61b89053004a3d4a1b8c02b00520dc21bcc41b263d0dde62d81bd0b52102a1bac21f24763b9c1e2831286e300847be436f8052008c7ab436b80461d4a1b4d1f325350bb69d4826c82a323040a8418183021afc17692d686cf00142fc932a86cb1a24346853327250d8e146939486c30d241a6902486bf185c0f884330cce18921a9c03f0c020d461ee841d068e29ec203434790b64c5a19ec39712d50cee2b9804c866f00c4a29432d8c024eca096c58f02590c9601e845e8643006454943098836293a17cc34111ad0b5e01786e8850f0a1c0fc42d3807e1912168c03b24310b2e9018bc0830f0e640c342c5805e4f3215bc59709590ac601392ac855f17e49a142ad8aea2a12155c5fd272d0a9635c85a30d6d0a3e21d8271050e2022145c49500e64ff2143c1f507d20f94342862d0c56185c48942858d761adc6cf84030b4a14b40f8426b800e002c030938084cb001c005829f01cd0916012931a83bb0d244268256811716842d1865c800b001404585990b46058a045c08b03b9090e1a488128447116411180aa833b076450b84fd0629061e2cb81b882a7076406982a681cb07640eb82c304860f0c15240d983e209f45dd40b98a5612540f8408b800a171c143808b015202e4295849503e20a3c30f819c817b24bc4d180c112e502e6143808b01520f92045c0051a9a022a058c28320c502ae06f8461030d022e3838287010a022c2e3800903b20034368828f03e209942478d6d0912124c05780df0702199c15380b1078602ac41880bd06a202e205ec1d9001a002406f82a703ae03f405e8241050a3d541148f568173249c469894912c2254c4a782b301720d9423e40b184ca0a1c00685c7051e07c424780af0516076404580090912037c0eb8d6d0cce0a9c24980850da209ac05882451062036438c80e5124e234c4a4896112a6252c15980b906d611f2072c1d9001a002406f82a702a503660048287001a35b40ec81d7048a20c4135808b01be0a9c2f680050bde17a437886f30736039435b80d902a703f405e82411ec63d6487a8f5681b30a1c00680af0702022c2f785ed0bd203640a9428b8b8e0a3c0f88287001a123c6b686670bda00142f7808f0aa21a9402680e50de1099614782870bda0f64312407b80f60992083c4fd03e101ee004807b001a037405e81071292257431a8954850f0a1c311828f0515041e0838284851f00142f785ed0b321d5a145c28b050e171c21981f085170014294804c850f067430f82cd0fee17b42f786f7000a039402640bd817a0896112897881fb07640eb80fc850b09047af4265801201ec0ec81d704ca041c1e3916c84cb002400680dd124e234c4a488890bc508be0ec828682cb176429583548117013404580050b4a171c294816503e1077600285c70bda1c1c02692fb0c4e14a4165408b800a16942e3852b03e21234249819c800b001447c85ef03ba17b498286f90116171c0f8800f0aa6131455b4225851a0a24a22421183b251220eec0050bde17b42cf85ab03ba1bc41cf8d5a835b06b446983f711d507762f785ed0b3e16ac37c408b821a022c0ee800481fb0f1c07e9149045a45b20eec5ed033a506c2f785ed0c461bcc1cf942a833b17b4a00417383b2036c153414d83b20e949c1414982920adc4f7414985a227cc34a89a682430e9451e4107820e27f430989cc820f184430a89ca81fb07640eb8f970ec63e9207bc6110f8d013e027851081c307640eb82cf00de090a055c00903b2075c19f8079048d) (ReplayFast.packedGroup 6 0x253a064c05100a6002400681ba80a3171c0b281f108de00141ac80d712ea09cc4e2873300a602dc0078009001a09f42458489090a05cc2ab89b311b626fc4da948d137a073415f85610b2e014447a80bd2606148c4e0808f02f6245c28e80c9137102f62f681d7017901460e6852500a217146df848281af035c029800904ee00345f380e7025e14a42e3827d07cd035e13b8053000a0d642e380ed11ea14bc06b812f0b4a3c840f883ad020d04be2e38009001a039c0b885a103e1035e0028359133a0c0406b410d800a28a4141854b23b903b60028359133a171c0078009001a03b40aa8301291a23e42d2810702ca07c2083c00506b2271413b85c703b2155c4de919d110e18cc4db8489137d03b626c800503b2035c88a80ed05b6200442a8c1509ba4432076c16d09de075c0ec90f9001e0b7c174837f2159035e26c820101ae0a0c26e800522420d642e391190a9250844de40d7800a17bc0eb913d22064474a3d885524ce305400e912f0d4242d203fc00f00120034083813a80f7171c2f785e914e6072435c405380a6137c004807b00fe121c245807901ae075c0ec8463035a04bc2e593890546043407684d9036d04be002835903b2511443b8fa881db014c0ec80d7054e01fc22a8487091609dc26f807b087e00141ac82a3021a0c044ce8d29092901fe02985c706ae04bc277800500a6035c9da807b06b217bc2f4807f0b520a8c0db86bb044a4a0c3bd407f825e13bc002805301ae4ed403d85c7001207642f4846500fe06f420483150b6e06dc0a488b481af03b409780d709dd04be02980050b8e17bc007805f0bae086c23240d7828603b402984df00f600141ac85c701ae0c040a2815704fa168423281f108d213ec0ce812e82af00141ac805300f603b40a180d70602051426f85ef001e07642eb834909ea24044d489eb062a055c03f85a912790516007800903b2003409d899d062a01fc2d085a9020f26ec0ab948c80ff171c2f780090bd21194083807f0b6e102206bc05309be00141ac822512ea26f406b82810a9641820a1c053001e00242e380ed04122a6c0068308825f26a41a484f4821b002403c800506b2003c00682250f3604ec4d9805111b503b642d8052817b0214314407b80a601ec42d80bc80f701ec002835900a6166c43b805300be003c006800506b20d2400485a9291a166c27b89bc80f7014c002835900f6137c27a89bd069a422c42d80bd0b5224f40d88224817b171c00485e903e211942978539081101ee02985c70bde003c09785b500bf17bc0078cc480a700142e381d700be014c05e80ed27760d241a6807b0ab204b450489370306246c59b8143131e0ba486e40ed80a600140768495000a0d241a6844b211503b605e80090bd2280420585a509e102f6029805f000a171c00485e9017a0d241a6908b0896113c24a80ed17ca0abc0f840bd8b8e00142ab807b93be014c1a4818909ea056449b405389a200141ac81b3136e017c2e381d70bd226f4142852f017a168c5ef81f100a60434393872d0d4a0f0c1e28427136a123c248848d028a01ea086c5c70a5e07c42f685e9021a195a029c5a3001e0034004948d136e00140ec82a7153a19244ad83ab0c5e26fc352822f00a6270412088da817b017c142852f000a0d64007800d001206cca4680bd153a13c43d0817c858f00141ac89bd0bde003c0ec871125261b4c1818695138651ac4e0867f09610a1600781b30bde12cc2784241929e02ec12086110a8106ce0028359136e17bc00485e902b213bc1bb92dd074a26741428301060606ca096c0050b8e167c2ab40ed869213e205ec00506b226dc2f685e912ea197444380c1214e21dc843405f800a0d642e3800f0012076400685ed0bd203b424c8159017a04ec4db948d058e26f42ab832b140216744dd89c502ae146c09689750cba030402f412d83b20a9c151862f025a2672163c00f001a00141ac8159001252344db82c712ea030417a854b21150bd60028359001e00340ac8009291a0b1c2f7853d096621dc4db8975018200140ec85ed0bd2418483f81550506267433290a6858f14f4002835902b2171c2f781d914ae05ec48b86a115c5035e002854b224102f6076815901ae089405e82a3069251141808189125d0a8e0ec8430817b0d241a68225288a0c0429e8159000a003c0ec908b017a062418a893714ee112c24a4225800a0d241a6912081af03b40ac82f518ae089419589df127a02ec47080d7018225fa06bc1d90bda17a415380d7176208ba06bca9d03b2295c002835903ae0b1c21e82a30bbe1e8406b432b800a171c551422598ae03b424c80050b8e17bc007800903b217b42f484b30816155c24a859d044a0a9c52b8a9d0c5e194c21e844b001e002400689dd0af6279447d851b025908962f685e90cba0cac22882248657001489e834b22390bd60768159000a171c0ec85ed0bd20bd42ab859d0b320d24a2281b70ab64d7c32e832b09f20d3444844f9800a0d348dc432b865625f2218c55b26bd0bd60768159000a17bc00781d90bda17a425989df120224f40aa89a90ab62f7c9af89fb0cba0bd44bf41598bde003c6328c5b096503b600280090bda17a42ac84ef09e20ddc62d8d7525ba0e941d4865d01da0d2427a8901135227ac0ac843081db13bc002855906b2003c004800d137a)))) (q (q (ReplayFast.packedGroup 6 0x1542cb897525260a84038406f809e00141ac86a700de271203fc07b009e014400283590bde17a435e86b500fe4ed43238975056a26fa03fc04f00a217a42f786bd0d6a1c8c03d8053000a0d6400481d9001a03b418780e7066619244a782bd137d01f60288053000a0d6432480cf137e0afc46d407b800a0d6403d89c511f200141ac804f00f6271402887231472003c006800506b20024a46804f00f6271435389c10e6e2f7c4dd869100a218bc02980b706360cd41988333027601fc4c5894f00fa0e544ba86510c9226dc4df847501ed01f62c881c703721eec3db8751102a0b9c416407b809e1a44028862f00a600141ac85ef001e00240ec800d0bd21c2c02a8975054201bc4e086b517ce52342cb8399252601c646380ef061e0cd45c1813a80df0144029800506b201544ba82a102010156385805100a6171c2f685e904ee026c32e846103e201c402880530b8e118402785ef0bd2036435a404f80a2014c00283590b8e17bc00785ed03ae17a402a8b61138a013c4ba8cb3013619741cb81f101a2144c26f88db137a0734159806f133a2f9c10889bb0bae0c6c0478331100e27040508143131501be002835900aa2d844e280510bd217b4027865d00a6137c4de858912ea171c659809b03e2144c1cb86550c5e01bc18182fd03fa4a4c4a788c7021e03bc36189c080df00141ac805516c2271402885e90bda013c32e805309be26f42c4897501a2236c159809b196618bc05b85c7001e0cf4277869509562702027c05500a2014c00283590bde003c0ec83a9009e0c540df899d0b4a167c18089bb1c1612cc0ba404f800a0d6402a805301b626dc06788db08ee02dc0078009001a01bc0a68211024204ec047894f13820aec027406f800a0d6402a805301b6033c004800d133a06ec002835900aa2d844e2805100a617bc00781d90b4a167c4dd8e0b09661a643bd817480ab00141ac85c70bde003c00481d90bd201544e2806f12b617242d1859d147e26ec50684b3133a05d4181877a80df00141ac8055138a003c0068009291a014402985c712ea039c06e817108c2191c10484df1aba1cac4df8513137a26741e183c5056a162c02f8155020a14bc47a405f800a0d644ce8975072a01443178053016e003c004800d03ae06e43dd87bd0ea21fcc14882fd03fa253c070824d0ba604ea02ac00506b2076402a805f062a267202fc00f001a00141ac8009291a0e642cb870b00a218bc02980b70b8e17b42f483050d321a540c389bb13821efc29688cb044607c42cc82c680ab003c006800506b20024a4683990b2e01443178053016e171c0ec81d72526232c3df8187062a26740aa830102b6041447a9445229614bc09780ab04ee01bc409894f03be078ca3f405180a600141ac80090bd201444dd80d700be26dc205805500f61c9c4e2807d01ca267434c913b089244a203ec00506b2015403d8727138a01444dd807d01421a640478211133901f602a800500f61c9c1ac805f136e035c89d81bf0752221a03dc05500be035c002835900a226ec02985ef001e01ec4ce807d138a1a6405e859f096626f489f8549226102f6002835900a226ec02f807b133a014c02a807d138a1a6400485e9081626dc06b800f001a075ca469105046644fc89487f907e2204c0f581ed154101f60028009001a16ac39483ab01cd015602f805100a617bc004800d0bd2015403d86bb0b561c9403e80e680f701ec029405580be014402985ef0bd2015435d807b81da039202ac00500120034396827300a9017e0288053000a171c2f785e901fa017c35d93b50b4e33441d6817100f607c202fc00506b203f44ce8051137605244e28699017a017c3bd84ee817b00141ac8051137603f44ce8149138a1a642c78733028a041c02980b70b8e16dc4d9851702a607c426f810d08de122c2448485137a25d446d89bf136a02f40e682bf0ac24c0a0a9c00506b2035c02885c70bde003c29984af227e44c42aa84e08293169c3934145800a0e1c1c98cd11389041e0028359020e2702086c051000a0d642f7800f09be175c277810d1379050e39b82e50341041e002835900a226ec07e899d0d2e0c8c21f80d703b2075c8828233222644ec89f8c1105061f743f0897510f648942f981530c760b6c46d82e50ddd03f602880ed000a01442f785e901fa28349a68101811e28e207ec00506b201444dd800f001a0024a46859101ae014c05b81d9070e0f141d383a3037225d43df88cb062a27144dd85910d224a4c3198eed137d035e002835900a226ec02985c70bde003c00481d9001a075c2f480d70602267418a855b01da01fc0728335087e137c2eb934d147226f429d834307820e8c40384f507aa25d406e8099050603ec2758275035640cc4b4891701261e02076c1d9062a17bc2f488f9074a1ad4047830e81cb002400680e7074601f206bc00506b201444dd80530b8e17bc0078009001a13bc2eb84b30aae04b40d1948d00fa057c1d1899c80a300141ac80d712ea01442e585a10b4a168c4db807d138a0f1407286310cda26fa072c00506b2035c4ba80510b42169403e83a3133a168c4e2800f001a0024a4683990b3226f42c18053016e0764163919d11960c04064c7bf030d0146002835901ae25d402985c704e627140b281f100a226dc0648497020226fc072863101fa) (ReplayFast.packedGroup 6 0x437a0a8c0030312151c03684450002112c92a8151223a0dcc88f406d88960a0403641e383d6079c175406d80da10b40ef883723d61052035c06b093d076642b8803109e47ac000820d03c64d9a0c4c18906ce0dcc17286ab039b17cc8e341898006005c0ec8151031207320ecc003002e05440ec82290be63f12114c039083a00445df8082831317f42f981891f8906ee2f98fc6831300e420e91de82a31f4c41b91eb03ce11fa046c41d177d000e11481c90376000c114844b0066062401987450d221b448d48151011a373428b80330e8a1dcc7888883089646ac76c92e7051a0b3a0ddc229066e19c400180330e9648940dd924a859f031c31e84790a7e2a220c4c2811b0a0b3c0c488128453000c019831a82a308a40a8432b8a8e3b62001c32b00060722195c0030056090414082428267009418d4003800604cc2a381d70876039440b83e9096a127c5ed8857004a087440193371ec50c3e5ed84b50b7a0fa2099c003005610ec18783e880070cac0e4832b00060394015926702661f3419985f901d20cd410683378be6474219ac1fb044e12fa199d1cf06664752099d3a727de0c0c8e840038056409c0018785009a12d426b813321bd0cae19a832b0cf50cd61958671009a0cec25a84d7068a151c24f88510dc649142f9904a81cb19d42fe80e4866708a4106432b80560c6a191c345063f19c419d431b809a0c3e25a8bda8613004c9cd42f589d24a22172c5f323410b3e01582810ee90b1ea1b915c857b403400c90c28577107c79f80151fc50ad680280131f1d0ace009900e84eb3c4413a42ada00a006485e42a7a00e006485f42a580563d520a7c4b50936053a151c01d1fe10a862f990e8853317cc86b42858be640c2050d27510aa028213ec5f3210909d642b882b0143028456242738be63ef2120c5f3235105462fb8150843b009410e4231803608c2119c2091f7108c612f923e845f17cc814422590060b62111d2670f9a1f8ca3e81e1246d02be01580ae8437420c87a909a8423473c8e890f52351082601a801083b3472c84886ab2345075e2f9908e839b17cc8e241c98be6425a0dfc01b028906f626b804c83770d1419d41b78876074a0d9c4c9263106a612f81a8835b113c0b241ab8a7a128a0d1c4d704920fa40d0c40d085e0f420cec44923fa12d41f9417f8fc61f8442a9407180d05ee01d80fc82eb07446be8f2a82e7008c4114171889232fa0b2c5451b09033e6c280cf1c1d056e0678c1482b30d2c9ed91f31025055e182927082ab0c14014927082a700746b24151a3d647d438a861b006648e45bc82fb04ee2dfc692865c809f0074027414d8772331a0a4c853180d051678892c4800b00146e34143800a2012079c00501e504ee002932a825f0014a34412d800a482a090c0051859043e00283fa821b00145f74107800a47ea082c0050f5d040600287ee81fb00148fc4011800a004207bc4e925a2213c60a40f18892372a077c00509c903b6264944d105e120455140e980720d4203dc74f041901e603c807a81cb001496d40e183ca49c206dc87d0f91036617b8a27049205fc05540d785ee289c26b868e81ab12d453a40d38bfe1ae41528403078e0d52068c0052749033e21f8d7880eb0bdc513824900ea02aa05ec0130ea502e62fe841d007210241a3850506a90296a0980a48157135c0a883e8814b2f2c050d2d525f9026e99292d50fd5023e181927124ce0b7c3e681f70442083203fc305066d01f652483e680cb08ec01b806700ca085a03dc41709464cc41cf82ad081501e628184ff09f61324240847d03e101c6211847a80df00c4030c4c908ce4cc202fc40d266501568f48e0e80a7248403c40518d52113c22591c4809f0ba41a5863e801f0ba431f400d84be006c9b9400984be4e72002c0050be60032002c009000a075c9dd400d80120d240048005069a46d2004c053000a0d64004800d00a20154030800f137e191c47c80e6801f00141ac804f0bd217bc03785c700a20154390805300c2026c0f88a731372144c4ce8975071e1a4405b800f001200342f6865f056a195c26f89bd096213bc18081fd129e01c446d80d1059e52342c581b900be1eec047833901de270428f898a80e301440298061009e01543918009001a03a4a334061809e014402a87230e4200141ac806f133a014c2f7800f0c920a644df873900e2035404781d506ba018403e80cf11b6073403d80f1129e0c7c3a182ff025a12cc277407b800a0d640298061019e236c02880550c9226fc31780a480c300141ac805100aa19444db80711376163402787210bde01bc39180d5133a18bc02980b70b8e003c004800d291a0e440af81b90f7a212c11889b30a6e01840f84071800a0d6402880550ca226dc32489bf08ea1ce4027872100de267434880530b8e003c004800d0d4a27041918071291a037c0e38595017226cc3ce8523114621c429f8557137901c6027805500a21c8c7904055800a0d64037804f00a2014c2f785e9138a1aec02a897505423c840028359138a01544ba806f0bde013c2f486b70d7614b44ce83930d2201443178053016e171c0078009001a17b4a4680ab0446165c06981f1252626dc28088cb0f7e13bc18084a880df013c34880510c5e014c0028359001e00240ec800d00f60ec403789c100fe2f7c5f389c5291a)) (q (ReplayFast.packedGroup 6 0x5c0c48f8b06a644520c4c0170796062488983531f11062600b81b3082a3e1a020c0db079611bc000818908ae45d4227828d26b21f343bb920d018608a4020842f102e3e6a162cf99002a43120c4c457058a06248ee42c58602079c0f692e3058903b608880ec88df11bc23e83c3229911f623183c3229511be1e5847d0902036c00b801b011a11ba240c0db002e11d2237c46f0c02406223ec46308fa10740d8834d0a961d3421f844f18c6466a23ec0db002e0f0c7d3447ba022004c7cd44578602115a23cc54b08d511de088801088eb17cc7e4446f81d23d3a231c30508af06c41b7c34d0a964a6a0a1c30328e5036e0a8845708c6036c0a181fb0366417c1b7808e88d31f343f1875e8147028c1b24467a662132403c83e7270e1234200816a88c705441e5845701b6050c01592670ea61f3441f933108c210bc114913a88c324c42b7820c88af050c9d582df16b6036a057d23f253202ba163d4392755036e22e81510286036c163906f20d606cc7aa838f804a1d3c52542c78ce6050c2f990a103661a841818f5f1ade28dc82540db8286036c03c85f90be60b1c882910306064fba163c30117b24fbc11681b31f2d036e0a183eb00f20e3c94b80db058d0e3e1c7802b01c244da22ac3032209036e8b8844f051a036c9f540bf817e35da1f1c43307c510f62a58d77069a20ec91288ad17f10ee621f86ca82870f0c22e815108aa41fc21e8673028641ec83983b920a5115622e843d0ea620fc03c85f9266210bc114919d0855102640087e3081111162f99078887b06cc1b7415585d20552218c5f321f1109e2f9914a882b113c41e440986963a121bdc4c909010b0e161837a865b00fc19640ab8156289a03ac07528750de62fe837886831864a0d400383b6000a198c34111cd028e19880a28807071c42141d38c32074a1fdc42d1b0a20ec3d4922527c10f2e2fc8078878f0d3444f8d768787180403c43b986960fe49ed830520f90ea61a7884880db000c03683a8875b3e4c009900880db0d9c001806d0753459c8a8800323e243fa036c00322b60ea41b9916922a2000c1d6906900da507a1d6c33500064cdc3fd91eb14963e4c0de81072182006480443a980064544019800306e651d48b4439788762efc1f4840d096a0bd218cc1291589047e96884e9109e223208ec001023e4bc424e811d183908ce22b931683df13a418c41cb87e612d4734418d9006492a04bc02b061d000e2f981cb002e007400d818d000608cc1cb809703dd0e5e1198017003a006c0888fed1ee610e42634233803a06f487441cb8466025c0e585f3031a46a2119c1cb0be6435c17493ab2235072e0e585f3031a11748de80d106ce17f410841fd885e1b5a0f7cfed020e3dca0ecc0d10e0e199c51d418d8be608cc0ec81ef000613ac0178547072e063490481fc83b308cc0f781d900050ce690688551bd10766005800706020e442a381d9005e17cc19c81fc8723151c1a4934911524bdc94d41d989da4fdc0ec84a086730e4419c8017061d0e8e25a8ecc873312d41d19244846717cc119911b072f031c0e5437f868e1012119c54704660ba41cb802506720d2461782db096a20043ac83e8867346845648fae8467446c0638141004a013426b8338836f18640db41ef8be607bc00b801b0006031c1d441ef873207ba0fed1b106e646ca0f7c5f3000608cc00183ad03de04b4892837f1f7107be1d681fd004a3ee47d78f4904be0d9c0268fc509ae48dc0f783b883fb0eb40de83b905d20f0c11181fd01c240e41b9903a8787468407280e114410ee67f690d7040e3dca1d6c3ad005e2b2489243b184be51fa19cc33921c2435c87a80e521e10eb60a08bfd26c246820f7c2e903dd08ce00b83ad010204b411943ad802e007400d90291e9210d47f643a9a03e041c7d743a38dc6491a1cfd275241a073a1ccc033061d0d4622481a2857309641a28350839f112415c937c831b073c0c64397803a0c3a1c8c0c704450e3e5ec81e52755081e01292670fc61f34113825f03fa095416a8206870f14f40b141ef8fb61f843e19225070e07ba0fec25f03f90e1e0ff82d883fb499c93887c5113607f40f7437f844e2f621b8d0f51f81046e378811b0ded0cee338833b0fae506a0a6c14d1b910d7600d801d1fd50d5e2f991b086ab186497d941b085e197c44043519df24cd497d43479df2046c0b143438cbe3ca209bc6190ce21c1c09b433da5964ce2001c45d00050ce68708f73066643ba19bcfbf06e63f02001c003066b06f408943338bf203a218dc44927fd0bae01985dd26cd0b3e3a9883f27fd09ee26c93288453113c214400388ba000a0efc5f3226903863a291eb060603841064189889e0f2a0a8c5fd00f101262f990e080070124001827d018f07ac0f6947e80db2a643e6404982a2000c00b800100923eb4140834904ae1f748f5827b1f7901260a880030002031c0c482810d560d2403682570a8614fc02487e28313054412040c78006054400080c703120a04355834904ae1f748f5827b06e647420c4d19f086a07ca063c0010312031c140834904ae1f748f5827b086a46f2063c1df2355012622592750eee483443f8a5506e2031c02484790a2e071c7468bfa83bf0004146844f04520dc438987730f921f7423f827b03be4c548d442298452448a0c4c01d0452) (q (ReplayFast.packedGroup 6 0x79c87d844924dd079e0e581e7068e43e41a485470f3d0d1e275819c8397072c8a88449068e45640438cc322ad0d1e22480f122ae17fc46184d9068d072e0e58491010e45a487f8449006221d4279834527ce482219dc61906760132248d16b089243fc01881a3018a4302245c8211afa4e12243d39b22c9072e0e58485809a296c0e941cb8892072ca0c91050cde12141a585450b7610b425a86fb1075121622481cb220d120e4038ab88677074c19d83e126163172091c7e10246489425e41cb89d6072a23ac015218d06ae26c81aa830b0d340c2446f869a11162a492448817009c0188f7a83cf00cc92b41bba18a49b480741b588a23ca20c6c7df02ed05ce8629177201e05cc0c2c54924d905ce1a7917680ab120c00b80770bfa00fc1398547065a0154011818482ab301c06ac545096a124203bc0d500ee09cc00183eb02aa005c11380250ea6215c41f85f31e463c9c8ed8545182a301c6c2842b0a2a1634238856717b206d206ac07701aa007c07040d580ee035401280e081ab01dc05180d50bf205cc1a6924b0be61ff47e288ab08c505ce001847481ab09cc03b80d5069a06348f640d5800611ba03bc0d500ee09cc06a85f3065a46ca0aac0a3037503560f3803d007e001c242801704e6055406a85450be605cc887415583ce00f401f848b088a055406541e7890e079c139840b05d217cc8cc834d097a125c3fe85f91156118c8ca449b84be4cfa24bc7410979102e24381e704e6125c2f99199219a41e412484d70a8a0fa420d842f086e0f541a68f0d1856136441d840b0bce1bea24bc48703ce121400b827300421d4c41f85f32332433426b854509234ad41f444878922079c13985f3065a121a249c4d726763642243c60104e646d42a2841d090d12461398485002e00843a9860123d9079e0f382e904e60104247c5470745079e0f3848b8be606f486641e78da217cc0f3832d04e5121e84282d12361121605185f31f46120e2f98273014611f61968fae88df028c23a40d5a0fe445418284ed01aa080a20ec34d0ba9015602a8d8483cf1acc8da40e183ce0382139c0a3008210741399151069245147c99165048e119c11688070ab211f2139c041014610742378273002e51ec933802508791206906947a88fb0d6462c446fa2f63eb400182270ab246bc1ac854b069a091c62c441d814601041bf91510c023e4c01f841d01a245ac0ac802321fd10760208013002a4024860840588764af21bfc37f04e651ec75e85f3008244b2139c0a3008209ca1bfc0410481098e36d8263031d035618284ed00521d2c06a932480f30a0c1818078868346a42f99150866717f432643078696082a176c30325b1086e3f1880105da1daa067c545019d046e2bc84cf01ea1c1c1e784050b32046a108c34d0975082e180802f01b5028e5648333083a00e4020846f07ca02e4217820b0436028c9a78211241a10ac2148d8b0a7a10fc1bf91d6814700e420e846f008202e4105821b07ca1dfc62e83e70af2176c0518bbf086a15641ac91af203a43540d3854b1b11084602091f121ea44c2051c0410172084407485e70bca10748d68303177e0d043838435203a230405190d5032a2da43038b70843701041f383e50af210bc2ed917b269e4834267842b07aa14f41bf946a8417010405c841d07ca176c1059099231e475435591aa841710bc1838211043608a41b188370c12082a183c31720ee45ec2278349060d11be0208353087a02e440b8467085e11f42f9880722d645a4215834d08dd11f68e991d1069a362c237c8952495119e036800322c910f68a284018be646321fec75527710e8e02683a3063d09ee13d843c868f19bc21e4151868e0132020c15100810dee805822d1e7d09ae2a5834f2489080e88a928721a106ce38588b680f31ffc11082030f921f2c3ef922526c648da020c041036601e422e837b26660ff42009331094610dc21d85570b3e09aa098c2590261118e3868c74868f142c1a34233807a08ca20fc70d0d9903b601580ec87c7004c16342ed84ee0bb21bdc079099251341bd84fb09fe10041f181f082ab00740aa43f986920fe21e1c34b07f10aee15d801500323d2a085c3c30215101e00a90aa8083119c02042bb9fde004c7ba41819fca004c7b5414b8576107c00b801d1e7503b614082508083054402040db903e0964a394041836603b402080db051e118c088873f0296132c0fc8181080d118e2318f39002a3f42231c01900263d42076c1b30082036c076818983123d5400e8f508313005c00a904080a7014c00b801b1e71014e7aa80131fa90106020828f0082062401c80528313062414780408313062406d83c301da042a1e1c01500323cf2085cf6700263f82029c41d2632124c40b84c500a6124408580a9174506260208189078600e418080db0002107498c8493102e131402980a928e50f0e0c4804101b60f0c14783010002118c7a780191ef251cc0a5c11109961cfc46092290302052a231c013002a3fcc22bc6730d410f0e22b8189836601040c4828f01b60f0c7d4801320310626020828f0786062220ac3cb1e9a00647bb43cb802600547f8418981b6118c7d38013202d010606d804103120f2c883910507a643ea1e5c01d002e079c85b84931f11079e000830303ce07b4971820c831306241e190f88313) (ReplayFast.packedGroup 6 0x262a48ced05f60a7c3178359022a0d3c0048cba833f097c2494009869e152405b81fb28f64a6c40f80090f5621541ca825d04b6063c60382910ad6067a0c3c173068205ec20f84b106ae0b942ff8691030e09ec8104187869a152405b81fb00360f24a058801115e0b6c16e86dd0db60b841c9830b101e202c3df928b030e39b43d84357869a15241ab91a3234a351488b435788da006c1ab902288db0d341e4880105b60b7c2368357236d11b61a685490892045c2368d3110761ea40a744b1a8f6483442a8154890312d499d8d8a883f0d041df83410be60f348e44341868204b41b5c601014600ec19690051f1e47b4009836b21f50d0620f810f02e60d0402c849522be453c2a485bb096a0fa42178d8b107620e43d48d6b1da5107e1a0841f22ae453c274805924fe2fca20fc341069e201c2408059083e457a1a0c03b22c601642fd834122b112be02c915a883f18bc02c916322c243f4900841e82e705cc25782728733152c1cc449b85d2126a257c4af00aa05ca257c17305a2180401d82a522aa45d48618545069e47b43d69245025a4032254c381252a4912239c2e906964cf43b5417382e611cc0b984a905ca453a254c173095212bc04c8049073217cc0bd9028895f05cc25484ab8be64722254d16300d61514240c5fb19da0bec136c34b04da20041fcc7fd241a1f7c45581b3877210b20b9c1730366454486a91af070220040a99118836705cc0d943f18902045a142c54b003a0d3c0ac838128f600c43fe87ab241a1f7c45581911aee1dac3fc86dc82e705cc14283bd021e17fc1df83f121b209ee337827a87e300741e4880107010f26906885524ce4bb46bb43bf8be646d21dec05922b233b417d8bf521f50a160b983cd007617fc02c8ced05f60d041df801101020a1400c817521550a161428ff48683441c142c4eb1d5105ce0b9834102e606ce0d983bd07fe041c150854b07320a121dec3bd054205ec2a58399003a0f247a343bda1da3f0c00e83c88367016440390c122d633b417d81b322d60d3c136810710020ef480441b3869e430401d8f930022009c040926d201105ce0b983f107f20a7c6768a210bf606ca1fcca2106af330c224835683670bec0d943f182e601648ab915919da13a417d8bf282e70f340b941b389d2330c446843f109e224c0d9869e879b51ec906885527fe223406383f124cd0f26013814082e701642fd8ced05f600ec0bd88a91d520fc4274817281e3447c89080f122390efe2a2826d02b24b6440083f124210e6612f83c887030ba425e406b80d6457a1bdc5f322710dde01884eb25750a96317806a834b0f3415240ad869e3512037c023061d01ae035845d00dd01ae05680a300d504ce2a3926c816300940178f7a815b02b4035806f04e602c47c781cb02664502058c0ad00d601bc13983490a8e039405890f5058a12a47cc40b1a17606dc0268399200502b603586b300dd01ae02c915b00de06dc8a79007069242fc2a392450dc62144035406f80de02b402c804120ce01640209163008242fc87e844f018902b602c806f0082458c058914f008242fc020834d024e152c803810701f6020487e80ad018a064c21f81dd04ee1532058c05900de01048b190bf1f2212848a7854b21fa031401180b10c6e090a093c54b0696065492281dd0f521eac41d88af27b235da037c4ab014612ac1398807034a0dec9dd8381024e0ddc03784e720c90dde1df81ca824f4eec1ac84ab04e6201c2ac8601007e0ddc5fb8ddd002a049c1969064824f0d342a48021277a499c3a5885710021ea40938c06879b0084012906287033e3c7b484af1ea90dee7cd847520e2456401083f8834b12ac1398359096212ac01e8559100e069408980fc834b0d340a581a5217a3da4254832d217506961a6803d0966091c62c837b032a49145be87ad034a16048f683cd07023182259c601065a47b480287ad2489049e093818e89633e6c23a916b095645649dd84a9065a4532255c0590956458a257c54927e60a243f187e103ba2154912849f024f049c25e44aba29e42fc8ad8549069a16ec25a83e9085e10ac21d883b0efa401a254c283004a204a22ac30108a9079e01081e6877f0efc0c441cba17a00547c7406f8a8a0d2c1df806f039600947aa44a1a17e00547c8447588ea3e6a203c4071ef50e761ce90ba893b0004030431b8636151c41d923d00d509ee224827a86f70dec8014497802636121ebc4b507b50f0e1a693e281bf0d14a1840b1869e1d4c695406f878602c4409405980de455424b849d00b23e5c88180310692044486180070016132499883e7085e10341eb83d1035641b421f80df2019016688180310222430c003800b002a05bc121874504ee1d94264933107ce10bc20692e710420164649906c893b173c24bc06f22ce440c211c03109d64c347864421802a0c3a0bac4eb0a8a05d2205c013061d0fce415883f1ce10ace1598f988397418c8a68545077d05ae274819c80df072c0b5806f21f5073e3a9882b107e073a0b5c1cb08160d24030803108921324339933107ce0fcc21784230842136421484a302d620ec29e86fb220d102e2058060892300b40189050890700b4019906281bf03ec7158e7501be169425141ab803249b40d587ea83cf004c35841cb83ce454422481cb228a0a0c233848283cf))))) (q (q (q (ReplayFast.packedGroup 6 0x61e020805501d6061c8b5415b8a8a483442a815b08590266139803f0c020cb48f69065277a3e3a02ac0550132075a05fc549069a12a204cc09900aa03ac2f984ab2342117c8e28457017e43820efc01d002e3dba0e1c34b01f7499c9b9880128ed02fe14484728133015407580bf01f617cc87081df0132070a0efc5f3080a006c81441c38be60d349b29124817f015407580fb003a02641a6838110021eac9069267017e064207dc05501d612aa067c021019d016e010805a81d703ec35980eb245e419c8af81938c32113c144835504b24c540e187dd085e21ec1a1940081d71acc0eb80eb245e06da075c6b301f617cc814922f04be17cc8e281d3085e070a02dc0eb00b503ee07d819282a70a941c5815281f7117402a81bd01f5073e95293b683271acc8a74153854a430a07dc04905d217cc24791bc80c300a40118f5a801b03ec049800901e600241618153001a099419c8111032600c40b98d6510020e0403090d883270d348578e4f03be20020a9c009058600340888265237243740c99120801b024c161826500120444006947b241a073c75e8d6502a60a1421c84c7022e3dd2142c1170525073e01d85ff28f648343488499050a045c9d7400d80120d24088830b006200340e7833988764cc20e7c291039e40fa185c349227a1124998842f08761e0480042d18be640f2132c09300b217fc004867701dd05c600e80171eed03ee22e80088127002422e8092815b185c07786550826195a049c0930012010424c82c3022203ec172803b015a0a7c2fd8ced19f60bec1d28265087e0f1c1a090dc815b05c40ef8801015a0e0486d41dfa41a045c88e815321b105c68dc91bb21ba05c489040fb85860024088800b0126010401d947b0f56483407d83490956152c6bb8191087e06bc07382770be611cc87040fb8076024c004947b241a0d24088800b03be0a7c2fd8ced19f60dd417d83a5103e099406e825f087e03ec6bb82911aca40020efd20d018e35941bd811703bd0b0e2e7800881270024020803b0126044415282a3053e17ec67693bb19f60bec1d383dd0585024e004845f012506ce2a581b281270024020803b00b20a8c8b09163229e03f4803834b08c6152c45788b10f5648343aa818f1b16024c8f042c385ba20049068d7722ee458c43a9106854701648af429980b200162fd8004815b0e041a6936f2601002605686b3001105c600e817084f7007400b8f7084bb006c15140ad815a0cd4004419f8bf64fd20afc6190ce2013438380f9079d02b60af80ac819317ec07740ad819202b4064819f048212ba09cc139042d067e06484af02f6002401d81bd0676052c1a4947b24ce009c7a3849b1ee1057e14f8d8f19da0024338831f0e0e057c19f89a10d12199c04e40c98012032412e819f05c909768a7824d8a8e013425a92af093e10bc42893d125f5067e2a3833928f503260648009079a151c1d182e9037a0a620afc671063e1c1c19f83648193002402c85fb02be002402c80c919da0bec8ab84e90a8e0c8c91a40c98bf603240afc67501dd032667682fb0bf6057c1a482dd100248343d5803b020e151c754842b031e13a4064881e82bf33b417d803b0bf60a7c91d861b1b1e09343348657087e22a2064c093201d02b61b684ae801302b413980ad0012002c01d83590ab209740af829f0bf6363c0648113058610ec1f48ee7027a4e320afc113033e057c8cf91ab2232112401881a282bf002c01d834904f651ec3d5920d02be448c04c8ebd1aee06447db843f1bc5057ea3d920d0f560d241f8912f0a96362c75e818f085e057c185427ba38644cc8eb8031073e51ea12ec0ad04b9064e00e84490062122a056c0ad00aa002408980ad0326180411982ab07060daa0c9c193015a0b44300803b0a8a0cb48ab841d22a9064e0568055030d03c61529174815b02b413d80f1015a064c67682fb06ae15241a682dd10020dde90688550902127a1abcced05f60a7c004800b0076151c89084eb28160ddc91a801b002e06bc4238dd306c10d0600e82e924e217cc018913881e302b4078827b85ca064e1a084b1015901be00b806e82bf064c9c640f18682057c0ba911d01e217fc13d4341815a12ac05683bf02bf0f34056c009015a17ec67682fb02be0d048a7854504d90d0605683bd19da0bec004800b00760e420afc00b00760e448ac40ad8012002c01d805922be458c8a790fd013216ec1c880ad096a45841f485ff085e3aa40af8a0e85c3006c00e8fe88527006c00e8fee8523006c00e8ff282e7006c00e8fe682af00c40ab4009801209cc004829102e615641ac82e102f6032667682fb053e18bc05b81fb06820d5c8cf901d069a0dbc00d854b05ba32ec40087fd072a359445582930dba03243fa435785f617ec1a7854b05ba0fe4a3d4341a35e40dc12f8e9285c305ec0cfc2e1033e467c80e91ab069a006c224854b07f644620cfc34f0682409c04c819e86830d5c00d834086af0fc4819434184be49242f9912c8617045c7df42e1a38646bc81b801b04be492489942918012097625788070bf633b417d916b04da454212dd26923c1061e19691588013002402a83408013107c0b983410ab2045405b81fb06b2061c317829f19da0bec0048549069a0b745f9929b197620041ca82930f5621543fa818f180e217c2b585150985) (ReplayFast.packedGroup 6 0x45420c4c1cb095e456c087818922d1072e95e842f09ae201c763842b240220ec10381cb28dd081e88281cb869650120d8c173008e092495e81b7091a135c9c381f1100e15641ac82ab069a07ec18a84551a4505ce8b584050362458c02c810f02e506c695e842f086a3e6c23d802517f90696009940a815701d40554189849205fe20690ff069605c20b9c1ef22ed04be8dd91a7014a46ba055ca27287602ac164824a81930324097417180620a2202dc01300b505560b882c482a71864a004115801210f2082c293057903c60b982ac81bf0b84153406180620182035c05900d501de0ed807681570bdc05540c39792015205dc0092289003600680548127024c02a40098012015204bc01b040d014e29b8330808f011c029906908ba011c832804700a641a4020906700b2043c837907100aa120c831845720820c0c9ed8019266210ec7ea405380aa011c02990670906016483180970c36048483784e9037a013482084b505ea4c942068019177e3f5204bc047012e4104838805500a6419c241805920c61514087906f09d2383c00c83971fa9025e124840d257a10bc023907100aa014c833848300b21514215883723ea3c64087906e80a7014c02381bd054a0d9c8364053808e41c402a906300a60a9483685f901d206940c4810880a7011c8388435257a10bc02a804720c606942a2842b107e10140298752808f04140d8804704e6456a023c1b100aa011c04b80bb22860a941b391488177015402381b12286025c8a682a5229217e40748f8d073a00840844097837a0154023914d0a8a4af4217842b10761ea41e190f8808f06c402380970176453c035861b01861284090831122c2057c18180de81870a0401593ad102648fc41f82b88177458c8a782810a8a0d2c1e9876b02fe458204bc1b1008e06f408a91631d423a8c8a78281069649cc3f1920d10aa1514398842b180e305422684430ace14545da4047805602ec04b8047054a45b405181531f2e499c11687cd041a03948b940978176011c15280f1012e054c04682bc812f00ac08440478176028c01592bd085e025c0aa828d089e08a41b188370ee647ac061847f0c12011c7ca41559f2e004c202900c82131d4c41f885702a902ee2fc813b020a201c05d85f9021203a423a81cb050211ac203410980561d4c42b883f1bd102ee0828245100e15640518359257a10142178109056a11ec50793bb05021cc405d8a64848b00ac43c8bfc83d31ea46b541b7886e13541f441b1820a01540d8914508ce45148b58a990fc64544140876a836307a40d8805500b2186c09081b683d306c402a8059229a0f648a585f7279e03ba0d8c10503d206c4a0e8a9922ae45bc3e687e30502091412b8f9905330d14188815e836304140d881e984fa112c0168299089607a48bb4299900e495213ec10f00b106dea0e914a83630dcc02c410580aa0b0c22e8041228612648b1914f020a0a0423c41598cee0104086845900d50306015834d078e0dbc060922c820b43fc02090fc81330a9488140858a8a3caa02ac1b7036206dc04290690132000402a80590bf609f48388617020a41bc2749263085e074204cc085036e02648288417036e0214834940b00a9026604281b7013241c40db808520ca015402c85fb0922056204cc1b7010a0a6404c9068853306dc042805528164142144c4f31cee4dba042c1b7010a06c60d88054810b09f402a81b7010a00dc14480590bf60a641f9875510060e243b5429980b245aca0e810f22ed0a268ac915103830f6c22581c08363117c02c409980aa06dc14c4085836e09f4042916b22a20d2c0db90ff00aa112c0db8807278d021613e81b10132021402a81b7100e4eec22593ff10761ea4912923d031e0b7416d849f024a15ac18e84a684fb01540db922f00b1026602a81b701320eb413e8289002640442bb84eb1fe90a267cd857709d63dea13ec09900aa06dc225802d00b20dcc15984e907ae47f204cc055089606dc04c84871f2506de0db828904fa00740638457208909f60db805504fa07220d0c00109924cc40d083e6836f01540db82c389920f6a0dbc1b705120b0c0db828900aa0b4422581e9003a17cc20290f285a3112c0f4801b05a10b0e2f981ed03d646a455091d2836f48bc0db8289003a006c2f981bd1fd90a26161845f05110b0e02a81b105120fac22b845d0be60144851904b018a416a144c1b105120722151d20d10aa499c97693fe851306c402a827d879a09f2131c82b10ae098a142c449092d0996016845105120df498a42639e324b54562421b869651e20ebc75307e506c602a8187a40e0fca0adc0271ea5048e3d580eb8a964912067c02d004e3d9204cc32b00ab033c01b8055013203ac8b1906702b6453c09181d7054617ec87e8037030e06c41a6836908d5075e9f987e30f5643f41e1818788ae51b2091d0bf00d617ec2a5826d05f6087c13b876b024607720adc055013203ac8b1834d20ce212487e40cf80aa03ac04c9163229e3e4483390fd02b6004c2509007019e4d6c25a8a1282b70ea48b140cfa2b6132c50940998146015407581870082201c13980cf013204541a68085007e18048f6815b0f5a22bc131409980aa09cc19681cb0131033e1a98055030e09cc13281d7019e004c0ad821b2009075e0eb906484cb3e3c0ebc15b0435)) (q (ReplayFast.packedGroup 6 0x9840e3858b112606e40fc821b0f6e1efc16f8815119604ac19781990d3503b6076837325524702076d2a9237d01ce0e7808500e603b400c8349041642e2076c36104164002039c0850002015c1a5840907da03b412887ab241a09dc094825700e63f42094c0010696094413b83ed081248343d580ed060e00647e980738a9610b46c58191087e10bc0d783e500e6038a044c01901121514094849e839f09240e780af010a3f641229046839f092402b82c7010a4d3c906885504ce09140e792a90412029c86f4267858e3fea122d34f0f56125416380eb225507469549026837f0c04275811c824f476407991da80af015c09381bf08ba3d0c0e88fad1d1212120e8cfad010a3db400c8fab014a3ecc1b981451f6106fe093845d024e015c1338085037e00649548f70837f06fc9548e8906660dc47df41bfa55202147b88fb70066520c93391eb08d2118419b412780ae02140938f6d1e8600641638f7e824f015c0938041048a3d147a7834b282a3d2c0df81d0848b021412280191ef2095e1a584090f5648342a584c11b1509160208085048a3eec7bc80332906499c8f584611f9e03cc2348fcc848b0104042834b08121eac933803301d63dba093c057010a0914093800104ea00647a78f4706961024076825110aa095c79c4275800202147b88f7906961024076825110aa3d4412bc28304ae0aea093c12704cf4aa47a3412784ea099c0428409241a21549528f71024e3efa133c0af04ce09d69548fc284cf0b1c20488551f063d4c12bce0b09b23052122c24504ae00647a782071e8d095e0428f71040e3de2122c2451e8a09260198e8e848b091401992670f9a11842048fcf08d2043c7e64245810a3dbc7dd8fb7069610243d58444846300540098fea844f00540098ff2835b406c80e80a5204505162248145085e19620b2d2670fc61d4c458834b0a8a0ee40b2405780ae06b41138025010a06143a9883f10ae023c02080e5254a46b2113ce89004a021407282271d1d06b602b8231010a061401281ad00824094084901c835b171c0428185004a023c020824904ae46ec8d69089048a06b48db4257810a00940c282c7011e171c124804103f6043c12b81092241095e8d59083062e113c0f342498082092c097c12f23590916020810f021246b2118c231008200940428e8f002a4aa47f5422d861e46aa0c2c01500263f9a097d1bb030a436a086c75310ae0d346038549096a1eca080c4c926620f9c21b8433084a02f62e4852b0aae128a02bc057021a117404280bd20363f9c80e801524b6029442b901f048a4e6c2249020817b117430c8101009a12d4012808503f6004c05e808f10ae06a40e9812f0c0506a602684cf09a6117425a87070c3204841af822d2359043622e8619004a02140d4810d002a3fa47f580a5082a04841148fee821b02140ed875324ce023c42b8469048a074c7f78e211c4a10cc0af83450219091602684cf09a6117425a87070c3204841af9035045b1c6c1c3849e844f0aec03c83ca8353009404281fb017a215c41f804d099e134c30c81010e0e06a4301835f0b961c6c2128163266a0f920d4c45d009a12d430c812103a604be21983cf02be1c5c1a281630a7a127c936826680af015c09780851fce00541638ff8825f00940428e8f002a3fa47f9834b282a0aec30b8121037e0f2a086c8130c7e4dcc13c827f05c60b9c93e40578462004c0128753058e20fc02b9331085e362c89040578462015c8da91a7025e0c24337810d089246e202bc013004a0214118808f058e015c1138309048a06a4337810d0a8a08b2122d1ad0cde043422491aa844f00948cf818521a5015e02b8013004a02140ed886d2342435c7728227235107860f0863e8463004c0128e8e844f1d4c42b8c0702ca12dc25c8447088221a210dc7330e6e3c24181869a840b499c400834b05b6078673f937283a303cc7a6409f83a2027c1c282f71011027e26682f7013d00ae01580251ec9027613486170cde17dc39188b70caa122430f809d0d1102262a2834b05b64cfc40087fd241a1f7c4558089085a1dac36d847104f22b3a0e8c111099a0c9a0dfc30301b502f601280bc828f19c4a1d82f70e0e013434493e905f102160de80848167284c21d82711012051c05941a9a046447c1f18fb281b70d2401980da8313362c44a84bc810b115c0424171844e114a042c05302e2021495e8405085e09040d481890be6468480f81bf2361062605185f3031106a695e842f0c2e048403b85f3236a46848d984e903a105c604281a902e20dfc2f991bd239e00cc1a841718c2e04841ff834b049210341bf85f3237a47440b8912c835302140f08231080a4af4217821b257a10bc0db8205049617cc8ec903d03524722118c0850c2e101495e8121085e081410dc089241a086a102c0770be640f48e491db003609d20f0c085257a10bc2028205011220fc3aa85f303c20912102c5f3207a08c485141e1907e1d5441b91eb00560a0495b81e10409092e155803d0bfa0de411981f0848b09146938fdc848b0d2c851422d9ff244741428f7e845300cc1cf8468841b0d1c85342078a8a0ddc20441cb8a8a478a029c4d7144e0924a1d92bd05ee035c31180528363004c08441899f5e407c012840a82e720ec1a686fa810b05cc124840d036206248a790fb010a) (q (ReplayFast.packedGroup 6 0x179c2fb806d016a00d402480890be600cc065801d000604348ed40cb85d20baa044c0b500ae01b40248035006617dc07b80f90112215c3a981bf2209022605a80570bee01b401a8049019603dc07c8eab00660214044875324ce22c43f18801023e45dc2a2834b05ba1dac16d8c070db61c0412a411f80da0934065408980ae011c0aa812f0112041c19a917681f300cc96887fb109e1d1418c936681ef032c01a80b500ae01b42fb916f09d20bb41269170819702d402b9153016a01b401a85f700ae047c8ab4049806a02d4042805700da17dc02481ef218901260018049000600cc06580d581c243da065c5f30a8a0d2c92090f08093437486d80f721ad00d605a808500ae17e401a8049217d00d605a806d0bf217dc01a81cd0bf2000c17485f326ce4724400854510aa127c25a812907d100d6065806d016a015c2fc85f7229e015c023803522c20c0c06a80810721035612680d4819717e406584530bf202d406585f7039a05c40128946819702d404280570bf217dc8b0915d1f2212841c740b580da06e42fd80b50bee032c8a584e9008e451c0d685e70bca054c85d804d09a61c1c26784b506be03e456283450a8e213c42891f50dc60ac49228f8d098e400a0a9c1bd0359032e2fd85f7035a01b40dc80cb0bce17940de804d09a61c1c26784b506be03e461d83450a8e21443718153031e405c0ca90ce82a701b40dc84e9016a06b40658f0d085e076497d815302be0b343f440cb8bf62efc21d83e9096a103495080ca837317e42fd80b5036506b605a85f90bf606b40d9d1870be6450a0d6c06d0bf606b48cc8175221d06b603680b50bf617cc8a6817521f102d603685f90bf602d49549178816b17ec2fb806d016a04569549180816b17ec036811509d24aa405a83112026151c4468f0d10a210bc37183e9015612d48648211248a460c1a2815e83034aa4839417fa55245f208ac5fb051e045403685f702fe3e9c7a084e90a8e223442886e301563dac9228345069a0c7c7d4417f851e05fc00a80ab030105fe013940b251a444a08ac5fb0bf245e4954806d8bf601b40bf8115003a006405d81a9851e405208ac06d0bf6432c0d6811482ff17ec036917b00da05fc05d85fb015606a20d6c5fb015506a62fd806d02fe02ec2fc90cb230a0a3c80a8349269e07843d59253248a01e429e812b28d505fe2fd840100db015c2fb806d23a217cc8b4406d810a015c2fc81ad0352456c8b2806d218245ac00c9009177e05fc0f941ad810a06b42f991bd21d200cc1748930835b0c0c02b915b22ca01b4019916b27b645420d4c01d054101b602b806c8327015c8ae80032391054602b914f0006469a07ad10f0862442c020910d221203d4103911481eb442c88480e51d12054402685c703a6444426780f507c2064c2529052834f41f40b090528337021413d4199810a3d9a0c5c085054905f62f9804682c7021408940d580ae02140b19007217e458c135834f0f5212ec41d80d482c700cc187808500ae07bc0974143900e383a02ed0c121fe3e4c02e916482633e4c00a90c0825f431400c900e8257058c1d08ef880f30bbc03c4057851e015a031c6190e0e1cf413880630c4e08fc336407984d24f0403c4129885e062202ec015004a071402e40ed830a03b47b641258f1e0d6a076c015047903ae2a38190818308c40608f7081b717640be40c1846200647a340af80664dfa053c6e30f52214441d92a480e70094039402f804a00bc7c240a5804a00bc7c54095a65a1d149b987890eca04c2039c01524b601ca048c34f0fbe20e445581b2811f00547a4407983aa09a45d14073829220fc06a405780ae028c048845d012202140398079011e015c00080a5204a0d8424e9021012a03cc8114095860603041e3836f245a02547eb40a58002006486e849d21b2029407990da814b0d3418180c1078e0dbc9169045012b10fc0d78277006a029c0734091810a01cc03c808f0122025400c81ad203a0dcc18d9020812b021486a80a521b60dcc18d90d8812302140398079011e02447f381ad203a40942a285c7021e15641ac8361034e40845be8449024a34c2048c08500e601e404780010032435472f90dd21ae02940ba85450382436c2ac83590b8e043c1a681a721b22df4224819d0122066c1e383d10e9a138c26d82ff081e100a047d0d30032406a03cc2c700e601e4047845d010a00cc3a587a9058e3fe48579121069a03aa047c073058e01e40428033011e025478888570066023c0a281a9045902560198095061e407204ac033028a08b430b8121025d01e688b807380ae028c03c800100e6015c04a80af0606050c12c8299103d02be1148085015e00641a4820b216a0dcc85b40af845202bc18080da815f3ff41b98ffe812b01e40008073010a03b414180af06e60254181814304b23a4a076c07900020d2412840afa05600648714095a05a0064872407980f2092404292a9012a437a03cc07300f21174019832303c101e60398079012b1174039407983a203b403c80ed050602bc16386d106924d3c0ca91e71c6a1dbc3d5818f03161f743f082ff05fa071c2c581b910f648943db87bf286a0b6c46582df05ce0adc0fc88150c72096415f809481db02bc16386d101da1a441818349269e065499b9309103e1e2c3d5818f03161fec13c827f04b2) (ReplayFast.packedGroup 6 0x284045406980c20fac002804f02a20dcc0038035022601a4045d0532226507488640698c2e046c14e871d16ee4b3407f821f08ca12b41cd859b00d10186002804f02a2067c07a404f800a185c02780a100be04840b180f5222a414c88683d92225013e002828f015217ec160809d0116032403081190216075a002c04f01e60fac002828f015217ec1608ced053e0bec056866716a612b42a6842f0c4210fc0fc82df05b2200490684288153015c88491151fee102410387ab04d64be2002c04f00ae001488492a900be4432002c373000e002c2fd82c11b1e0a7c002823919f6044c0548b7701662d4c06e40f3809e015c07a83ef01e6445c08c86792552448a08cd117051e44ac7fd820708120d2c09193b681e70a7c67685fb05820a3c192404f809e028407a80e1810a017c08940a1812603cc004404f8232028402780e1021e4412070c08521f600cc1cb90ff087251d42638406809f0214019800301c204ac087913f009e42da095c10f223d02860508119801a0462050c10f006602140509105216e097400182e924ce44fc40084bc814300cc05080e100be43fa050c30309d2028417587cd112e48e434e81e50c1a4402093c06102a5049600490f8823f0104884800d222d045e01183b3198d044601a860280c302dc016806100423e02080c28f036503fe3338b76810f021c04940d584c61052034c61d00d102a61e083a50469017e998842f00be19cc264854b02e6362a02fc05f08ba19cc264845700820f9c99880a901fe0034873916305d203548d340ff891a48ac21282c100ce17fc31182a90d0d02a626483e708ba02a207bc5f32331017e02f845708ba434488a8041231600c4264933107ce10bc2068a13203203dc00c84d90ea6128c41f92ca80bf1174020805f0326010402b85f322c5035624c83b1142604ba02fc05f01fe00cc22b9331085e040400e80d4820300cc33984c90e8a1d4c8fa883f0679017e080805f03423cda080c6910892049c2f980ff81fe00cc02b84c908ae3e6c02390c726620f9c217840d220e0c041e8843f22b24eec71a81ab04ee487480840ff8086010408040f7a22a462c868901900620ed205ece8f22f50136338804d0c3202f40e940b5822e483c357409f81ca01da04dc059228501e606d809f0136027403c80b52129027e04f805481b7015401f8041051e014c04181130021033e09282d2816b026c02a908d040e420204dc3eb016a027403c809b213242747ae9097004e104422483f5104a20e408b409b81b6015407c830d0bfe014c147809d07d619bc05a80f7000e087c1d586bb09b2033c04d819d057503de05a805500a6027414780f70022007c0b881750419033e067820702b503de02a828f0105030e06180c081b701541478055013a02d41f5807907d6014c06d8027019e056c1038f5c81b7036c84e90830182081206dc0c30e924a3441c90a5039642a2061c41502d60aea05ac055006e08ec03393530e7a50ec06d409d80aa04ac11080c9018648bc2fd82c10c2e117c04e82df02a630c408880b51ebe412c850909701ee416a05ac0b521363d8c82780ff20bd02d605a8f5d2092057c82c40b5816a3d4c182822504c502d62748411023e02d4830411f882201fa088c153211a3d6c8239057212603de0b784ed0299027622f80f700aa04ac11080c9018648bc2fd82c1101202740fc825902a604dc0b88181022204e408f4111a13a3f6c088908283033d947b186431eb105c60859061040a415209cc0ff034a3f4209bd08f1ebe3f7484b81a520b5027611c809d03f103de02a812b04720a7413481f900aa04ac14e80f6825704ac07c8054825701542fd8617053a08641d3865503ea07dc37586210cfa0fa208fcf5b212a415c7ec81112101046e95f8269023e07d2064c05300a9030e045805480f318646c6805500f20b7c0fb8239055204d203cc079211a015406182d91002215407c804d1bae04aa061d093060a415a03cc0870191018e02a86710e0e018c03c803704764bcc06183c5026e019409c40c98236015430c80f90ce21c1c1e2812b019214f40e9813b02e2420a08dc61900aa046c07c86710e0e0f1409580c90a7a074c09d908902e309640fe411b89d2015407c81d3025610bc29e8ec6818b41e40be80c5030241da05ec3e10866046a04fc45d0082027c08040a98ba202f204fc5cf00ae0314003922b013e019c11d8eaf01524cc20afc305049d05361828a808223004c011820481ff10440a640c58ce6010422e907f018a0d342a5907509924ccc37d840d104e069a062c04108ba41fc2e781112086414c06280f301fd056e84080271eb1054e030815b20ad054602b8003008d050e1a4943e8277074c219815e801f0074007412fa05e010481b4129854a452206dceaf1bf2036c650411f87ee09a4178410d85820022032c3df00c903e6915826903ea07e407bc2f307ed022e2e3922b0c2e17ec2ed803f055e106c14b81f108b6022c14e826927820752065c0092281022602b808904fa455a05ad2511829022602b808909e643ea044c05706061a44044915907d607ec1ac834d0a960c54691850f1a41022602b800301120164052c45d006a04ea044c6d102a2000c02b836703164552036c06d00ae0104023916b1c161364051808508ea050a036c0a30149012604290b8806b)))) (q (q (ReplayFast.packedGroup 6 0x140c2830e8073017c014801d0112032a014c05f003a00a40658047013e00f403a915501c600d40748f8f004a0424052806c8053015c014910900520a3c02980af215e3fe4053846f009e4482014c029007e02bc3d28039051e3d0c08980531fcd00e605380390143013c0298fb508de3db201fc057018a02848098ac91f3a00e6011840a805300fc0148057016600e414790128073015c01c840b1f3900fe01f80b3851e004405b8082815f1ed411c8237007e180467380d9027e05a2044c00f003a022204fc05f003a062c065401d8be6017c0ed8009008a000c8da805f03b60024022801d013e021480f80bf21ad027e02f8240803b017c2f981db001201140018a13087612d400e809f001e028440b91a9236a08740a4409f80be2efc2068a13096a17cc8d492a12235007602f81db0012011404285f3003a435a022c05f0802027c1a68045015e404c05f90c909ae0fa4217818918564abc78682df10761ea405940af9426101425a90c905d22fc2022c34d0a920114a3d809d07d61eac42a8191182a057407a409f800e027c022944280cb07ac0f6933e808b003c022809d00be00c48864045818e003c151947a801f017c0078065001206ca007c065008a003c8b180a9810a0294035400f80be011403280a922b615148a7800f01ae021485f806b006a09b40ca820103b902a602f804500ca003c8a7915b010a037c035803502c9011602f800f01ae0b9412f8003010a01148e190df05d22a82022c2e50be612c40c9400f801e0b94022400f80be0404022808501520d2c04584b1211a437c04c80af001d02a6080804500060214873801d05d24eac895404580be04040428065229e011c8ad90bf00d6026403a8f91008a007c87e9355060245849ed80a88203017c03280090201035e032822f200d019602f8115051e074408c805f00ae461408a80d701f248ac9798067078a0b7c12c80651542013c8e140d7822e004c08c805f022a0d2406b81e082334aa408a411780be04549548fb6822b0a3c02f805321a6406c8cf80a70a8e49141a2804f0929044e02f80090f6a176c110840d022d01b602b806d22e90436050814a820f186c5c2405b8bd60884664827703ce35c402d41038ce201ba07fc05f021903c61b9806e81cf15642d640e380ae0214078408181c6039c040810281e709949268a4c811f00cca3a405587de0152045c1e3276101fe03f808f1fd901fe00c80131ee5003600692f305be03cc045807e81fb00c43a291f51aca225c279830502ae058434e92850c16149c19485f5114103de14a829b03a903ce01884f30299038604290aa81bb015c042840681b30f7c1dd40d7804e008c89140cf8032032605590ca800b00140bd40b3800a053a058c005041102b60028c5e814300140964099800a041a049c0051da501d600280fc80230014008406fa32603dc8a692a92305001e07b80072299013e052813a809309ec098404583be1282015c1510055005e02b80b0801702dc0234007a306017c9549192800b012400385fd0172002c05680e1013200140cb828f002e3e748c19013004606c200bc0992552002a003c00b000e02b407081150131002e00380ad002e03842138049002e171c125817c800f011400283050d2202b402480e10132001c005807722820e4402340458092028c02280ad01321a4424c81470225011602780e1015a0264002830509da3ea40298202802f02b402280e10132126400491470092005c8cb80b91f4601bc00240178092038404c84990d22005c0048077228d005e00b804581c205fc04c401780921e9404c847d009218040508005060a02642768499000e008c2ed801723da151c18793291e1a1e5c75b8a97087e10bc0b381af0306011403a83e9027a044a03ac00700162dbc518817901ce0a2a027c099000a13b41828bf2809302cc0278099093203848c380490011013e02780b300ea026424c80e10126462a03ac0ad016603848bc809901c201d42f98207013501d62f980cf019201d2067c0e10166026424c800922850326954809880eb026424c803501c202cc003914f22f2185ca0b80b301c245e405082390132001403a942f21a64d2c8d240b38132108c00240ad8132126404940a986e6458a050c0070425026602f809903b609cc04c809302c645ec00291850062027606381408133024c0b18113015602ea049c00902264afc03ac07501b1022e206816d075d021e7d09253002a02f2034c70717463182030c3492326048c204404d9d120132024d2a9234101069548008802f176c20c841b0f1e033a002c049000a03d400b802f851e017c00440178092001407a80070016005c0ed80870012010423b811f21623fec1cc912a802f017c024800501ea005c0178aa50232171c12580da805f012400280f5002e044c95f82a901ad005e004815901250016024800500ae021404c802f003a005c85880a3033100be002808500ae02640018049005e449c858912b222e0a0c239402f810a015c04c80a30be6446c017822322690126030800d000a01640249109223a021403490ae80930184006800500b2013c024911522220d2c02f910d03964834a3c4049810a00cc024834b28f2003c1cf90b4809344f40248069803a0512030c05f00a6044a027c05f06690016002804f06e60544030805f00d2) (ReplayFast.packedGroup 6 0x4404d400b808e00040058011836e092a005c005001e43e402f8005017600040ba80f0801305d47bd807301c10006000805f001a002404292bd017610bc6158547069220ec41c81e901250006000800f0012011c01e8075000a0a94005914922e604148b6838f01463e5a005c05f001a00241528001001e011c01e8075000a00d405280e9048e043400580bb200642ec8a691ed0f5a09aa005c05f0002003c0048047014a201c2ac8e0b09b201b413993bb06b22fcc70781ff18b10026000800f001a4aa4006805f000a015c05580a31f42432c00a8009003e00840089377009a0182004ce8f001900060048001001a017c005805707d60014103811101a201ba005c00d00be015c1f580050156432c00580c501624ddc030811101a1002e02f802d00ae00140eb80cf0351002602f800d008e000404c8009010a002c860916920120064047400b801a011c0008009006602141a480990a8e49040dd4009801a017c02c8035000a02ec8a584e9111a214407780910205000602f800d004e002400e80011f263e6427480a505da3e6a000c00d00be007400480010016023c8b4400b800a00241db8001004e0074042800b0c5e00bc7568028805f0034933889710021f34181807b1262292c92584e927b61a7c1158e6b1956164c1c6401d800a00241db80012296017c94680ba80130024000c05f0002007401780850092055418184e904c6101c08e879724c23cb416b804b1ed100be02f8001000a02ec8a5826310060494182805a803b017c0068001000a015c0178fa1003a3e9a017c00d00ae00040028013005e0a3c00e9016805f017c02b80050351009e02f800500b2015c00480271f42004c0d440278002015c00280271f4e05ac7d240278002015c0028013004e0a3c80b4027801a00761fe826280130034954805f00ae001492980bc800b017c004802f001e00740fc82f3009e48ac1478039000a00c403c803707b619f402a400580be00e4004828f013e00bc007801d03ea08dc0fc82df00ce00d463080370d0a001414383e7004e10bc20686630576014c31f403980be00bc004804f003a019c0fc866f01a60a1c6b1868300f900de02f802f001200740338127013e003c061805f005e002400e8067024e027c00781f504421d142458765089201442258f61209a297c82e400580be0024002809f005e003c00e8067006e02847e083051f0500c601d80f7043d00be02f8009009e00740fc82f32456332407b80da803b017c00e800f009e3324004802f245609bc07b402f803a036c007401d805e007405b8031010602b2018c05f003a00b401c8031006a00bc12c809f007e01c47df82bb2519007602f8039006217fc01a8259001248ac027801d001a017c0048089006e3efc05a947f1f860b7c09a4037801a017c020401d806e007403c403f80be0034016800926d64c5452687dd10f606d4303807f006e08ec01f4039801a0964013825b00be009c02180310bfe00d4017809f018500c607f809f007200c4017810b030d00e602f803101fe00bc12c809f0012013c03c803b043e09dc085806300723a9a018c04f010233b403c805f001a00240408107013e03fc0178259006205dca0587df04aa0d2c1138f4f00323de2018c05f013e00c407f802f014d02060068259009e020405780b30076087c13b818d04a502ce0408078815f017c04f80ff005e096402780c100be00c4031874504ee1d9410f8219007608847ae904914be425a040c05f013e00c407f802f0102029e06081d6810300340178259013e05dc057940a80e3017c01a85ff1f95014e1a4800c803b017c004823b19d60072027c05f014e013c55680f90011013e02f8009014e001402982fb0102003c050805f0102143400480a717420c4c1d3839b074a014c01d801104760854757804f0b8e01c406680e68143017c0068349103e09640fc82df01424aa4753408180be00240538ba106260e949bd803b0c021e942ed87b50466106c04085c707a902be3ef93150575029e02f8009051e017c0068009014e07d40fb825905be51fa053c20f01060042050c05f05b249c440180d50181027e02f80530011018e9b4800c80b747fc006403f81e6003201cc00d05464d3a014c00d06921d2c9fc8bfd059e2f6c5ee82430f5211c42b385150b1a09fc20180ea803b03dc10b400d80be00a40068fad003a454402b917b0072003c02991190226435201cc05f005200748a8828f00be00a40068fad007246b400e901d002603f488c403980be00a400e915100ae45ec0068fad051e03e4029901d061a2ab411890830042016c0eb800e801b017c014801d22a2015c8bd82c10bfe46b41a9800f001a4462014c029001e00e402b803f00c60314016844b0346432414781d70032404a044d22b0551018e04480390052003c03c802d03ae0704a0e828f01da0b0416585ff00c646ea01fc03f0113014c01c403f80be00e402b803f006a02248bf8029001e00e402b844924de4422044c03f00be00a400780350bfe0224002809f204646dc00c844918fa447a04fc05f0a8e00d4014800f09d250640538ec7204210bc0e9846f2371022686c941921b500fe01c803f0112001407f8f431eda151c05394030141022601c805721923e7404c90130a8e029c92280d1028500fe01c8029001e009c21080572192)) (q (ReplayFast.packedGroup 4 0x14019800f011a007c03a84b10055001e0028001000e00240198025001e17cc0518f4880130034000800900160d2c55081eb01f5002e00680050002000c00380850522088c087903e801300040068003000a001c174800900160d2c0428ff28017003400081ed01f50026002800105d200cc012800f0146021479d40078002001400382e900160214004400b801a0004002801b01f60b540f28c42801300340008005012e17cc019800f01463dca003c00107620032001c00500060002002c005008a0006006800125520022000c009000a02ac02f800d0012015c002828f202a001c00780012196021c1a480610cea0dcca1181d3231e10bc22492b304b201a2003c05f0012015c002910d00be001400480570002039400380b91f420324006805f0046002402b8005051e4054009834f01290026006805f001602140238011001e00cc00b800901324fe41a490ff215604cc7fa400980be0044007800b010a01740058011001e006400a8009220d006600b80112816003a00bc05f001a002c0088015010a01ac01a800f100e0d2400b83011d62016c8b580910ff9005e006800b069200440078085008e0374855809906423fd200ac0a900150046023800b010a028c0868273002e0c3a005c005001604a408780008017001402380010016) (q (ReplayFast.packedGroup 2 0x4002800d00be002c00380090336070c000800300be001c1ff40098012002e0028001000e00cc1bf800e8013001402f8001001a0024003808506ba0502004c00d00020014001805f000e00240f1800b286644ca005c001001a022c00240098002017c04c81c8800f001c000809d0019001e0038001001a) (ReplayFast.packedGroup 0 0x53001a0004001806501f5000e0008003000a00cc03b800e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36032 : (runProg 6 (evenMask 217) (s36032,get4 s36032 0) p36032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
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
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h25 h37 h50 h66 h75 h77 h85 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z6931 u75 75),(R u1 Z3 1)⟩,⟨Z953,Z4718,Z953,Z953⟩,⟨Z1799,Z5268,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6030,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3824,(R Z7109 u85 85),(R u65 Z221 65)⟩,⟨Z1160,Z4903,Z1160,Z1160⟩,⟨(R u48 Z2048 48),Z5432,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2985 122),(R (R Z6245 u75 75) u85 85),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z386,Z4102,(R (R Z7314 u75 75) u116 116),Z386⟩,⟨(R u25 Z1374 25),Z5011,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2227,Z5615,Z2227,Z2227⟩,⟨(R Z3181 u58 58),Z6585,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z617,Z4406,(R Z7576 u85 85),Z617⟩,⟨(R u96 Z1559 96),Z5145,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z5767,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,(R Z6770 u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R Z6978 u85 85),(R u1 Z89 1)⟩,⟨Z989,Z4749,Z989,Z989⟩,⟨(R u98 Z1857 98),Z5296,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 Z2776 118),Z6085,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z282,Z3862,(R Z7161 u116 116),Z282⟩,⟨Z1194,Z4926,Z1194,Z1194⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5505,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3029,Z6365,Z3029,Z3029⟩⟩,⟨⟨Z475,Z4170,(R (R Z7342 u75 75) u85 85),Z475⟩,⟨(R u32 Z1419 32),Z5045,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z5657,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3254,(R Z6660 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z715,Z4478,(R (R Z7654 u85 85) u116 116),Z715⟩,⟨(R u96 Z1602 96),Z5184,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z5831,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z6811,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3675,Z7039,(R Z139 u75 75)⟩,⟨Z1029,Z4774,Z1029,Z1029⟩,⟨(R u37 Z1978 37),Z5336,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2818,Z6134,Z2818,Z2818⟩⟩,⟨⟨Z320,Z3880,Z7208,Z320⟩,⟨(R u96 Z1229 96),Z4951,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2161 u34 34) u58 58),Z5541,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R Z3074 u58 58),Z6424,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z497,Z4242,(R Z7489 u85 85),Z497⟩,⟨(R u96 Z1457 96),Z5067,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u13 Z2308 13),Z5695,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6718,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z4542,Z7780,(R Z774 u77 77)⟩,⟨(R u96 Z1643 96),Z5212,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z5858,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3467,Z6867,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z167,Z3715,(R Z7067 u75 75),Z167⟩,⟨Z1103,Z4847,Z1103,Z1103⟩,⟨Z2023,Z5378,Z2023,Z2023⟩,⟨(R Z2864 u54 54),(R Z6188 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z349,Z4030,(R Z7259 u116 116),Z349⟩,⟨(R u25 Z1309 25),Z4977,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2199,Z5571,Z2199,Z2199⟩,⟨Z3135,(R (R Z6469 u85 85) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R Z533 u9 9),Z4306,Z7537,(R Z533 u9 9)⟩,⟨(R u32 Z1521 32),Z5116,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z5728,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z6744,Z3341,Z3341⟩⟩,⟨⟨(R u50 Z896 50),Z4634,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u98 Z1749 98),Z5251,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2485 112),Z5958,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,(R Z6901 u75 75),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z6952,(R u65 Z26 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4733,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1815 u97 97),Z5275,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2641 50),(R Z6038 u75 75),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z260,Z3828,(R Z7116 u85 85),Z260⟩,⟨Z1164,Z4909,Z1164,Z1164⟩,⟨(R u112 Z2064 112),Z5441,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z6260 u75 75),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z401,Z4118,(R (R Z7320 u75 75) u85 85),Z401⟩,⟨Z1380,Z5020,Z1380,Z1380⟩,⟨(R Z2237 u75 75),Z5631,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u122 Z3191 122),Z6595,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u13 Z634 13),Z4422,Z7603,(R u13 Z634 13)⟩,⟨(R u32 Z1573 32),Z5160,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),Z5782,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3417,(R Z6777 u75 75),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,(R Z7003 u116 116),(R u1 Z99 1)⟩,⟨Z993,Z4758,Z993,Z993⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5302,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6094,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z289,Z3868,Z7172,Z289⟩,⟨(R Z1198 u85 85),Z4930,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2116,Z5519,Z2116,Z2116⟩,⟨Z3033,Z6388,Z3033,Z3033⟩⟩,⟨⟨Z479,Z4194,(R Z7368 u75 75),Z479⟩,⟨(R u32 Z1426 32),Z5053,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z5668,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3259,(R Z6668 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R Z720 u77 77),Z4494,(R (R Z7667 u85 85) u116 116),(R Z720 u77 77)⟩,⟨(R u96 Z1606 96),Z5192,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z5836,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z154,Z3683,Z7046,Z154⟩,⟨(R Z1039 u116 116),Z4778,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1989 37),Z5353,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2822,(R Z6148 u116 116),Z2822,Z2822⟩⟩,⟨⟨Z328,Z3884,(R Z7215 u85 85),Z328⟩,⟨(R u96 Z1238 96),Z4961,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z5550,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨(R u122 Z3081 122),Z6433,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R Z506 u66 66),Z4258,Z7497,(R Z506 u66 66)⟩,⟨(R u25 (R u13 Z1483 13) 25),Z5071,(R u25 (R u13 Z1483 13) 25),(R u25 (R u13 Z1483 13) 25)⟩,⟨(R u13 Z2314 13),Z5699,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3321,(R Z6725 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4570,(R Z7786 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5224,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z5864,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,(R Z6873 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3758,Z7088,Z175⟩,⟨(R u118 Z1134 118),Z4862,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2027 u101 101),Z5393,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u118 Z2870 118),Z6208,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z353,Z4054,(R Z7272 u116 116),Z353⟩,⟨(R u25 Z1315 25),Z4994,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2203,Z5579,Z2203,Z2203⟩,⟨Z3145,(R Z6477 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z537,Z4326,Z7550,Z537⟩,⟨(R u32 Z1531 32),Z5128,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z5736,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3355,Z6750,Z3355,Z3355⟩⟩,⟨⟨(R u50 Z901 50),Z4670,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5255,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2514 113),(R Z5968 u75 75),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,Z6908,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3579,Z6958,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z971,Z4737,Z971,Z971⟩,⟨Z1828,Z5287,Z1828,Z1828⟩,⟨Z2646,Z6050,Z2646,Z2646⟩⟩,⟨⟨Z265,Z3832,Z7141,Z265⟩,⟨Z1173,Z4916,Z1173,Z1173⟩,⟨(R u112 Z2071 112),Z5484,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R Z6278 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4134,(R Z7328 u75 75),(R u65 Z441 65)⟩,⟨(R Z1408 u89 89),Z5034,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2241 u75 75),Z5637,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3235,Z6640,Z3235,Z3235⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4442,Z7616,(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1578 32),Z5171,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z5810,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3425,Z6797,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R Z7016 u116 116),(R u1 Z103 1)⟩,⟨Z1010,Z4763,Z1010,Z1010⟩,⟨(R (R Z1950 u34 34) u54 54),Z5306,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2795,(R Z6105 u75 75),Z2795,Z2795⟩⟩,⟨⟨(R Z296 u66 66),Z3872,(R Z7179 u75 75),(R Z296 u66 66)⟩,⟨(R u32 Z1206 32),Z4934,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2134 u97 97),Z5526,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3044,Z6400,Z3044,Z3044⟩⟩,⟨⟨(R Z483 u9 9),Z4210,(R Z7381 u75 75),(R Z483 u9 9)⟩,⟨(R u96 Z1440 96),Z5059,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),Z5679,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,Z6696,Z3264,Z3264⟩⟩,⟨⟨(R u13 Z735 13),Z4510,(R (R Z7674 u85 85) u116 116),(R u13 Z735 13)⟩,⟨(R u32 Z1629 32),Z5197,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),Z5841,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,(R Z6825 u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3701,(R Z7054 u75 75),Z159⟩,⟨(R (R Z1064 u17 17) u53 53),Z4811,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1996,Z5360,Z1996,Z1996⟩,⟨Z2833,Z6168,Z2833,Z2833⟩⟩,⟨⟨Z335,Z3982,Z7226,Z335⟩,⟨(R u96 Z1245 96),Z4967,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2177 98),Z5561,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3105,Z6444,Z3105,Z3105⟩⟩,⟨⟨(R Z511 u66 66),Z4274,(R Z7505 u85 85),(R Z511 u66 66)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5096,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R Z2342 u101 101),Z5704,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4586,(R Z7821 u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5229,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z5868,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3509,Z6884,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z185,Z3762,Z7094,Z185⟩,⟨(R u118 Z1140 118),Z4876,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2032 48),Z5397,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6220,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z374,Z4070,(R Z7281 u116 116),Z374⟩,⟨Z1350,Z4998,Z1350,Z1350⟩,⟨Z2208,Z5585,Z2208,Z2208⟩,⟨Z3152,(R Z6486 u85 85),Z3152,Z3152⟩⟩,⟨⟨Z588,Z4370,(R Z7556 u116 116),Z588⟩,⟨(R u32 Z1535 32),Z5134,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z5745,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨Z1783,Z5259,Z1783,Z1783⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z5981 u85 85),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3536,Z6915,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3616,Z6970,(R u1 Z40 1)⟩,⟨Z984,Z4743,Z984,Z984⟩,⟨(R u98 Z1845 98),Z5291,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6066,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z275,Z3858,Z7154,Z275⟩,⟨Z1184,Z4922,Z1184,Z1184⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨Z3018,(R Z6287 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z471,Z4154,(R (R Z7336 u75 75) u85 85),Z471⟩,⟨(R (R Z1412 u75 75) u89 89),Z5040,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2248 48),Z5645,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3250,Z6650,Z3250,Z3250⟩⟩,⟨⟨(R u13 Z678 13),Z4462,(R Z7622 u116 116),(R u13 Z678 13)⟩,⟨(R u32 Z1582 32),Z5178,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z5826,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,Z6804,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R Z7023 u116 116),(R u65 Z118 65)⟩,⟨Z1017,Z4770,Z1017,Z1017⟩,⟨(R u98 Z1968 98),Z5330,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6118,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z308,Z3876,(R Z7187 u75 75),Z308⟩,⟨(R u32 Z1215 32),Z4940,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2143,Z5534,Z2143,Z2143⟩,⟨Z3049,Z6413,Z3049,Z3049⟩⟩,⟨⟨Z489,Z4226,(R (R Z7387 u75 75) u116 116),Z489⟩,⟨(R u96 Z1450 96),Z5063,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z5687,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6713,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z749,Z4526,(R Z7684 u85 85),Z749⟩,⟨(R u32 Z1636 32),Z5202,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),Z5849,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,(R Z6850 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3707,(R Z7061 u75 75),Z163⟩,⟨Z1095,Z4819,Z1095,Z1095⟩,⟨Z2013,Z5368,Z2013,Z2013⟩,⟨Z2837,Z6182,Z2837,Z2837⟩⟩,⟨⟨Z342,Z4002,(R Z7234 u85 85),Z342⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4972,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2189,Z5565,Z2189,Z2189⟩,⟨Z3121,(R Z6460 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z522,Z4290,(R Z7511 u85 85),Z522⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5109,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5714,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3333,(R Z6736 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4614,(R Z7839 u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1655 96),Z5236,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z5899,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,Z6892,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3780,(R Z7101 u116 116),(R Z189 u66 66)⟩,⟨Z1149,Z4888,Z1149,Z1149⟩,⟨(R u48 Z2041 48),Z5407,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),(R Z6238 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z4086,(R Z7307 u75 75),Z379⟩,⟨(R Z1354 u89 89),Z5004,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2214,Z5597,Z2214,Z2214⟩,⟨Z3157,(R Z6492 u85 85),Z3157,Z3157⟩⟩,⟨⟨(R Z612 u75 75),Z4390,(R Z7569 u85 85),(R Z612 u75 75)⟩,⟨(R u96 Z1549 96),Z5139,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),Z5750,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,Z6763,Z3392,Z3392⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4702,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5264,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z6008 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3553,(R (R Z6920 u75 75) u85 85),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3561,Z6946,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z958 u17 17) u51 51),Z4722,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1812 u97 97),Z5270,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2626 u116 116),Z6034,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3825,(R Z7111 u85 85),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1161,Z4904,Z1161,Z1161⟩,⟨(R u48 Z2050 48),Z5436,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2988 122),(R (R Z6246 u75 75) u85 85),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z391,Z4106,(R Z7316 u75 75),Z391⟩,⟨(R u25 Z1375 25),Z5013,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2229,Z5616,Z2229,Z2229⟩,⟨(R Z3182 u54 54),Z6586,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u13 Z621 13),Z4410,(R Z7577 u85 85),(R u13 Z621 13)⟩,⟨(R u96 Z1560 96),Z5146,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3399,(R Z6772 u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z6980 u85 85),(R u1 Z90 1)⟩,⟨Z990,Z4751,Z990,Z990⟩,⟨(R u98 Z1859 98),Z5298,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u118 Z2780 118),Z6086,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z283,Z3863,(R Z7162 u116 116),Z283⟩,⟨(R Z1195 u85 85),Z4927,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2110,Z5508,Z2110,Z2110⟩,⟨Z3030,Z6367,Z3030,Z3030⟩⟩,⟨⟨Z476,Z4182,(R Z7363 u75 75),Z476⟩,⟨(R u32 Z1420 32),Z5046,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z5658,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3255,(R Z6665 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z716,Z4482,(R Z7656 u85 85),Z716⟩,⟨(R u96 Z1603 96),Z5185,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),Z5832,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,(R Z6812 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3677,Z7040,Z141⟩,⟨Z1036,Z4775,Z1036,Z1036⟩,⟨(R u37 Z1981 37),Z5337,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2819,Z6136,Z2819,Z2819⟩⟩,⟨⟨(R Z323 u5 5),Z3881,Z7211,(R Z323 u5 5)⟩,⟨(R u96 Z1232 96),Z4955,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5543,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R Z3075 u58 58),(R Z6425 u116 116),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z498,Z4246,Z7492,Z498⟩,⟨(R u96 Z1458 96),Z5068,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u37 (R u13 Z2310 13) 37),Z5696,(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨Z3317,(R Z6719 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z775 u75 75),Z4546,Z7781,(R Z775 u75 75)⟩,⟨(R u96 Z1644 96),Z5217,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2469 48),Z5859,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3488,Z6868,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3716,Z7082,Z172⟩,⟨Z1116,Z4848,Z1116,Z1116⟩,⟨(R Z2024 u101 101),Z5379,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2865,Z6198,Z2865,Z2865⟩⟩,⟨⟨Z350,Z4034,Z7261,Z350⟩,⟨(R u25 Z1310 25),Z4983,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2200,Z5574,Z2200,Z2200⟩,⟨Z3138,(R (R Z6470 u85 85) u116 116),Z3138,Z3138⟩⟩,⟨⟨(R Z534 u9 9),Z4310,Z7538,(R Z534 u9 9)⟩,⟨(R u32 Z1522 32),Z5122,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z5730,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,Z6746,Z3351,Z3351⟩⟩,⟨⟨Z897,Z4642,Z897,Z897⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5252,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),Z5960,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,Z6903,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R Z6953 u116 116),(R u65 Z28 65)⟩,⟨Z967,Z4734,Z967,Z967⟩,⟨(R Z1817 u97 97),Z5277,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 Z2642 50),(R Z6040 u75 75),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z261,Z3829,(R Z7117 u85 85),Z261⟩,⟨Z1165,Z4910,Z1165,Z1165⟩,⟨(R u112 Z2065 112),Z5459,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z6265 u75 75),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z403,Z4122,(R Z7323 u75 75),Z403⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨(R Z2238 u75 75),Z5632,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3211,Z6597,Z3211,Z3211⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4426,Z7604,(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u32 Z1575 32),Z5164,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),Z5785,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3418,(R Z6778 u75 75),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z7005,(R u1 Z100 1)⟩,⟨Z995,Z4760,Z995,Z995⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5303,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6098,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z293,Z3869,(R Z7174 u75 75),Z293⟩,⟨(R Z1200 u85 85),Z4931,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2130 u97 97),Z5521,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3035,Z6393,Z3035,Z3035⟩⟩,⟨⟨(R Z480 u9 9),Z4198,(R Z7369 u75 75),(R Z480 u9 9)⟩,⟨(R u32 Z1430 32),Z5056,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),Z5669,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R Z6670 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z721 u77 77),Z4498,(R Z7669 u85 85),(R Z721 u77 77)⟩,⟨(R u96 Z1607 96),Z5193,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),Z5837,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3447,(R Z6820 u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z155,Z3684,(R Z7047 u116 116),Z155⟩,⟨(R Z1040 u116 116),Z4779,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1990 37),Z5356,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2823,Z6153,Z2823,Z2823⟩⟩,⟨⟨Z329,Z3885,Z7220,Z329⟩,⟨(R u96 Z1241 96),Z4964,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2171 98),Z5551,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u122 Z3082 122),Z6434,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R Z507 u66 66),Z4262,Z7499,(R Z507 u66 66)⟩,⟨(R u25 Z1484 25),Z5072,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u37 (R u13 Z2315 13) 37),Z5700,(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨Z3323,Z6727,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4574,Z7792,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5225,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),Z5865,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,Z6879,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,Z3759,(R Z7089 u116 116),Z176⟩,⟨(R u118 Z1137 118),Z4864,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2028,Z5394,Z2028,Z2028⟩,⟨Z2876,(R Z6209 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z354,Z4058,Z7274,Z354⟩,⟨(R Z1333 u58 58),Z4995,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2204,Z5580,Z2204,Z2204⟩,⟨Z3146,(R Z6478 u85 85),Z3146,Z3146⟩⟩,⟨⟨(R Z538 u9 9),Z4342,Z7551,(R Z538 u9 9)⟩,⟨(R u32 Z1532 32),Z5131,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z5738,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,Z6751,Z3359,Z3359⟩⟩,⟨⟨(R u50 Z902 50),Z4674,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3530,Z6910,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R Z6959 u85 85),(R u1 Z36 1)⟩,⟨Z979,Z4738,Z979,Z979⟩,⟨(R Z1840 u34 34),Z5288,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2647,(R Z6053 u85 85),Z2647,Z2647⟩⟩,⟨⟨Z267,Z3852,Z7143,Z267⟩,⟨Z1174,Z4919,Z1174,Z1174⟩,⟨(R u112 Z2073 112),Z5487,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,(R Z6280 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4138,(R Z7330 u75 75),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5035,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨Z3236,Z6646,Z3236,Z3236⟩⟩,⟨⟨Z671,Z4446,Z7617,Z671⟩,⟨(R u32 Z1579 32),Z5172,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z5816,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,Z6799,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,Z7018,(R u1 Z104 1)⟩,⟨Z1014,Z4767,Z1014,Z1014⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5308,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2796,(R Z6106 u75 75),Z2796,Z2796⟩⟩,⟨⟨(R Z298 u66 66),Z3873,(R Z7181 u75 75),(R Z298 u66 66)⟩,⟨(R u32 Z1209 32),Z4935,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2135 u97 97),Z5528,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3045,(R Z6401 u85 85),Z3045,Z3045⟩⟩,⟨⟨(R Z484 u9 9),Z4214,(R Z7382 u75 75),(R Z484 u9 9)⟩,⟨(R u96 Z1444 96),Z5060,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z5680,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6697,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 Z737 13),Z4514,(R (R Z7676 u85 85) u116 116),(R u13 Z737 13)⟩,⟨(R u32 Z1630 32),Z5198,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2458 48),Z5842,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,(R Z6827 u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3703,(R Z7055 u75 75),Z160⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4814,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2002,Z5361,Z2002,Z2002⟩,⟨Z2834,(R Z6170 u75 75),Z2834,Z2834⟩⟩,⟨⟨Z336,Z3986,(R Z7229 u85 85),Z336⟩,⟨(R u96 Z1247 96),Z4968,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u122 (R u98 Z2179 98) 122),Z5562,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3108,Z6448,Z3108,Z3108⟩⟩,⟨⟨Z517,Z4278,(R (R Z7506 u85 85) u116 116),Z517⟩,⟨(R (R Z1514 u85 85) u89 89),Z5097,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5706,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3327,(R Z6732 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4590,(R Z7822 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5230,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z5870,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3510,(R Z6885 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z186,Z3763,(R Z7095 u85 85),Z186⟩,⟨(R u118 Z1141 118),Z4880,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2035 48),Z5402,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6226,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z375,Z4074,(R Z7282 u116 116),Z375⟩,⟨(R u122 Z1351 122),Z4999,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2209,Z5586,Z2209,Z2209⟩,⟨Z3153,(R Z6488 u85 85),Z3153,Z3153⟩⟩,⟨⟨Z590,Z4374,Z7562,Z590⟩,⟨(R u96 Z1546 96),Z5136,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z5746,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R Z6758 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z930 u66 66),Z4690,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5260,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z5982 u85 85),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3540,Z6916,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R Z6973 u85 85),(R u1 Z41 1)⟩,⟨Z985,Z4744,Z985,Z985⟩,⟨(R u98 Z1846 98),Z5292,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2718 113),Z6074,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z276,Z3859,Z7156,Z276⟩,⟨Z1191,Z4923,Z1191,Z1191⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6288 u75 75),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4158,(R (R (R Z7337 u75 75) u85 85) u116 116),Z472⟩,⟨Z1413,Z5041,Z1413,Z1413⟩,⟨(R u48 Z2249 48),Z5646,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,Z6652,Z3251,Z3251⟩⟩,⟨⟨(R u13 Z680 13),Z4466,Z7628,(R u13 Z680 13)⟩,⟨(R u96 Z1599 96),Z5181,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z5827,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,Z6805,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R Z7025 u116 116),(R u65 Z126 65)⟩,⟨Z1018,Z4771,Z1018,Z1018⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5332,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6121 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z309,Z3877,Z7202,Z309⟩,⟨(R u32 Z1218 32),Z4944,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2157 u34 34) u58 58),Z5537,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3051,Z6414,Z3051,Z3051⟩⟩,⟨⟨Z491,Z4230,(R Z7393 u75 75),Z491⟩,⟨(R u96 Z1451 96),Z5064,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),Z5691,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6714,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4530,(R Z7687 u85 85),(R (R Z771 u75 75) u77 77)⟩,⟨(R u32 Z1637 32),Z5205,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2462 48),Z5852,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3463,Z6855,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3708,(R (R Z7062 u75 75) u116 116),Z164⟩,⟨Z1096,Z4841,Z1096,Z1096⟩,⟨Z2020,Z5369,Z2020,Z2020⟩,⟨Z2838,(R Z6185 u85 85),Z2838,Z2838⟩⟩,⟨⟨Z346,Z4006,(R Z7236 u85 85),Z346⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4973,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2191,Z5566,Z2191,Z2191⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6465 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z529,Z4294,Z7532,Z529⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5111,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5720,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3335,Z6739,Z3335,Z3335⟩⟩,⟨⟨Z883,Z4618,(R Z7842 u116 116),Z883⟩,⟨(R u96 Z1656 96),Z5237,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),(R Z5907 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3517,Z6894,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3820,Z7103,(R Z190 u66 66)⟩,⟨Z1152,Z4889,Z1152,Z1152⟩,⟨(R u48 Z2044 48),Z5414,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2975 122),(R Z6242 u75 75),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z380,Z4090,(R (R Z7308 u75 75) u85 85),Z380⟩,⟨Z1360,Z5007,Z1360,Z1360⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,⟨Z3158,Z6573,Z3158,Z3158⟩⟩,⟨⟨(R Z613 u75 75),Z4394,(R Z7571 u85 85),(R Z613 u75 75)⟩,⟨(R u96 Z1556 96),Z5141,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),Z5751,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R Z6765 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z936,Z4706,Z936,Z936⟩,⟨Z1796,Z5265,Z1796,Z1796⟩,⟨(R u113 Z2614 113),Z6016,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3555,(R Z6923 u75 75),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z6947 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4726,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1813 u97 97),Z5271,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 Z2639 50),Z6035,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z247,Z3826,(R (R Z7112 u85 85) u116 116),Z247⟩,⟨Z1162,Z4906,Z1162,Z1162⟩,⟨(R u112 Z2058 112),Z5437,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2991 122),(R (R Z6248 u75 75) u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z392,Z4110,(R Z7318 u75 75),Z392⟩,⟨(R u25 Z1376 25),Z5015,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2232,Z5626,Z2232,Z2232⟩,⟨(R (R Z3184 u54 54) u58 58),Z6588,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u13 Z622 13),Z4414,Z7598,(R u13 Z622 13)⟩,⟨(R u96 Z1561 96),Z5147,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),Z5775,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,(R (R Z6773 u75 75) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z6981 u85 85),(R u1 Z91 1)⟩,⟨Z991,Z4754,Z991,Z991⟩,⟨(R Z1869 u116 116),Z5299,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6087,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z287,Z3864,Z7168,Z287⟩,⟨(R Z1196 u85 85),Z4928,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,Z5515,Z2112,Z2112⟩,⟨Z3031,(R Z6377 u116 116),Z3031,Z3031⟩⟩,⟨⟨Z477,Z4186,(R (R Z7364 u75 75) u116 116),Z477⟩,⟨(R u32 Z1424 32),Z5049,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),Z5661,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3256,(R Z6666 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R Z718 u77 77),Z4486,(R Z7658 u85 85),(R Z718 u77 77)⟩,⟨(R u96 Z1604 96),Z5186,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z5833,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3443,Z6814,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R Z7041 u85 85),Z152⟩,⟨(R Z1037 u116 116),Z4776,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1984,Z5338,Z1984,Z1984⟩,⟨Z2820,Z6142,Z2820,Z2820⟩⟩,⟨⟨Z325,Z3882,Z7213,Z325⟩,⟨(R u96 Z1235 96),Z4959,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2164 98),Z5547,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3077,(R Z6426 u116 116),Z3077,Z3077⟩⟩,⟨⟨Z501,Z4250,Z7494,Z501⟩,⟨Z1466,Z5069,Z1466,Z1466⟩,⟨(R u37 Z2312 37),Z5697,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3319,Z6722,Z3319,Z3319⟩⟩,⟨⟨Z777,Z4550,(R Z7783 u116 116),Z777⟩,⟨(R u96 Z1645 96),Z5220,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z5862,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R Z6870 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R Z7083 u85 85),Z173⟩,⟨(R Z1119 u54 54),Z4854,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z2025 u101 101),Z5381,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2866 u54 54),Z6200,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z351,Z4046,Z7263,Z351⟩,⟨(R u25 Z1312 25),Z4985,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2201,Z5575,Z2201,Z2201⟩,⟨Z3141,(R (R Z6471 u85 85) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z535 u9 9),Z4314,(R Z7546 u116 116),(R Z535 u9 9)⟩,⟨(R u32 Z1523 32),Z5125,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z5731,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,Z6747,Z3352,Z3352⟩⟩,⟨⟨(R u50 Z898 50),Z4646,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5253,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,Z6904,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z6955,(R u65 Z29 65)⟩,⟨Z968,Z4735,Z968,Z968⟩,⟨Z1818,Z5280,Z1818,Z1818⟩,⟨(R u50 Z2643 50),Z6046,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z262,Z3830,Z7138,Z262⟩,⟨Z1167,Z4913,Z1167,Z1167⟩,⟨(R u112 Z2067 112),Z5462,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z6267 u75 75),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z404,Z4126,(R Z7325 u75 75),Z404⟩,⟨Z1404,Z5031,Z1404,Z1404⟩,⟨(R Z2239 u75 75),Z5633,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3222,Z6600,Z3222,Z3222⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4434,(R Z7612 u116 116),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1576 32),Z5166,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),Z5787,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,Z7007,(R u1 Z101 1)⟩,⟨Z999,Z4761,Z999,Z999⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5304,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6100,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R Z294 u66 66),Z3870,(R Z7175 u75 75),(R Z294 u66 66)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨(R Z2131 u97 97),Z5524,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3038,Z6395,Z3038,Z3038⟩⟩,⟨⟨(R Z481 u9 9),Z4202,(R (R Z7377 u75 75) u116 116),(R Z481 u9 9)⟩,⟨(R u32 Z1431 32),Z5057,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),Z5670,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3261,(R Z6672 u116 116),Z3261,Z3261⟩⟩,⟨⟨Z723,Z4502,(R Z7671 u85 85),Z723⟩,⟨(R u96 Z1608 96),Z5195,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2453,Z5838,Z2453,Z2453⟩,⟨Z3449,(R Z6822 u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z156,Z3688,Z7049,Z156⟩,⟨(R Z1041 u116 116),Z4782,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1992 37),Z5357,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2829,Z6154,Z2829,Z2829⟩⟩,⟨⟨Z330,Z3886,(R Z7221 u116 116),Z330⟩,⟨(R u96 Z1242 96),Z4965,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u122 Z2172 122),Z5559,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3094 122),Z6436,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R Z509 u66 66),Z4266,Z7500,(R Z509 u66 66)⟩,⟨(R u25 (R u13 Z1485 13) 25),Z5082,(R u25 (R u13 Z1485 13) 25),(R u25 (R u13 Z1485 13) 25)⟩,⟨Z2327,Z5701,Z2327,Z2327⟩,⟨Z3324,Z6729,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4578,Z7796,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5227,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z5866,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z6880,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z177,Z3760,Z7091,Z177⟩,⟨Z1138,Z4866,Z1138,Z1138⟩,⟨(R Z2029 u101 101),Z5395,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2891 u116 116),(R Z6212 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z359,Z4062,Z7277,Z359⟩,⟨Z1347,Z4996,Z1347,Z1347⟩,⟨Z2205,Z5581,Z2205,Z2205⟩,⟨Z3147,(R Z6480 u85 85),Z3147,Z3147⟩⟩,⟨⟨Z565,Z4346,(R Z7553 u116 116),Z565⟩,⟨(R u32 Z1533 32),Z5132,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z5743,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z6752 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u50 Z903 50),Z4678,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1770,Z5257,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z5977,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z6911 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,Z6964,(R u1 Z37 1)⟩,⟨Z980,Z4739,Z980,Z980⟩,⟨Z1843,Z5289,Z1843,Z1843⟩,⟨Z2648,(R Z6054 u85 85),Z2648,Z2648⟩⟩,⟨⟨(R Z268 u5 5),Z3854,Z7144,(R Z268 u5 5)⟩,⟨Z1180,Z4920,Z1180,Z1180⟩,⟨(R u112 Z2074 112),Z5488,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R Z6285 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z459,Z4142,(R Z7331 u75 75),Z459⟩,⟨(R (R Z1410 u75 75) u89 89),Z5036,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),Z5641,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3248,Z6648,Z3248,Z3248⟩⟩,⟨⟨(R u13 Z676 13),Z4450,(R Z7619 u116 116),(R u13 Z676 13)⟩,⟨(R u32 Z1580 32),Z5173,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z5817,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3428,(R Z6800 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,Z7020,(R u65 Z115 65)⟩,⟨Z1015,Z4768,Z1015,Z1015⟩,⟨(R u118 Z1966 118),Z5309,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2797,(R Z6108 u75 75),Z2797,Z2797⟩⟩,⟨⟨(R Z299 u66 66),Z3874,(R Z7184 u75 75),(R Z299 u66 66)⟩,⟨(R u32 Z1210 32),Z4936,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,Z5529,Z2136,Z2136⟩,⟨Z3046,(R Z6402 u85 85),Z3046,Z3046⟩⟩,⟨⟨Z486,Z4218,(R (R Z7384 u75 75) u116 116),Z486⟩,⟨(R u96 Z1445 96),Z5061,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z5685,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6700,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u13 Z739 13),Z4518,(R (R Z7677 u85 85) u116 116),(R u13 Z739 13)⟩,⟨(R u32 Z1634 32),Z5199,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2459 48),Z5845,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3456,(R Z6828 u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3704,(R (R Z7056 u75 75) u85 85),Z161⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4817,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2009,Z5362,Z2009,Z2009⟩,⟨Z2835,Z6178,Z2835,Z2835⟩⟩,⟨⟨Z340,Z3994,(R Z7231 u85 85),Z340⟩,⟨(R u25 Z1255 25),Z4969,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u98 Z2180 98),Z5563,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3109,(R Z6457 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z518,Z4282,(R Z7508 u85 85),Z518⟩,⟨(R (R Z1515 u77 77) u89 89),Z5107,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2344 u77 77),Z5707,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3328,Z6734,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4598,Z7828,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5233,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z5871,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3512,Z6887,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z187,Z3764,Z7098,Z187⟩,⟨(R Z1142 u85 85),Z4881,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),Z5404,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),Z6230,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,Z4078,Z7288,Z377⟩,⟨(R u122 Z1352 122),Z5000,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2211,Z5588,Z2211,Z2211⟩,⟨Z3155,(R Z6489 u85 85),Z3155,Z3155⟩⟩,⟨⟨Z591,Z4378,Z7563,Z591⟩,⟨(R u96 Z1547 96),Z5137,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z5748,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,Z6760,Z3385,Z3385⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4694,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5261,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),(R Z6005 u116 116),(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58)⟩,⟨Z3542,(R Z6918 u75 75),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3618,(R Z6975 u85 85),(R u1 Z43 1)⟩,⟨Z986,Z4745,Z986,Z986⟩,⟨(R u98 Z1848 98),Z5293,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 Z2774 118),Z6076,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z277,Z3860,Z7157,Z277⟩,⟨Z1192,Z4924,Z1192,Z1192⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5497,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6350,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z473,Z4162,(R (R Z7339 u75 75) u85 85),Z473⟩,⟨(R u32 Z1414 32),Z5042,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),Z5649,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3252,(R Z6657 u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u13 Z681 13),Z4470,Z7629,(R u13 Z681 13)⟩,⟨(R u96 Z1600 96),Z5182,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z5828,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,(R Z6806 u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R Z7026 u116 116),(R u65 Z127 65)⟩,⟨Z1023,Z4772,Z1023,Z1023⟩,⟨(R u118 Z1970 118),Z5333,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6122 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z310,Z3878,(R Z7203 u85 85),Z310⟩,⟨(R u32 Z1219 32),Z4946,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2158 u34 34),Z5538,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3052,Z6416,Z3052,Z3052⟩⟩,⟨⟨Z492,Z4234,(R Z7394 u75 75),Z492⟩,⟨(R u96 Z1452 96),Z5065,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,Z5692,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6715 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4534,(R Z7776 u116 116),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1639 32),Z5206,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2464 48),Z5855,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3464,(R Z6863 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z165,Z3710,(R Z7064 u75 75),Z165⟩,⟨Z1100,Z4842,Z1100,Z1100⟩,⟨Z2021,Z5370,Z2021,Z2021⟩,⟨Z2839,(R Z6186 u85 85),Z2839,Z2839⟩⟩,⟨⟨Z347,Z4010,(R Z7237 u85 85),Z347⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4974,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2193,Z5567,Z2193,Z2193⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6466 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z530,Z4298,(R Z7533 u116 116),Z530⟩,⟨Z1519,Z5113,Z1519,Z1519⟩,⟨Z2348,Z5724,Z2348,Z2348⟩,⟨Z3337,Z6741,Z3337,Z3337⟩⟩,⟨⟨Z894,Z4626,Z7851,Z894⟩,⟨(R u96 Z1657 96),Z5247,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R Z5930 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,(R Z6895 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3821,Z7105,(R Z191 u66 66)⟩,⟨Z1154,Z4892,Z1154,Z1154⟩,⟨(R u48 Z2045 48),Z5416,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2982 122),(R Z6243 u75 75),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z383,Z4094,(R Z7311 u75 75),Z383⟩,⟨(R u25 Z1362 25),Z5008,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2223,Z5606,Z2223,Z2223⟩,⟨(R (R Z3179 u54 54) u58 58),Z6574,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R Z614 u75 75),Z4398,(R (R Z7572 u85 85) u116 116),(R Z614 u75 75)⟩,⟨(R u96 Z1557 96),Z5143,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z5764,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,(R Z6766 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z941,Z4710,Z941,Z941⟩,⟨Z1797,Z5266,Z1797,Z1797⟩,⟨(R u113 Z2615 113),Z6028,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3557,(R Z6928 u75 75),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z6950,(R u65 Z25 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z4730,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1814 u97 97),Z5274,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 Z2640 50),Z6036,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z258,Z3827,(R Z7114 u85 85),Z258⟩,⟨Z1163,Z4907,Z1163,Z1163⟩,⟨(R u112 Z2061 112),Z5438,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z6258 u75 75),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z398,Z4114,(R Z7319 u75 75),Z398⟩,⟨Z1379,Z5019,Z1379,Z1379⟩,⟨Z2236,Z5630,Z2236,Z2236⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6594,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R u13 Z628 13),Z4418,(R Z7599 u116 116),(R u13 Z628 13)⟩,⟨Z1572,Z5151,Z1572,Z1572⟩,⟨(R u48 Z2403 48),Z5777,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3413,(R Z6775 u75 75),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7002,(R u1 Z92 1)⟩,⟨Z992,Z4757,Z992,Z992⟩,⟨(R u37 Z1873 37),Z5301,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6088,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z288,Z3866,Z7169,Z288⟩,⟨(R Z1197 u85 85),Z4929,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2115,Z5516,Z2115,Z2115⟩,⟨Z3032,(R Z6378 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z478,Z4190,(R Z7366 u75 75),Z478⟩,⟨(R u32 Z1425 32),Z5050,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z5662,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3258,(R Z6667 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z719 u77 77),Z4490,(R Z7659 u85 85),(R Z719 u77 77)⟩,⟨(R u96 Z1605 96),Z5189,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),Z5834,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3445,Z6816,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z153,Z3682,Z7044,Z153⟩,⟨(R Z1038 u116 116),Z4777,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1988 37),Z5339,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2821,(R Z6145 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R Z326 u5 5),Z3883,Z7214,(R Z326 u5 5)⟩,⟨(R u96 Z1236 96),Z4960,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2167 98),Z5548,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3078 u58 58),(R Z6428 u116 116),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z504,Z4254,(R Z7495 u116 116),Z504⟩,⟨(R u13 Z1474 13),Z5070,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u37 (R u13 Z2313 13) 37),Z5698,(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨Z3320,Z6724,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4558,(R Z7785 u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5223,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z5863,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3500,(R Z6872 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3756,Z7086,Z174⟩,⟨(R Z1121 u54 54),Z4860,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2026 u101 101),Z5390,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u118 Z2869 118),Z6206,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z352,Z4050,Z7264,Z352⟩,⟨(R u25 Z1313 25),Z4989,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2202,Z5576,Z2202,Z2202⟩,⟨Z3143,(R (R Z6472 u85 85) u116 116),Z3143,Z3143⟩⟩,⟨⟨(R Z536 u9 9),Z4322,Z7548,(R Z536 u9 9)⟩,⟨(R u32 Z1530 32),Z5127,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),Z5733,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3353,(R Z6748 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u50 Z899 50),Z4650,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5254,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),(R Z5966 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3527,(R Z6905 u85 85),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,Z6957,(R u65 Z31 65)⟩,⟨Z970,Z4736,Z970,Z970⟩,⟨Z1824,Z5285,Z1824,Z1824⟩,⟨Z2645,Z6048,Z2645,Z2645⟩⟩,⟨⟨Z263,Z3831,(R Z7139 u116 116),Z263⟩,⟨Z1170,Z4915,Z1170,Z1170⟩,⟨(R u112 Z2070 112),Z5471,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R (R Z6272 u75 75) u116 116),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z405,Z4130,(R (R Z7326 u75 75) u116 116),Z405⟩,⟨(R (R Z1407 u75 75) u89 89),Z5032,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),Z5636,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3234,(R Z6632 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4438,Z7614,(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u32 Z1577 32),Z5170,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),Z5788,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R Z6794 u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,Z7008,(R u1 Z102 1)⟩,⟨Z1005,Z4762,Z1005,Z1005⟩,⟨Z1924,Z5305,Z1924,Z1924⟩,⟨Z2787,Z6102,Z2787,Z2787⟩⟩,⟨⟨(R Z295 u66 66),Z3871,(R (R Z7176 u75 75) u85 85),(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z4933,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2133 u97 97),Z5525,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3041,Z6398,Z3041,Z3041⟩⟩,⟨⟨(R Z482 u9 9),Z4206,(R Z7379 u75 75),(R Z482 u9 9)⟩,⟨(R u32 Z1432 32),Z5058,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),Z5671,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3262,Z6694,Z3262,Z3262⟩⟩,⟨⟨Z724,Z4506,(R Z7672 u85 85),Z724⟩,⟨Z1624,Z5196,Z1624,Z1624⟩,⟨(R u48 Z2456 48),Z5839,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,(R (R Z6823 u85 85) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3699,Z7051,Z158⟩,⟨Z1044,Z4787,Z1044,Z1044⟩,⟨(R u37 Z1993 37),Z5359,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2832,Z6156,Z2832,Z2832⟩⟩,⟨⟨Z334,Z3974,Z7225,Z334⟩,⟨(R u96 Z1244 96),Z4966,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u122 (R u98 Z2176 98) 122),Z5560,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨(R Z3103 u116 116),Z6442,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z510 u66 66),Z4270,(R Z7503 u85 85),(R Z510 u66 66)⟩,⟨(R u13 Z1486 13),Z5087,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨Z2333,Z5702,Z2333,Z2333⟩,⟨Z3325,Z6730,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4582,(R Z7819 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5228,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z5867,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,Z6883,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3761,Z7093,Z184⟩,⟨(R u118 Z1139 118),Z4868,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2030,Z5396,Z2030,Z2030⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6218,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z360,Z4066,(R Z7279 u116 116),Z360⟩,⟨(R u122 Z1348 122),Z4997,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2206,Z5583,Z2206,Z2206⟩,⟨Z3151,(R Z6485 u85 85),Z3151,Z3151⟩⟩,⟨⟨Z567,Z4366,(R Z7555 u116 116),Z567⟩,⟨(R u32 Z1534 32),Z5133,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),Z5744,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,Z6755,Z3378,Z3378⟩⟩,⟨⟨(R Z904 u17 17),Z4682,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1772,Z5258,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z5978,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,Z6913,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,Z6969,(R u1 Z38 1)⟩,⟨Z983,Z4740,Z983,Z983⟩,⟨(R Z1844 u34 34),Z5290,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6056 u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z269 u5 5),Z3856,(R Z7152 u116 116),(R Z269 u5 5)⟩,⟨Z1181,Z4921,Z1181,Z1181⟩,⟨(R u112 Z2076 112),Z5489,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R Z6286 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z470,Z4146,(R (R Z7334 u75 75) u85 85),Z470⟩,⟨(R Z1411 u75 75),Z5037,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2247 48),Z5642,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3249,Z6649,Z3249,Z3249⟩⟩,⟨⟨(R u13 Z677 13),Z4454,(R Z7621 u116 116),(R u13 Z677 13)⟩,⟨(R u32 Z1581 32),Z5177,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z5824,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,Z6802,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7021,(R u65 Z117 65)⟩,⟨Z1016,Z4769,Z1016,Z1016⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5312,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2807,Z6115,Z2807,Z2807⟩⟩,⟨⟨Z300,Z3875,(R Z7186 u75 75),Z300⟩,⟨(R u32 Z1212 32),Z4938,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2140,Z5530,Z2140,Z2140⟩,⟨Z3047,(R Z6404 u85 85),Z3047,Z3047⟩⟩,⟨⟨Z488,Z4222,(R (R Z7386 u75 75) u116 116),Z488⟩,⟨(R u96 Z1446 96),Z5062,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),Z5686,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6712,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 Z740 13),Z4522,(R Z7683 u85 85),(R u13 Z740 13)⟩,⟨(R u32 Z1635 32),Z5201,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2460 48),Z5846,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3460,Z6849,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3706,(R Z7059 u75 75),Z162⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4818,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2010,Z5363,Z2010,Z2010⟩,⟨Z2836,Z6180,Z2836,Z2836⟩⟩,⟨⟨Z341,Z3998,(R (R Z7232 u85 85) u116 116),Z341⟩,⟨(R (R u25 (R Z1276 u17 17) 25) u57 57),Z4971,(R (R u25 (R Z1276 u17 17) 25) u57 57),(R (R u25 (R Z1276 u17 17) 25) u57 57)⟩,⟨(R u122 (R u98 Z2182 98) 122),Z5564,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨Z3115,(R Z6458 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z519,Z4286,(R Z7510 u85 85),Z519⟩,⟨(R (R Z1516 u77 77) u85 85),Z5108,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5712,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3331,Z6735,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,Z7829,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1654 96),Z5234,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z5872,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3514,(R Z6889 u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3778,Z7100,(R Z188 u66 66)⟩,⟨Z1148,Z4882,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z5406,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),Z6232,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,Z4082,Z7292,Z378⟩,⟨(R u122 Z1353 122),Z5001,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2212,Z5590,Z2212,Z2212⟩,⟨Z3156,(R Z6490 u85 85),Z3156,Z3156⟩⟩,⟨⟨Z606,Z4386,Z7566,Z606⟩,⟨(R u96 Z1548 96),Z5138,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),Z5749,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,Z6762,Z3388,Z3388⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4698,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5263,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z6006 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3543,(R Z6919 u75 75),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3619,(R (R Z6976 u85 85) u116 116),Z88⟩,⟨Z988,Z4746,Z988,Z988⟩,⟨Z1853,Z5294,Z1853,Z1853⟩,⟨(R u118 Z2775 118),(R Z6078 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z281,Z3861,(R Z7159 u116 116),Z281⟩,⟨Z1193,Z4925,Z1193,Z1193⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5501,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6353 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z474,Z4166,(R (R Z7341 u75 75) u85 85),Z474⟩,⟨(R u32 Z1418 32),Z5043,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),Z5652,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3253,(R Z6658 u116 116),Z3253,Z3253⟩⟩,⟨⟨Z697,Z4474,(R Z7653 u85 85),Z697⟩,⟨(R u96 Z1601 96),Z5183,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z5830,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z6809,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7033,(R u65 Z130 65)⟩,⟨Z1027,Z4773,Z1027,Z1027⟩,⟨Z1977,Z5335,Z1977,Z1977⟩,⟨Z2816,Z6133,Z2816,Z2816⟩⟩,⟨⟨Z318,Z3879,Z7206,Z318⟩,⟨(R u32 Z1221 32),Z4950,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u58 58),Z5539,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3061,Z6422,Z3061,Z3061⟩⟩,⟨⟨Z495,Z4238,(R Z7397 u75 75),Z495⟩,⟨(R u96 Z1456 96),Z5066,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u37 (R u13 Z2304 13) 37),Z5694,(R u37 (R u13 Z2304 13) 37),(R u37 (R u13 Z2304 13) 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6717,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4538,Z7778,(R (R Z773 u75 75) u77 77)⟩,⟨(R u32 Z1642 32),Z5211,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z5857,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,Z6865,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z166,Z3713,(R Z7066 u75 75),Z166⟩,⟨Z1101,Z4843,Z1101,Z1101⟩,⟨Z2022,Z5374,Z2022,Z2022⟩,⟨Z2840,(R Z6187 u85 85),Z2840,Z2840⟩⟩,⟨⟨Z348,Z4018,Z7258,Z348⟩,⟨Z1307,Z4975,Z1307,Z1307⟩,⟨Z2197,Z5570,Z2197,Z2197⟩,⟨Z3134,(R Z6468 u85 85),Z3134,Z3134⟩⟩,⟨⟨Z531,Z4302,Z7535,Z531⟩,⟨(R u32 Z1520 32),Z5114,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z5727,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z6742 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z895,Z4630,Z895,Z895⟩,⟨(R u96 Z1658 96),Z5250,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z5954,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3521,Z6897,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3823,Z7106,(R Z193 u66 66)⟩,⟨Z1159,Z4900,Z1159,Z1159⟩,⟨(R u48 Z2047 48),Z5417,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2984 122),(R Z6244 u75 75),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z385,Z4098,(R Z7313 u75 75),Z385⟩,⟨(R u25 Z1371 25),Z5010,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2226,Z5611,Z2226,Z2226⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6580 u116 116),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R Z616 u75 75),Z4402,(R Z7574 u85 85),(R Z616 u75 75)⟩,⟨(R u96 Z1558 96),Z5144,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z5765,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R (R Z6767 u75 75) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z944,Z4714,Z944,Z944⟩,⟨Z1798,Z5267,Z1798,Z1798⟩,⟨(R u113 Z2616 113),Z6029,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3559,(R Z6930 u75 75),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36032 ok36032)
