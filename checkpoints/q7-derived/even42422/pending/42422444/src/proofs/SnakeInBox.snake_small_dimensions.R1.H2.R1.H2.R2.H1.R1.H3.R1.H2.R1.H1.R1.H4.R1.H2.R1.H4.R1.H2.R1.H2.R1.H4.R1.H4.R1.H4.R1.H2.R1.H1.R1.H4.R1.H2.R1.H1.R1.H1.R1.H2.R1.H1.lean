import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34751 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3293509) (lf 8781560013969997512772) (lf 2113540)) (node (lf 125906229469349) (lf 8043591150937750011934) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986823) (lf 17248141326) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 1071964470836232204) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 878304192522305566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90673421238059478307651620) (lf 7527109346167288709164) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323595) (lf 1157532867514368038) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 7231817312605183361044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 7527109330774125920272) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548469) (lf 8043699252721969889338) (lf 1548469) (lf 1548469)) (node (lf 119860996235458) (lf 1157554862176436328) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043460841767092) (lf 8707908120375079010326) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 120409073901723) (lf 9150296715071022415900) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 882794046778015752) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 8707754990291166740488) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244303) (lf 1044950573277577252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 127556637229126) (lf 2483200005)) (node (lf 127005875314855) (lf 8043708244528061857822) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 10805739540) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1071986461069115404) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 9372026947921477763116) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 141300532297770) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 882786895388819476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47830836387863) (lf 6346382606463792283672) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639543) (lf 9372080998813587701818) (lf 8120639543) (lf 8120639543)) (node (lf 14564368581) (lf 1044909887320064008) (lf 14564368581) (lf 14564368581)) (node (lf 1040443) (lf 882790193923702810) (lf 1040443) (lf 1040443))) (node (node (lf 85837127663781805736230924) (lf 9371729701549977747484) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 141296773742604) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 1071934784021839884) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 1071947978161602598) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 7600842277067709333544) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 891801247240732698) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 8707601871202370748430) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600770206283894702214) (lf 6420178585559972954128) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176664227982) (lf 9298077843139431333934) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491847) (lf 1062957275004371012) (lf 131406606491847) (lf 131406606491847)) (node (lf 8855513644349823500462) (lf 1044950572203835412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963857191877664902) (lf 7895918115857467949080) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 9298239990318203011150) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 675614713715015688) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056893) (lf 130852219371546) (lf 1056893) (lf 1056893))) (node (node (lf 52228882882575) (lf 8043744272225569259548) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 141300800765964) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 105785658223678075989245982) (lf 891797393312530444) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 8707908129171172032550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (node (lf 32438747504683) (lf 9298059825442386935848) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 90170758348836) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 8781541969884674048014) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 7527046280379342618640) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 115462278225994) (lf 5436416017) (lf 5436416017)) (node (lf 132507057856689) (lf 91269531746326) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576596) (lf 7600842268271616311320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 10805583884) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 945847190340026376) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 9371702681051725103134) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 738678859104550926) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 1044926379994693644) (lf 1827037) (lf 1827037)) (node (lf 3326251) (lf 1062960569982205994) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 14094467140) (lf 1138823)) (node (lf 1026919682631073957) (lf 7822257243650597011486) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023109831) (lf 747686058761961492) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 1062958370958917644) (lf 1925315) (lf 1925315))) (node (node (lf 111061010333835) (lf 981891933633462330) (lf 111061010333835) (lf 111061010333835)) (node (lf 130304812884133) (lf 9371783753541599313964) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1157536166049300518) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 7231862348601457147924) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 7600959357463881646096) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622757) (lf 8855364999165921312826) (lf 12416622757) (lf 12416622757)) (node (lf 1531274456747122756) (lf 1157555961956515948) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 13872528070709319761976) (lf 738675004102967322) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 981886983952629915) (lf 6420241642551826022428) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 909815644542287880) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 1044950571398529032) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 8707908128071660404772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 14094516298) (lf 11074084997)) (node (lf 1035927981531660455) (lf 8855419026968287068190) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 1157552657650221078) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 666610812995141646) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 9297843639466133225488) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 7600896323561772761134) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929432590) (lf 141302814277674) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 9932455956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1252047977422454807) (lf 7526974227183351070744) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 9298239987019668127816) (lf 8120639529) (lf 8120639529)) (node (lf 8117540287063797563540) (lf 7231763262812585050120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020102025498287898684) (lf 10335109146) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121508719730837) (lf 7527109337371195686940) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564833) (lf 88521021014028) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 81366679191564) (lf 16980353229) (lf 16980353229)) (node (lf 3326235) (lf 8560172046994641551398) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 7896026211044618059816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 115459526705178) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 7453232281387094294542) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842271574514024582) (lf 7600770206279531741200) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703087) (lf 8855364992568851546158) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 17248583748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 6346436649659320827928) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 9372026969911710318676) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 693629112224530440) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 8560036937906308562980) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550765582) (lf 9371927859933582409756) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 141302814277644) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 882795691481792524) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 130853024677926) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 163831125213227) (lf 9298239969427482083368) (lf 163831125213227) (lf 163831125213227)) (node (lf 8634004080183119200394) (lf 909817295487451172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 1062964970310696974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845490254913678) (lf 9297933711458680799248) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12550856885) (lf 9371846809433940754486) (lf 12550856885) (lf 12550856885)) (node (lf 16174948559) (lf 1157554860163170378) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 10066673686) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 32437673631771) (lf 8043618169236979400728) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 10805583914) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 882780298319052808) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 8781532974780047196196) (lf 3449251) (lf 3449251))) (node (node (lf 1319065) (lf 7600833264370896437278) (lf 1319065) (lf 1319065)) (node (lf 7822338331541218279556) (lf 882794047180668942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826977) (lf 107756703268876) (lf 1826977) (lf 1826977)) (node (lf 3522863) (lf 129756465823786) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 8781713136357328388164) (lf 1089541)) (node (lf 1368103) (lf 9150422816960100646942) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1157532866306408468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1044946171204288524) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 5829855753602429288464) (lf 42333143965709) (lf 42333143965709)) (node (lf 129754989985965) (lf 9298077842039919706156) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062970472298815690) (lf 1157554857747251238) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8855504637150434525356) (lf 90169885884436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 7896125277042280857616) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639143) (lf 8855419042361449857082) (lf 12416639143) (lf 12416639143)) (node (lf 14564368595) (lf 639585914816921608) (lf 14564368595) (lf 14564368595)) (node (lf 1153058409375531192) (lf 8781388854094412939290) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 15944730714125) (lf 7600833263271384809500) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 1157552656710696968) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 8781713103371979554824) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 129753378816036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 129755928952906) (lf 13221798021)) (node (lf 1384489) (lf 9298239963929923944478) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 738678859909857306) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 8781325797102559870990) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96216999387275) (lf 6420169578360718196752) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 9150422825756193669166) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 141303216980010) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 8560172037099036901396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615985504407) (lf 9297861658262689251352) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 8043708269816829296716) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 78074452492296) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060608667254972) (lf 107762474844186) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 990895282853224596) (lf 9150422815860589019164) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548449) (lf 91270269943820) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 115458653192204) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 8560181054193896308774) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 7379535391378320605224) (lf 128104447385737) (lf 128104447385737)) (node (lf 181425459003467) (lf 1062938033081122842) (lf 181425459003467) (lf 181425459003467)) (node (lf 9150666052579048063176) (lf 882783596853936142) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898509) (lf 6420223621556246741008) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703081) (lf 8855419035764380090414) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1044943976006484038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 738672805079711766) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31337759285257) (lf 6420241640352802766872) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 9298239996915272777818) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 7453223270889304653832) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 882795691481841700) (lf 3187075) (lf 3187075))) (node (node (lf 122606218043535) (lf 6346436652957855711262) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459208065542299652) (lf 141303216979980) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587343) (lf 1044925280483049484) (lf 17114587343) (lf 17114587343)) (node (lf 3424553) (lf 1062957271447273514) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 6862972516317008347180) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1157552658589745188) (lf 44535388921869) (lf 44535388921869)) (node (lf 1639378441600868396) (lf 127552879132686) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 15944596496389) (lf 7527055287578597376016) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 9371909859828724056118) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 17248632906) (lf 14027432081) (lf 14027432081)) (node (lf 16980418773) (lf 107762206408726) (lf 16980418773) (lf 16980418773))) (node (node (lf 1270046982769180699) (lf 9372026936926361485336) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091037) (lf 725157614459142152) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 1044909887320309768) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 8707755005684329529380) (lf 3178761) (lf 3178761))) (node (node (lf 1315079681447624741) (lf 7379481342685233922078) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 1157536164438687758) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 127550328487948) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 1071984262045827114) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 8707773038774536716358) (lf 4630585349)) (node (lf 161631833538599) (lf 8043681222930297585694) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 1044923634168954900) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 129756465823756) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 6715299469142098378768) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349391) (lf 8043744281021662281772) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 17248337958) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 8560036929110215540756) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 9372062961325334003728) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282290327) (lf 9150666026733141884986) (lf 12282290327) (lf 12282290327)) (node (lf 121510330785941) (lf 74769609359368) (lf 121510330785941) (lf 121510330785941)) (node (lf 1024091) (lf 8560036932408750424090) (lf 1024091) (lf 1024091))) (node (node (lf 51129237069837) (lf 6862972507520915324956) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 1157555955245629448) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 882783596853706764) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 909818389160345638) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 15839412332) (lf 11208302727)) (node (lf 57727112224777) (lf 7379472340983537303592) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 88521021145114) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 738668407033200654) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955787) (lf 7895909104260166680592) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176731410598) (lf 8855337970971087274030) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 113813078204559) (lf 1157533969039278148) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452463) (lf 108861583835156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782161559) (lf 6420178589958019465240) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 9298140910026889052236) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 7305577260705321746440) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 1062964971116003354) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 52228882915351) (lf 9371846795140289593372) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 107762944606220) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 891795194289242124) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 8781559997477323096102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300036) (lf 3441009) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8560081976655523119240) (lf 9297996775047603634216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113813212455051) (lf 10805788698) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150666052579047833768) (lf 945863683417341966) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82209907429036952849072140) (lf 6420241635954756255760) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 9298239972726016966702) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1071965573770756166) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074449) (lf 747680004334469142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 7895981166252251250712) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 9372063014101892137072) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 90169080578056) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 1044925280483098660) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843072142) (lf 7895963155152276619294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 1157506477624295438) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 91262283989004) (lf 761945) (lf 761945)) (node (lf 3195179) (lf 1044943972181000234) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 8855220876281263800364) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551710733) (lf 17248321572) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 7231799298206673846292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801187861) (lf 8855220860888101011472) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622741) (lf 9372080996614564446262) (lf 12416622741) (lf 12416622741)) (node (lf 8855378520966094717072) (lf 141303083581548) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138555109966004) (lf 8781559988681230073878) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 102814874558603) (lf 6420178592157042720796) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 725164211529007112) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 8560172030501967134728) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8560199067492894195748) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 9297942726354516951070) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 1157554856136638478) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 891820483057057804) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 15972810794) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 111063828348996) (lf 1106053)) (node (lf 99517413499013) (lf 7379535385880762466334) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 725164212334313492) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 13153894412) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 981891931754414110) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 8043618180232095678508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 891803996489564198) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 84672327663636) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525703317) (lf 7896044212248988041232) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148056213) (lf 8855355991966666555450) (lf 12148056213) (lf 12148056213)) (node (lf 119861130453186) (lf 1157555961688080488) (lf 119861130453186) (lf 119861130453186)) (node (lf 2039929) (lf 127553416003606) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868939) (lf 9371657643955939688476) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 1157532865501102088) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 108860778528776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 1062964971787092004) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 129755660517446) (lf 4630683653)) (node (lf 127004935774343) (lf 9298086841542593069086) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 17248190484) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 15838576652) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 7895891089861657165840) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 9372062976718496792620) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330887) (lf 111061479538730) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648386740367253582) (lf 891794094777778196) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447000599) (lf 6420169582758764707864) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 8855365006862502707272) (lf 3825639449) (lf 3825639449)) (node (lf 14564368533) (lf 1071931485486940168) (lf 14564368533) (lf 14564368533)) (node (lf 8523571259) (lf 1044919782924959770) (lf 8523571259) (lf 8523571259))) (node (node (lf 103914386186389) (lf 6862999529118679597084) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 88520618311692) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 9529573388) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 11140415526) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 8855220874082240544808) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1157533966220705818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 8781388847497343172622) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842263877932630150) (lf 6862900443329807499280) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 9371864819434403758126) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 1157554859760517188) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762365821102) (lf 14094073876) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 963870386419859607) (lf 8043492068447412797464) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 34638576050203) (lf 9372026966613175435342) (lf 34638576050203) (lf 34638576050203)) (node (lf 972895731106496662) (lf 7231799291609604079624) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056889) (lf 7231871364596804927524) (lf 1056889) (lf 1056889))) (node (node (lf 86440483642843358226989070) (lf 8855419025868775440412) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1614019) (lf 14094180364) (lf 1614019) (lf 1614019)) (node (lf 14967070935) (lf 10334978060) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 127554489745446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342104577880981547) (lf 9371846801737359360040) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416439435) (lf 141298250367012) (lf 120410416439435) (lf 120410416439435)) (node (lf 130857723322570) (lf 108861181181966) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 114910844559503) (lf 7600833256674315042832) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653521) (lf 8043744285419708792884) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 1044946175029739594) (lf 7583965201) (lf 7583965201)) (node (lf 132507057660081) (lf 891795194289405974) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161576584) (lf 8043564126041450856472) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 88520216551438) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 8707610875103090622472) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 945863684893736996) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 6420241643651337650206) (lf 270353) (lf 270353)) (node (lf 117111747289221) (lf 747686058359308302) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 1062940778772611084) (lf 1827033) (lf 1827033)) (node (lf 3391789) (lf 1071967769371164714) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 8707908145663846449220) (lf 1597575)) (node (lf 1026915284316102788) (lf 7896044219945569435678) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 1157516373631746068) (lf 118211393151111) (lf 118211393151111)) (node (lf 128658297356482) (lf 1071965570347876364) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 15944059559941) (lf 1144046259834699888) (lf 15944059559941) (lf 15944059559941)) (node (lf 103365905588388) (lf 7527172396562072010796) (lf 103365905588388) (lf 103365905588388)) (node (lf 8707854109071898132676) (lf 115459862306854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 7305649324896429572116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626117) (lf 9150485859658302554128) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058213) (lf 9298086856935755857978) (lf 12685058213) (lf 12685058213)) (node (lf 1531274456747122708) (lf 17248911468) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 16712016089) (lf 7231862351899992031258) (lf 16712016089) (lf 16712016089))) (node (node (lf 981886983818403978) (lf 6862963500321660567580) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 115459526557704) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 1062964969908043784) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 8781695104366632828964) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8707908148962381332554) (lf 13221568645)) (node (lf 1035923583082487942) (lf 9150566932148176764958) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 1157555956185153558) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 7231790287708884205582) (lf 15503777959) (lf 15503777959))) (node (node (lf 1216014782356914191) (lf 9371630615761105649680) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 131403519221927) (lf 7896044228741662457902) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 129753177489450) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735759) (lf 7305793440084505690132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047979033067543) (lf 7822122132363240767512) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 9372026963314640552008) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 7305550239107557474312) (lf 1761367) (lf 1761367)) (node (lf 16980484317) (lf 7305793443383040573466) (lf 16980484317) (lf 16980484317))) (node (node (lf 990879889489084564) (lf 7822257242551085383708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 2105535) (lf 141297579147276) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 882786895388639244) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 8707745999584586399782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402121) (lf 8855256902879259574312) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081294923) (lf 141301338292250) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 8707610878401625505806) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 8043492064049366286352) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 9150512897748741242926) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 909835987185123398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 130851816718356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 6420223625954293252120) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222637210) (lf 9372081013107238862932) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385289) (lf 7305604282303086018568) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 8707610890496253411364) (lf 2105593) (lf 2105593))) (node (node (lf 87421577519247) (lf 9372026939125384740892) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 129753177489420) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 891802890870751244) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 891820483057057834) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187370117) (lf 3506553) (lf 110511187370117) (lf 110511187370117)) (node (lf 163831125229611) (lf 9372026945722454507560) (lf 163831125229611) (lf 163831125229611)) (node (lf 8634058123378647646346) (lf 1157536165915082788) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722466349) (lf 1071972169565454350) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 9371720687753653223440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1491124) (lf 9371864823832450269238) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 1071967772794011722) (lf 14027448465) (lf 14027448465)) (node (lf 16980582613) (lf 945863683954212886) (lf 16980582613) (lf 16980582613))) (node (node (lf 50029859676187) (lf 7896134288639582126104) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 108862456733766) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 891787497708011528) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 107763145932836) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 891801246435426318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810649) (lf 108856349114380) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 130855977467946) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 872488965) (lf 3195211) (lf 129755526299716) (lf 872488965)) (node (lf 1324087980348211239) (lf 9297996769550045495326) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 891801246838079508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1071967769371164684) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 6198790635077291409424) (lf 42334217707533) (lf 42334217707533)) (node (lf 129754989961380) (lf 9371864818334892130348) (lf 129754989961380) (lf 129754989961380)) (node (lf 1062970472097464516) (lf 1071947981584711718) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 747678904822841364) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733705035423876) (lf 8043699229632225706000) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639127) (lf 9150566947541339553850) (lf 12416639127) (lf 12416639127)) (node (lf 119311307530389) (lf 666607512983797768) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040509) (lf 90170288537626) (lf 1040509) (lf 1040509))) (node (node (lf 33537051025429) (lf 8043555121041219354652) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 1062938031873163272) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 129751499767816) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 130852890460196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882795696851320965) (lf 3440993) (lf 130855440597066) (lf 882795696851320965)) (node (lf 22542605918217) (lf 9372026940224896368670) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 1157515274522755098) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 82472901722126) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113809185431691) (lf 6862891436130552741904) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384938639) (lf 9297996778346138517550) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1318954) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485231) (lf 8781532965983954173972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171548823) (lf 9371648634557661675544) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622839) (lf 8855365009061525962828) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 6051198663690790535176) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523735135) (lf 8560181047596826542106) (lf 8523735135) (lf 8523735135))) (node (node (lf 1302559) (lf 9297996768450533867548) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 141298384551948) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 1071938082556772364) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 8707755006783841157158) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 8043618178033072422952) (lf 128104984289417) (lf 128104984289417)) (node (lf 181425459019851) (lf 1157554856941944858) (lf 181425459019851) (lf 181425459019851)) (node (lf 9150666052579048063144) (lf 909805195020812302) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175854089) (lf 7527028265980833103888) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703057) (lf 9298140893534214635566) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 1157552660871446598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 7231862349700968775702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210772) (lf 7379472332187444281368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 9372026973210245202010) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 945846090828382216) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 891802890870800420) (lf 3195139) (lf 3195139))) (node (node (lf 7010483411371519295630) (lf 6420223629252828135454) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463588810756) (lf 1318924) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14966972575) (lf 1062939679260966924) (lf 14966972575) (lf 14966972575)) (node (lf 3457321) (lf 1071964470836232234) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 7527055302971760164908) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 1157554857613033508) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 129751902421006) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 29139004497941) (lf 7600842263873569800208) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 9371927874227233570870) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 127557443002472) (lf 16174948553) (lf 16174948553)) (node (lf 16980287669) (lf 8707754997987748134934) (lf 16980287669) (lf 16980287669))) (node (node (lf 1270064574955225115) (lf 9372080980121890029592) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341807) (lf 1157503178686709768) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1071931485487185928) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 8781541981979301953572) (lf 3211529) (lf 3211529))) (node (node (lf 1315075283132653572) (lf 7600842271570151194654) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1468220762757857351) (lf 115459526606862) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 129749620178956) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 15570108458) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1409392645) (lf 3342667) (lf 8781560015069509140550) (lf 1409392645)) (node (lf 100617059377319) (lf 9150485867354883948574) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964805) (lf 1157552657516003348) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 1720332) (lf 1876165) (lf 1876165))) (node (node (lf 9887652997286160605188) (lf 7379382255796850196496) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 8855419034664868462636) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534087) (lf 107762944606250) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574799) (lf 8707610881700160389140) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087519248516) (lf 9372080975723843518480) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 9298239979323086733370) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 882780298318807048) (lf 14295916741) (lf 14295916741)) (node (lf 1024059) (lf 8707610884998695272474) (lf 1024059) (lf 1024059))) (node (node (lf 51129237020685) (lf 7527055294175667142684) (lf 51129237020685) (lf 51129237020685)) (node (lf 499761) (lf 10805641224) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 891790796242665484) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 115459861332006) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 15973630062) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 7527046293573482151976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 141297579278362) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 7231862345302922264590) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697611) (lf 9371648630159615164432) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082833550) (lf 9150485876150976970798) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491851) (lf 909834887673495620) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407143362735) (lf 8560199058696801173524) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118209782210711) (lf 6862900447727854010392) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416524441) (lf 9372026965513663807564) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 7453151213295266594824) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708313116862) (lf 14094123034) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 52228882915343) (lf 7600977378459460927516) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 141300398063628) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 10066509836) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 111061815083046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657170948) (lf 3457393) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8560118005452542083208) (lf 9371783751342576058408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129207314784459) (lf 17248239642) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052578913616040) (lf 8560172033800502018062) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907429036952849072136) (lf 6715389541134645952528) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 9372026949020989390894) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1157555959406379078) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 7231871356900223533078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307280507017) (lf 8043555118842196099096) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 9372081028500401651824) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 747672307753074696) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 1062939679261016100) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 8043537107742221467678) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 1157507577135939598) (lf 112713432342661) (lf 112713432342661)) (node (lf 761937) (lf 882796790993436684) (lf 761937) (lf 761937)) (node (lf 3244331) (lf 1062958370958917674) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 9297942734051098345516) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 91270269976614) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 82473304375316) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182836931263069331460) (lf 9297942718657935556624) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515701) (lf 8043681238323460374586) (lf 1515701) (lf 1515701)) (node (lf 120410953392339) (lf 141303217799278) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555109834932) (lf 111060741341206) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 120407060603019) (lf 6862900449926877265948) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309023) (lf 738678858701897736) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 8781532959386884407304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 8707773020082839044132) (lf 3293453) (lf 3293453))) (node (node (lf 95119098552453) (lf 9371729702649489375262) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167328839) (lf 1071945231530573838) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 909834881834975244) (lf 1712289) (lf 1712289)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1138821) (lf 3162439) (lf 1044950575425060932) (lf 1138821)) (node (lf 125906229436549) (lf 7527109338470707314718) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 1157509776561881108) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 909835981346619404) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 927848737299611694) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 8855274919476792344620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 1157533967026012198) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 6125057704176870785044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516071190661) (lf 8043618164838932889616) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482917) (lf 9298077849736501100602) (lf 1482917) (lf 1482917)) (node (lf 1744981) (lf 17248878696) (lf 1744981) (lf 1744981)) (node (lf 1693423836756377656) (lf 129752439291926) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 837756402579759242) (lf 6862945485923151052828) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325103) (lf 891801246032773128) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 8781559980984648679432) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408145) (lf 1071972171041849380) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 130855172161606) (lf 4630814725)) (node (lf 127005875364007) (lf 8043735266125826129950) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 88520752709654) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 15972810764) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 8043465042451602014224) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 9372080991117006307372) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 14094180394) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648379043718479918) (lf 909808493555695636) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832447049751) (lf 6862891440528599253016) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 9150512912042392404040) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 9126903816) (lf 14832804037) (lf 14832804037)) (node (lf 745531) (lf 1062934181702877210) (lf 745531) (lf 745531))) (node (node (lf 121506572230805) (lf 9371765730346996776988) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 141297176444940) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 738671705165299724) (lf 16980353237) (lf 16980353237)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 9150368779262130241576) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 909815645750247450) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 90169483231246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842271574581174410) (lf 7379409277394614468624) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288719405) (lf 7896134300734210031662) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 1157555959272161348) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762097385646) (lf 8781695095570539806740) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963870386017198214) (lf 8855148807692109463576) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3959775259) (lf 9372062995410194464846) (lf 3959775259) (lf 3959775259)) (node (lf 999917878962077846) (lf 7453160220494521352200) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1056881) (lf 7305658340891777351716) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 9150566931048665137180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 17248698380) (lf 1630403) (lf 1630403)) (node (lf 14967070927) (lf 747687700647411724) (lf 14967070927) (lf 14967070927)) (node (lf 3326245) (lf 8781713119864653971494) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342104577880981547) (lf 8855364989270316662824) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058124478226456770) (lf 882795697723179044) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 111060204470286) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 7895981161854204739600) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1157552661139882058) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107209818288) (lf 1044917583901704214) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969822190145161560200) (lf 7527091320773662916632) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091067) (lf 88521021857818) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 8781397851398063046664) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 6862963501421172195358) (lf 1319071) (lf 1319071)) (node (lf 125907840311429) (lf 1157516373229092878) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827025) (lf 1071947978161569804) (lf 1827025) (lf 1827025)) (node (lf 3457325) (lf 13556596778) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 8781695121958818873412) (lf 1597579)) (node (lf 1026919682362613892) (lf 8043618172535514284062) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093634) (lf 88520618491924) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906709733) (lf 13288128524) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740152582149) (lf 1144052856904466556) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062952877965025444) (lf 7600977387255553949740) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 990906280989769924) (lf 1044926383820439590) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298240007368016167116) (lf 945846091633688596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670533) (lf 9371846788543219826704) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148056213) (lf 9371873833230728282170) (lf 12148056213) (lf 12148056213)) (node (lf 12544200349672429617172) (lf 15973228654) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712016057) (lf 945846092036341786) (lf 16712016057) (lf 16712016057))) (node (node (lf 981886983952621706) (lf 7379472334386467536924) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 141301338144776) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 14093975560) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 127554355527716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 8781695125257353756746) (lf 11074183301)) (node (lf 1035927981128999046) (lf 9298140884738121613342) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 10805755926) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 81373390077966) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1216014783430656015) (lf 5829873768000938803216) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 131403519221903) (lf 8043618181331607306286) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 141303082745898) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 7453367392674450538516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047979033116695) (lf 7895909108658213191704) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9372062992111659581512) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 945833996200296456) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484285) (lf 945863684222648346) (lf 16980484285) (lf 16980484285))) (node (node (lf 8117414157133615939732) (lf 8043618171436002656284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548473) (lf 90170758299660) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 891794094777597964) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 8781532975879558823974) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 9150404808059149271080) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486237360290627659) (lf 1044923634571608090) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789159081) (lf 8781397854696597929998) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9346855575561) (lf 9297870661063897497616) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703085) (lf 9298086850338686091310) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 1157536168196784198) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991998988336) (lf 6051225692985136201750) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31337759301653) (lf 6715371531134182948888) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124077) (lf 9372026971011221946454) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 84671522357256) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 8781397866791225835556) (lf 2105585) (lf 2105585))) (node (node (lf 122606218076303) (lf 9372062967922403770396) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 141303082745868) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 909817289648668684) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 909834881834975274) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 9372062974519473537064) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 115459728089124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792233005) (lf 14094024718) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845490254913672) (lf 6862972500923845558288) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1523892) (lf 9371900852629469298742) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 1157555959674814538) (lf 14027432137) (lf 14027432137)) (node (lf 16980582581) (lf 8560172038198548529174) (lf 16980582581) (lf 16980582581))) (node (node (lf 50031738724379) (lf 9371873814539030609944) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 88519812939784) (lf 12684992669) (lf 12684992669)) (node (lf 6241869851) (lf 909801896485928968) (lf 6241869851) (lf 6241869851)) (node (lf 3514795) (lf 7453376408669798318116) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1157533965415399438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810641) (lf 111055640805388) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 1720362) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1409359877) (lf 3244363) (lf 130855037943876) (lf 1409359877)) (node (lf 161631296618535) (lf 9371783745845017919518) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466157489704943750) (lf 909815645347594260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 13556596748) (lf 1941733) (lf 1941733))) (node (node (lf 24740957888517) (lf 6346364587667236257808) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877965025444) (lf 8855364991469339918380) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815684) (lf 1157555957258895398) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298226494919463764140) (lf 7231871355800711905300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848893111279748) (lf 8043744265628499492880) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819292327) (lf 9298140900131284402234) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 738665108095467528) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523849819) (lf 7231871359099246788634) (lf 8523849819) (lf 8523849819))) (node (node (lf 51129237069845) (lf 9297933718055750565916) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 1157554855733985288) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 130851011411976) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 882796790993469478) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1062977069502005352) (lf 9597689991)) (node (lf 57727112241189) (lf 9372062969021915398174) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 747686059164614682) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 6051225688587089690638) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 7379400270195359711248) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 9371783754641110941742) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 2105386) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407411798191) (lf 107762072190996) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 100615582834823) (lf 6198817661073102192664) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622761) (lf 9298086866831360507980) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 6124985639985762959368) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754603065566) (lf 108861986488346) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 17044242358287) (lf 9371783744745506291740) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 10804871180) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 9932275724) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 8781541983078813581350) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061028098951421956) (lf 3375473) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 6789194545579406164104) (lf 8855274917277769089064) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 1071945232335880218) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855486620552901755048) (lf 1044913185855193102) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361898505) (lf 8043537100045640073232) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702701) (lf 9371927869829187059758) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 1062958374515998790) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107217) (lf 8560027923010472411158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252200188107210760) (lf 7527046284777389129752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 9372081016405773746266) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 8560027915313891016712) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 909817289648717860) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843104918) (lf 6715371534432717832222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463857246212) (lf 2105356) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778333) (lf 1071946878649925644) (lf 778333) (lf 778333)) (node (lf 3506473) (lf 13153894442) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 7600842279266732589100) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1157555957124677668) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 130851414065166) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46731190542357) (lf 7822203192758487072784) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608667668) (lf 9372026953419035902006) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 141302815146088) (lf 14027399313) (lf 14027399313)) (node (lf 15369674933) (lf 108861718052886) (lf 15369674933) (lf 15369674933))) (node (node (lf 1270064576834273307) (lf 6198817663272125448220) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341791) (lf 725160912994074632) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 9127149576) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 108862657576996) (lf 3326217) (lf 3326217))) (node (node (lf 1315079681179164676) (lf 8043564129339985739806) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1468220762757857351) (lf 1044923633766301710) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 130849266024460) (lf 2105561) (lf 2105561)) (node (lf 3506497) (lf 1071986461069115434) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483134469) (lf 3457357) (lf 111063962566726) (lf 2483134469)) (node (lf 127005338443943) (lf 7600977379558972555294) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 1157554856539291668) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876133) (lf 1062977062656868364) (lf 1876133) (lf 1876133))) (node (node (lf 9887797121270329483268) (lf 7526956208386795044880) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026049810471) (lf 9298140892434703007788) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 141300398063658) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 8781397857995132813332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 5829873772398985314328) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 9372026955618059157562) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 117112149942421) (lf 891787497707765768) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389353531) (lf 8781397861293667696666) (lf 8389353531) (lf 8389353531))) (node (node (lf 85837127663781805736280084) (lf 7600842270470639566876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 17248092168) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 115458250489868) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 1044926379994726438) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 129757942218856) (lf 10134610055)) (node (lf 89464347826477860678565896) (lf 6862972514117985091624) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 882794047985975322) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 945846091231035406) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124955783) (lf 6198817656675055681552) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176731410574) (lf 9371846805035894243374) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439694991) (lf 1044942876494856260) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017742) (lf 8781559987581718446100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118209782145159) (lf 7526983234382605828120) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622825) (lf 9372081008709192351820) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 8559955857719852957704) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105473) (lf 127553684439066) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431771) (lf 8043699236229295472668) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 108862456250380) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 747682203089190924) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 1044950573411794982) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 7600959370658021179432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410282221707) (lf 747687708901818404) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040960235) (lf 8781532962685419290638) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849055752) (lf 6862963493724590800912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 13288874054) (lf 5436448785) (lf 5436448785)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6789122479188201341064) (lf 9371720692151699734552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107741) (lf 9372081032898448162936) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 7231871349203642138632) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 1071946878649974820) (lf 3285391) (lf 3285391))) (node (node (lf 270367) (lf 8855193846986918133790) (lf 270367) (lf 270367)) (node (lf 125908377215173) (lf 725164211931660302) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 891803990382395404) (lf 729169) (lf 729169)) (node (lf 3260715) (lf 13288128554) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 9371729710346070769708) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 141298384584742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 6051225691885624573972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645284720644) (lf 9371729694952907980816) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058213) (lf 8855337977568157040698) (lf 12685058213) (lf 12685058213)) (node (lf 981902380739748034) (lf 1720481) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136354744402100) (lf 1062964970847567894) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 120409073885339) (lf 7526983236581629083676) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 747686057956655112) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 107761266884616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 8781559996377811468324) (lf 3326221) (lf 3326221))) (node (node (lf 125905692598437) (lf 6862999530218191224862) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 1157555955648282638) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 115461874810892) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195205) (lf 945866985576153156) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1597573) (lf 3211591) (lf 1062964973934575684) (lf 1597573)) (node (lf 810742502202318980) (lf 7600896314765679738910) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007083520135) (lf 738678859507204116) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892547) (lf 115462009045004) (lf 1892547) (lf 1892547))) (node (node (lf 13624369291) (lf 1144021519950659638) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577765) (lf 9297996777246626889772) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 909818394999078950) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 738671705568083988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 7527172381168909221904) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482901) (lf 8043708259921224646714) (lf 1482901) (lf 1482901)) (node (lf 51132995510293) (lf 1071986464491683948) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070709319761976) (lf 130851950936086) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 981871590655615114) (lf 9371702679952213475356) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325087) (lf 1157533965012746248) (lf 12819325087) (lf 12819325087)) (node (lf 990912328639266970) (lf 111059801817096) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440913) (lf 14094204964) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 1044950575827714122) (lf 10000343173)) (node (lf 819750800968704134) (lf 8043744273325080887326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 909815645481811990) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 6051198666989325418510) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 8855121781696298680336) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 7600878309163263246382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330831) (lf 127554154201130) (lf 61029271330831) (lf 61029271330831)) (node (lf 1648386740299874350) (lf 1044916484390076436) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252030385236410391) (lf 7379400274593406222360) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 9371873840927309676616) (lf 3825541145) (lf 3825541145)) (node (lf 14295802005) (lf 639585916695986184) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 1071941381091835930) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 7379535384781250838556) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564849) (lf 141297310679052) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 747678904554258444) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 945863685027954726) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 7379517376979811090472) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 1157536165243994138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 7231871352502177021966) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842271574581174406) (lf 7526983229984559317008) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719377) (lf 8043708253324154880046) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 13154656324) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372022478413690945710) (lf 127553281785876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963870386419851398) (lf 9371657641756916432920) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107355) (lf 9372081009808703979598) (lf 12685107355) (lf 12685107355)) (node (lf 999917328870719638) (lf 6125012661583527231496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105599) (lf 945847192219074596) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550798350) (lf 9298140883638609985564) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 127554154201100) (lf 1663171) (lf 1663171)) (node (lf 17114587355) (lf 90162772344844) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 129753513033766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 163830319906859) (lf 9150512894450206359592) (lf 163830319906859) (lf 163830319906859)) (node (lf 8043708269824413548682) (lf 891802896977936420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 1044950571801182222) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936836693155233928) (lf 8043555114444149587984) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 1062960573539254346) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464106941382832) (lf 1071939182068580374) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 9371765728147973521432) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 91270270689318) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 91268592222216) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479))) (node (node (lf 1319069) (lf 7527046288075924013086) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 88520215838734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105567) (lf 11140382732) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 127557442535466) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 106661890015364) (lf 3457353) (lf 127556503011396) (lf 106661890015364)) (node (lf 1026919682631049348) (lf 8855274911780210950174) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7896134315035445444742) (lf 141297176625172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908965) (lf 115462277513228) (lf 1908965) (lf 1908965))) (node (node (lf 24740957921293) (lf 5756068777307456864272) (lf 24740957921293) (lf 24740957921293)) (node (lf 129754184655012) (lf 8043699245025388494892) (lf 129754184655012) (lf 129754184655012)) (node (lf 1062963875027697860) (lf 1157552658723962918) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298240007368016167084) (lf 8560027921910960783380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136348821) (lf 7600977371862391160848) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 8043735281518988918842) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 17248927854) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711884985) (lf 8560027925209495666714) (lf 16711884985) (lf 16711884985))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1044923633363648520) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 127552476479496) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 8781713118765142343716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 127556905664586) (lf 13221666949)) (node (lf 1035927981531652230) (lf 9371927861033094037534) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 17248206870) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 6051207674188580175886) (lf 1908841) (lf 1908841))) (node (node (lf 1216014783430770703) (lf 6198808649475800924176) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015105872015) (lf 8855274920576303972398) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 130852689133610) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 945863683819995156) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87421443301511) (lf 8043483061248158040088) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639145) (lf 9372081006510169096264) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 8559928836122088685576) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980353213) (lf 8781532969282489057306) (lf 16980353213) (lf 16980353213))) (node (node (lf 990895282853224602) (lf 8855274910680699322396) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548465) (lf 141298250317836) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 909808493555515404) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 107763280150566) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 9371765736944066543656) (lf 128105521160357) (lf 128105521160357)) (node (lf 181424653697099) (lf 1157552657918656538) (lf 181424653697099) (lf 181424653697099)) (node (lf 136904835670185) (lf 91268994875406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 6346436645261274316816) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 9371873826633658515502) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 115462009790534) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 84672461881366) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 48929945346069) (lf 7895963151853741735960) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124061) (lf 9372081014206750490710) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 7231862342004387381256) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 91270471270436) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 9372080982320913285148) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857270853) (lf 130852689133580) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 115459727065100) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 115461874810922) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 9372080988917983051816) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1044925284308811812) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 8707908115977032499214) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1220629) (lf 7379481334988652527632) (lf 1220629) (lf 1220629)) (node (lf 1523894) (lf 8043744286519220420662) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 13557309514) (lf 16174948557) (lf 16174948557)) (node (lf 16711852213) (lf 8781532967083465801750) (lf 16711852213) (lf 16711852213))) (node (node (lf 50031738740763) (lf 8043744270026546003992) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 141296371073032) (lf 16980091053) (lf 16980091053)) (node (lf 6107521051) (lf 115457848066056) (lf 6107521051) (lf 6107521051)) (node (lf 3547567) (lf 945864784405381156) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418941878276) (lf 6862972508620426952734) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8412670172895966150788) (lf 909815644944941070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105565) (lf 14093205516) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 1062977062656868394) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 8560199086184591867974) (lf 2483101701)) (node (lf 161631833489447) (lf 7600959365160463040542) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 115459526656020) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 127557442535436) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932933) (lf 6420151563962208682000) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 9371873825534146887724) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 11141390374) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 7305658332095684329492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519273109) (lf 9372026932528314974224) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292311) (lf 9371927876426256826426) (lf 12819292311) (lf 12819292311)) (node (lf 14832804051) (lf 747672307484426248) (lf 14832804051) (lf 14832804051)) (node (lf 8523849787) (lf 7305658335394219212826) (lf 8523849787) (lf 8523849787))) (node (node (lf 33537051025421) (lf 9371720694350722990108) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 1071945231127920648) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 738668406630367244) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 891803990382428198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 15570976872) (lf 10134560903)) (node (lf 57727112241161) (lf 9372080983420424912926) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1157516374034399258) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 84671925010446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198713999) (lf 7600761199080276983824) (lf 113811198713999) (lf 113811198713999)) (node (lf 855780697969049742) (lf 7600959373956556062766) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717255) (lf 891820489163980868) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 7453376399873705295892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118207768879239) (lf 6346391613663047041048) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 8855419052257054507084) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 7231790284410349322248) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754602934462) (lf 111061009776666) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 34636696870935) (lf 7527172387765978988572) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 17247322124) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 882787994900283404) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 108862791794726) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205143287027277828) (lf 3408241) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8560118009301034123428) (lf 9150422822457658785832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129206509478091) (lf 1157555956453589018) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150634525732254580904) (lf 9529802766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361882121) (lf 9150341744470226436112) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702697) (lf 9150666020136072118318) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1157554859894734918) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107185) (lf 90170020102166) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252200188107194376) (lf 7822194189957278826520) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 9298276037806919712880) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 8781388844198808289288) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 115459727114276) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104910) (lf 6862945487022662680606) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 725160913396727822) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 11006148620) (lf 778329) (lf 778329)) (node (lf 3162411) (lf 909835981346619434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 6198790635083801870468) (lf 3473789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 8043564137036567134252) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458688525) (lf 11007172644) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057873101) (lf 6051207677487115059220) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801155093) (lf 7895990169053459496976) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622757) (lf 9372062982216054931510) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 129756466258028) (lf 16174948497) (lf 16174948497)) (node (lf 138555109966036) (lf 8560199059796312801302) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1270064576834289691) (lf 6346391615862070296604) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341883) (lf 1157506477221642248) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 945863683014688776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 945866983428669476) (lf 3178765) (lf 3178765))) (node (node (lf 1315079681447600132) (lf 8855220868584682405918) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 179225630408775) (lf 1157552657113350158) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 344076) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 15838576682) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630618117) (lf 3490125) (lf 14094483526) (lf 4630618117)) (node (lf 100616656707719) (lf 8043699237328807100446) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 1071945231933227028) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 15570108428) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121271134789636) (lf 7600743184681767469072) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34637770743823) (lf 9371927868729675431980) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 108862456250410) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 91269397528596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 6198808653873847435288) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 9372062984415078187066) (lf 3825655833) (lf 3825655833)) (node (lf 14295916693) (lf 115457847820296) (lf 14295916693) (lf 14295916693)) (node (lf 1040475) (lf 91269800181786) (lf 1040475) (lf 1040475))) (node (node (lf 85837127663781805736280076) (lf 8043564128240474112028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 88520215609356) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 1062927584632881164) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 1062940778772643878) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 7379481348182792060968) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 1157532866709061658) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 8560027918612425900046) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6420178585566483398790) (lf 6346391609265000529936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 7600977388355065577518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 1157552660737228868) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017710) (lf 111060607123476) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003801809030) (lf 7600770210677578252312) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622809) (lf 9150666037728258162766) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 81372987424776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056895) (lf 129752707727386) (lf 1056895) (lf 1056895))) (node (node (lf 34636696838159) (lf 9371873816738053865500) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 111061479538700) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 882790193923571724) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 14094221350) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 8855337967672552390696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129206375243915) (lf 1157516374705487908) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906726091) (lf 107761669537806) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 7379472327789397770256) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 17248600134) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856721) (lf 8707610882799672016918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969714099905612644488) (lf 7379481339386699038744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107381) (lf 88519813898248) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 7305658325498614562824) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 11006197796) (lf 3293443) (lf 3293443))) (node (node (lf 270365) (lf 9150341752166807830558) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 1157509776159227918) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 115459861299212) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309867) (lf 1044946171204288554) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7379454317793767399558) (lf 878304192388087836) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403915789) (lf 9371765739143089799212) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 882796797234806822) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 6125012668180596998164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645553156100) (lf 9371765723749927010320) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685058197) (lf 9150485882748046737466) (lf 12685058197) (lf 12685058197)) (node (lf 117661972979906) (lf 2105554) (lf 117661972979906) (lf 117661972979906)) (node (lf 138553767657652) (lf 14094090262) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 120407194820747) (lf 7600770212876601507868) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 88519813185544) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867210) (lf 7453376393276635529224) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 111061680865316) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063557) (lf 7600869293167915466782) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486189767) (lf 10805690382) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 1062957271447273484) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 8707773037675025088580) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x843e281eea3371f0c86ac82b10011f163e290d507a9465e8ca87470e962bdc3a68af5110e1d242fc85f50c5e18cc3188a4f15d21854347868d0dee465c1eb84408f3f1dbc3cf5199836226928cbc74b0e920ef41dc860b0df218ac0fc8256a32b18043a5874922fa1bdc32f874715ee1d3457a85f90bde0ef41d9828b18e61a5c24691610a362ba48c9c63119e9464629386f6a31f0d2c1774c738e961d243a685f90bde0ef41d9828b0d1e1a5c302865f0ca212341eb86f68d8b32b45e6827518e51b0e36286050d8546362fa83bf0772058401b8164a2fb187483350c38106063267dd17d218633ea8c5c627082946260e58186a30f000402d874f0ee321bc3b85185800a0f242f783bf076614040c3810d0361430e3a68749218618143468d0aa1871d343a386bd0cba342a3e7c7cf21860fe2836c3c920d933ee8be8cfb1a11460e29c8414a2ff011420a4cfb8e9a1d24658869704da099c3eb87510f7a45fc67d8cc4a303020c0074cfb8e961d2437b851b19f545fe3a687490d2e09b43a586f905e2419c85a8c74a2fb1d343a385ff0c021af430a8d08a2f716840bd81ae86a30b740fc8254869b45ec1a8834d132945ee4c5835b136545e63a185490b62177a20ac3c5082945962769164a29b179c3a3914ca2ef0eac2f381d6a2eb05e40075173865e0cd41755171866e0baa8a5c36903ce169c8a5516f83ce06ba8b6c33706620baa8b5c613041945a605380a51271459e16a8290a2cb0f5c22151638536085482290e0942f0f0c27385c522ba285c2fe84550abe0fba374c74d09e61ba25ddcbb917760f028b0c3d70b461232321c6430c8e182a8afc74d0dd145762cd859d07dd456e49f80a312c1084e14d8212a2b31fbc1d0515787160bba8a7c6cb0d49285e273914f0bf927c650b80a7014a27c250bca1701462ada8aac25504be1894117515387860fb28a8c1f904bd453e21484ca88030f14200800ea29b132c26886610d7d452e08781b0a2931dbc41d51478ed221928a2c5df0f5a21d441847e390ea1f8a8a1c6610c1545060f385ab035d20de43a8822903f1db441b85de8ebb15bc3ae47e78b2a19b4142847d0fce20e440f479590e21e5289fc25d008e111289ec5650e211e8e43087a2a27718441f651398c56182a89bc527022944d618a82eea26718741075131975e2eb41e0512f85ba0d9c0fc828aa25b0d84176512b83d2443c2fa83c0a253193c37b512786be44961b286fe82bb07a40ae51238abe13b41eb8446a243127c1fb511f8eda1fd2605cc0918160f0249ac1e503d224d288ecc7b18fa0f0288dc1770fba09a2878c3c90a3614023aac75521e11f763d2884f0fb9446618382eca22f158c88751158606044a607cc0d181e0f0283fc44f20fe09a2889c30505d544460f4856702c5443e0f48162a21b0e141a541d383ca0e1c0e9510b815e441c40451098c4e182a883c8610f014416196831ca2070c3c17751018a3e140240bc3c9102d43fe3138ff88eb31e043ac87cb042910361e2840ca1d70c3c87550fd90ea1eb287dc3a110b621743f946718e821d1433848178a3a14023aec1770f4a1d7440b8452a1f30f0c215840ca1ef187430550f58fae210e4378842a1e741fc22850f18fb2099a877c2670fae1d444218674a1db0c3410750eb86820bba3cbc84f0f2d2b6e3a687490e8e2d1c34e8b4095871d343a4874715ba2b6c3338ac2a1d317e42f78037001e00ac24a50e7877a0ecc018829494af17e41df83bd01d129463a6874b14ae29443188a54a17b42f41fb480b9056202a872d08908a5438e869826a8eaf1d5c00050e1853609aa5eacd0b04f62f5286fc0350181437684787c6a1b7006c86cd0a30002435e84387a28fc309b43478d0104ee419c63847658eca1f8286ac7651005434e3ef90d18002433e3b0875ea19b114c865d07f04d5432683983f6a18f1d943e750c58f9e0fec861c76510191dfe438877ea18314e40228146a17f08c411b8235173a31e4014820aa17b202c41587cca17700ac00750b9879210742108cc9173a42de0159056902b218440a50b5804a07da859c0250fb71f6c0f987590f8142c63b287c4a15f186c30550ad8ea21ef40fb50ab83ee42a684787d6a14f064400d809ea14b09b482ec00120ba07da3d0c191003605d407f87a10f1f21bc3c750a3832205d2850c037001d427e14e8266a13b0a9410c509b9a1e127466f5099883a0fda84bc191003603fa84ac02d0235424e2ff874d0e9617e42fa86230886196a848c51b0ded423e43787bc8eef21bc3bb508d8e961d2428f86f6a1171144844c001102a421e4308756a10b410c10a5083804a07ca833c74b0e920c1437c4a7b8e9a1d248338a7aa10341bc1e8507f8fbe3396415881898d731ac11a8ce4a0fb09fc5db507b8eaa1f24834d06905dd41e624e907788a641d61fd9073a09e204a838c45107aa41be40887fb90de1fea836c51b07dd41ae1368266a0d30c3c10c50678e9a1d24335866d15b129ee53d866714f1419601e800ea0c708cc830c1f520bf000482ec7bd10de1d3a82dc02104fe11e482cc191013d415e01a800ea0ab11cc1ea50538432411413550518e961d2437c504f90e2201a826c8610fb51826304904b8a72140a5a8c66b0cda2d42824d03f208f0864822c7d9208721c43e45041893a0fea81fc29d04d5) (ReplayFast.packedGroup 6 0x1b457486310aa2137c0f7874915f2221c39e85f50bde0efc1dc83b307b2183c37c864714fe0b34334835b0da2215c42c87670ed221cc43287290e1216642c68595065626945798aeb12ce043c0d6816502c205ec874464787b2183c3a587490e9a01b437c865b03de0ef41d98c1087b31d1c3a68af50e962bdc0368ae90c621d2457c81ef1a0219a453f83cd877a0ecc148439d8e8e1d3457a874b15ee01b4574863103de1d2457c8887073a0f348738a7f07b219a468043cd8c360fb21cec74715da17bc2fc81ef0e8e1d2457c874d15ea01b457487bd0cce0f3466143578e961d2430d86f680db1d1c1ab8aeb00da01242fc83bf077a03b41ce88fe86af01b4024874d0e9617e42fa83570c8e0f5c22390930c1e194a323c7470e9a2bd43a58af706ae293c319832900da01240f7874915f21cf42fc85f50bde0efc1dc8aed0a9a164438488630ece208c8ce88ff009a259c0b280ef0a1a0f2c24a43d98c1e2b7a1abc06d009207bc3a3874b0e9217e42fa85ef077e0ef41dc83b306ae191c317844704be0f5c1ec8aed0e020c345788c1c8c8f0d5c0f785f90bde34043238adf172b0f5c24a4adf8e961d2437b435783de17e42f784950e8e1d2457c8adf00da01243a58af70e7a17d42f783bf07720ecc1e583d715da15342c883570c5e1c244318767104614340778af182ca259c07a919886af1d243a38af907ae1d2c1ec874d15ea01b4024866914fe0ef41dc8af104bd01b60f787470e962bdc3a68af50e922be42fc85f5077a0ee41ab862f0c66293c0368b95088e097c33486670c3e29fc57581f907ae1c02036c7470e9a2bd43a58af706ae18cc527807311fe01b4575839d8e8e1d3457a874915f2199c0f783bd07662f34049829114fd01b63a3874d15ea1d2c57b83570c66293c03988ff00da01840f788870bf217bc1df83b3092a12441eb83d9073a31cc53f808f134a467e0d78cd7810e003a639c7470e9a2bd43a58af70c66293c0f78749077a0ecc14a8af183f21c021cec7490e8e2be43a581ef0e9a2bd41de83b3179a19a43808c1114fd0d5e0f787470e9a2bd43a48af90bf217bc578866715d62b7c1ce835709292b7e3a3874d15ea1d2457c866914fe07bc3a58af7077a0ecc1948325149e2b7c608c1f905290e763a58749073a2e4430786f6873b1d1c3a58af715da15343a48af90e7a1c24434876b0fa61d3457a8af10cce2bac3348a7f03de17e42f783bd07660e7424a829507b207b411e870103f2293a578c1ef0e8e1d2c57b874d15ea1cf45ca8d01087a0e7457888590ed221946398c1115da15343844c118e8e1d2c57b81ef172a31cc6808437087a1d3457a839d15e221643b487d11986335c20b8505182215242aa896700ea293c11e8025232f0fe48cac3d319031fec4024c7386520cac527807512cd30460f78b951a0210f43a3874d15ea0e7457888590ed221943a58af70e7a1c22578c1ef0e8e1d3457a873d0bf217bc36884db0f7b1254575439d85a20b4c527807311fd0d5e0f787470e9a2bd43a48af907ae2bac3338b95087a34020f7c615232a1d1c3a58af70e9a1d242fa85ef0d1a07bc1ab854d0aa215545768ae912ce0f5c29481090df10d5e8cb86650e8e1d2c57b874d15ea1d2457c873d0bf20efc1de8357134a16641ae85dd0e520e74194832b10e6293c4b3876710ae1b4426f84e315d223fc03a80ec86af1ef4077874d232e19943a3874b15ee2bd439e8af10e12218c432886b0ece1da43b6887310b21e741ab896703c2055c024919d11fe302e16984e30da10d5e3a4874715f21cf4081810115da2b7c2c883570e512bc6195832512ce040456f47bd8e8e17bc1df83b32332465c33287470e962bdc3a68af50e922be439e85f5077e0ee42cc835d0e521774439839d06520cac3b38a4f12ce215c0b286d100ea137c57445dd86ba1664384872910c6176e43a887283df1d343a491970cca1d1c3a58af715ea2be439e85ef077e0ecc0f78a4f06520b443de80ef0bba1c2443188650ece1da443988590da2176c394835d233117762ee81ed0f7a03bc3a68749232a1a343a3874b15ee17e42fa83bf077215242a685510aaa2bc45768ae912ce0f5c0b0853918e611022eec7bd01de1d1c3a68af503de293c168874b15ee0ca48cb86650e7a17d41df83b918221c242ee85550da2259c42c81650ed201243e8823c8f7b1d1c3a58af703de293c1948749232e2be439e8c0b0f7a30446408708a33b17e41df83bd01d9320639e87490e8e2be43a58af7232e07bc527832918161ef4576874d15ea0b448ca868d0cca221c2fc85f50bba15242a886d115e22ba442c83d70ed2182c3e88403047a01242214c118e8e1d3457a82d10e962bdc19491970cca1cf42fc83bf077a219443487690ed621643e986d1047a138c02480ed11fd302e2a685910e12142c41b88628f7b07bc3a68749232a1a34347826d232e1d1c57687bd0a3e306a400c02503e20f523dec74715da1d2c23787490e9a196c20b83d70f7a1f1617886f88f7b1d848468c108ec30f3c01281f1900642c40fb41ef8e9a1d248ca868d08de1a3c13691970e8e221c3a583bd07720ecc1d582310dee1be4305908d0a0a146c17881f90f8a189463c81ef181607c43a8d0dd042d07be01081ef0f7a1f0c3a887610f8e20041ea821719011f166388cbf1836)) (q (ReplayFast.packedGroup 6 0xbc01583db07c62cac5a480d102611c1e1d983bd05161d343a4885b084a2a4c36245d787660eac1a54549a34625c21cbc665092a17bc2f3861b2122160a067c7490e8e1d345ad835d0b321cf4067876710e646748be874d0e8e0ef41dc83b307560a5455083970a9244c42ddc277176d15261cb87470e9a0ecc1de917d052a2a8413d827f18c50e5e3a3874d019e1d9c439874916b60d742cc873d0e510e5604c8bcc86f7187c1f643258cca17e42f783bd0766021c14882f589222a4c42d4133864a0bd2098c7470e9a17e41de83bf01da245c2fa83b902ca2ddc027897081a71d1c3a685f9077a0efc076891710e6208c3d6874916b60d742cc81df0e962d6439e85ef0a9a1ca433280d114c6143404883cb092a216a068c74d0e8e17d41df83b901de03d40b28970819f1d243a3874d16b60d740ef874b16b21cf42fc85f5077e0ef43cc8863019e2b9406889710aaa0cac0aa8153009203d40768b49122e01340278a6b1656034c0f681f91542023c09891a1088d04c616583cb07ae216c26e87e681a71cf41de83b92342097a068c7470e9a033c57285f5077e0ee4068830702c1034643187470e961d345ac873d0bf20efc1de80d3169a1524068891701da46dc0378a6b01ab0ca438340d18e8e1d2c3a68b5901a62d342a480cf15ca20c43da874916b616640ef873d072e0dec1ca8329064229ac03681330262056451985bb0bbe072406a80d116dd0dee43187470e9a1d2c5ac80d3169a15240e1c73d0e0905fe1748b1c82670efc1dc85f502ca01248c687470e961d345ac854910621e143a48b5b0b32077c445873d00ea01a459584e10bbe45e406d85bb16a60284519917702fe003a069c7470e9a033c57288630fde1d245ad835d03be1d2c5ac873d0bf20efc1de8133027228cc036832106f60e840698159021203b45a489170a9a0b3c165870914d62a8431790e681a71d1c3a680cf15ca1ed40ef874b16b217e42fa83bf077a0ee40b280d3072e245c03780e9236e0d6c0508c1b179206440e143978e9a1d1c16782cb14d644bc55040d38e9a1d1c0388075122e0b3c53540cf8fde1ed43cc87490e8e1d345ad835d03be1d2c5ac873d0bf20efc1de8325235e25c48da85d70a9215342a88b4d16922cac1cb8133027228cc036837b0742072405080e9122e033c06943978e9a1d1c44585f5077e0ef41dc83b307560584895810707b2149c02f919b001d033e3a687470bea0ee41cb82cf019e29ac0e48075146604cc88740d38e8e1d343a58b59236a15445958549169a175c3cc91af12e20c943f787b50e922d6c1ae81df0e7a2e9c0998139146601b41bd83a103920b3c0698a6b00ea2dba8dbc06f00e2040a8dac7470e961d345ac83250e7a46ce4318704a363149c57b8494a35f0c940ef855501e6054a8d6c7490e8e1d345ad85990b22272c0878b48a1231d2c3a490908f37219c3cd51ab8a521bea3f8c7f1074146a6309860aa34318bc38444018012000c3a687470e96179c1df83bd07720eac0228041008e076412e82551466188c30991a10ca22d342008121168602945ed51a78012000c3a687470bce0efc1d5840100822d0c5b981d9014a28ca8d2c1e102ae03743cd88670f0d468e3a687470bea179c1dc83ab0a8a0c745a6812300d9122e2fc85ef07b2423430a861b091546863a687470bf20efc1de840b007610145a180eb1656245c02780a516e5467e1508c94a33b1994394514583be05ac2db9145033d466e3a687470bf217bc1df83bd0766123422e8085010e11645a980e9035e45dc5a18917139628cc052816b17bd4666195870502ae4546435913f90721e72874c2c90da132e6042803f001d2ba609c910e94c70d740d042cd95d20b3465c8421197d21f63a5887c82071d343a381030c62298a081c74d0e8e040c59550e7877a0ee48a848758c6621d2849c74d0e92415e30a868e99f31d343a587490c1a1944302868e98e717bc1df83b3233e0452608c5df0f36219c41947898ed61e22097c5f50bce0efc1dc83ab025e443c01a81d890fb1d2430a86f690ab21543d9c87d0f652e4601783ee87b30f643a4874b170f0c1c37d465b8482203a1ecc51f10b645f4183865b07b22e0e5498cf895e30f645494ae9859a108c5744a938e9a1d243a38a9315e22d6a59dc74b0e920c1c37c4af7860e196a57ac0ed122d298e31b8a6a820718cc53141018e961d2408181010df52bce3a487470e962d743a68b5b0bf217d42238b2f0c62013c5c84af18cd62a92576cadd0d3e2d1a575c61d0df12a4e3a6874715252ba620f8cd295bf1d343a5835b0e8e2d644b88a6b165618dc0298b909527199c3368aa086af149c1ab4a7f91fe0f42527c60f0df1269621e83ea92cf0f5447fd19b03e9221e3a6874b0c4a092c329478d8ede1e3242dd17d0e020ef41d9829510b521d60268b9090b745f438087470e922cf43a68b3b152619a4362480f8c3a08323dec03d01d501862fc85f5077a0ee4030913e8e031d343a483bd0766109434bd17d05151a4e1e8919b03e5196e3a587490c2a1be232cc7ad10ea1e62323c76b10b5165619585dc884b1a5c300869287b30ef41d98294873b19a40478bcc86b7196c2ff8658859b2e1c5c1841d172107be384842510d2217440741ad877a0ee412b825d0052415a036c39d0e8e1d3457a874b15ee) (ReplayFast.packedGroup 6 0x1c04099c747077a0ecc5e68291025f04bc45d809911d504be0488093132d03562f780870bf2020c3a687490922185406a9161025e0404347412f878a17e42f386050cba133c2084101877a0ecc34b40d58bde17e409940d18bf217bc1ec8491091a149c43e40cf885a01e205ec7470e961d345ac83b30bde0efc05e89cb036203bc080897103c2033c024873d0aaa4662067c0cf0e8e1d3405e89cb076617bc1df81b10e921d2c2fc80d123621bea068c7470e9a02f44e583b30bde0efc0d880d10202033c44585f9021e03540978c73026721f4248412f8e8e1d344b885f9077a0efc0768917080201145358adf009a469a06ac74d0e8e0ecc2f783bf017a272c0d8810f169246b4068874b16b204044b8832b0aaa033c077888b0e7a17e42fa8af7092a0f2c30d850d07da208c22287670c5e218c38440d18e961d24085810d0df5033e3a3874d077e17bc1d980bd13960f640d840bd8e8e1d342fc83bf077a0ee41d983ab019e047406880ed2256245c4b880bd10b602445b7814b07b22e92069c42515262f3205ec5f9017a17bc24886650e8e1d2c3a68b59077a0eac1d983b9019e0474068912b12e20cac2aa874916b60d742cc873d025d034605e87490e8e1d345ad835d0b321d2c5ac873d0bf217bc02480d1169203544b885550656034c42d84910cca04be39488730ece46ca069c1df0e921d1c3a68b5b0b320d7402480d11692034c097819f077a0ecc04c8aa1026645f414a413388de1c02097c7ad0ece218c3a3874d009203445a480d512e21d2c5ac85550656070a084cc4708f22eaa06ac0d3017a033c08e87490e8e1d345ad835d0b32077c3a58b590e7a17e42fa85ef077e0ef41dc83b302c204240778ae5033a1ebc3d887690eda1fac43c81330e5207b4332829505e9034e05e80cf023a1d343a385f50bde179c1df83b90756059c0ea8a3302d62d4c2c0878512e2122c0b040d1817a033c08e87470e9a17bc2f383bf075603440b381d5146605ac2c28b5281a31d1c3a5874d16b215343a48b5b017a033c08e835d0b32077c2fc85f50bde0efc1dc80d512e20584077819d0f5e1da4412850d079612341ec40bd819e04743a487470e9a2d6c1ae85990e962d642fa83bf077205fc0b380d1009202f45a480d512e2034c0b040d58a9a077c19580f502ae19640ce40d38e8e1d2c3a68b59017a2d242a6874916b603440bf808702ce0d742cc81df031e222c39e80ef004e067400781150f5a017402f876714d6040c43180d4817b03440bf874d0e8e02f45a9857d010e059c067874916b60d742cc81df0e7a17e42fa85ef01a614a407783d9033a12543d886650eda21e439440d3823a1d343a3888b0bea179c1df83b9075600ac00780350076076429f8a33169a04844b8852702c103463a6874702fe059c06980d116910446018852881a71d1c3a5874d16b20ef41d583b30772033c08e912b12e20cac2aa85f9077e03b448b874916b60d742cc81df0e7a17d407a80d3033a1d9c3d7879910c61da40ab8709104a013c317850d16560f2c22340d18e8e1d341de83ab07660ee4067811d225625c42fc83bf01da245c0bf80bd16a615f4043888b0bea179c088800f025e0d5c0268a6b080214fc0688b4d024228ca1abc7470e9a17e41de83bf01da245c067811d0bea2dbc8d3809122ca216a097c7470e9a0ef41d583b30772047489589710bf20efc076812f122d04463a3874d077a0eac1d983b9019e047489589710bf20efc076891702fe02f45a9857d022204be595804f171904463a587490bf217d42f783df088e14a40888a4e817b033c08e87470e9a17d42f383bf075602f42d985b70b622d0c5198b4d03b212e42a240bd8e921d1c3a68b5b017a1c7458e40bd8ad605fc0438167019e04740c7874d0e8e222c3a485f50bce0efc1de83b907660eac0c381d9025e05841ab897101e603d45728b4905d201b40918b4d072e02f437a8549a2fa0a2c34743978bf217d42f785e70c0a197c2a284b90082119c208800f07be1252097c56b02fe021c0c7818702ce033c3a487470e9a2d6c1ae859903be222c2fc85ef077a0ecc077819d0f621db443c839705222a84068800f005a00bc24a870681a3179c08e83ab077e07643a68747025e010401f8548817b179c067811d07560efc0bf8087031e061c0ec874d0e8e222c2fc85ef08d611b424a80bd01a2003a1cbc7490e8e1d345ad835d0b321cf48ce437986420de41d04357819e04743a687470bea0efc1dc8161174a1f9c4b8417f819e04743a687470bce0efc1d581d514660e5c5a9816b0b6e2eac1ab8971023e01b43f380f315ca1d243a3874d16b61c740bf47e78e8e1d2c3a68b59065615543a48b5b06ba16640ef873d0bf20efc1de819d0f5a1d9c3cc883102ae177c02480d715e90d5e3a3874d0756179c067811d077e0754519816b0e922d6c1ae859903be1cf42fc85f50bde0ee40b080ef033a1ec41ec876d10f21ca4332835709290e5e067811d0e921d1c3a68b5b06ba16640ef873d0bf217d42f783bf07721f9c5c3897102c203bc0ce87b107b21db443c83970e512e1e3a3874d0e961f9c3a48785169203d45c38c048fcf1d1c3a683ab0bce033c08e83bf03aa28cc1d9816906962c723c2c7470e9a0eac2f380cf023a0efc0ea8a330bea04845a6813189f61502068c74d0e8e))) (q (q (ReplayFast.packedGroup 6 0x419c12a406187b20efc2f783b303620f643a487470e962d7405e83bf0bf20ef4168918d12e6117c0758b2f01da018448d887514dd117e3a487470e962d741ec82d1231a25cc00489cf017a0efc2f383ab007600dc01a81d9146e117c5978631183630a45fb80f5024206d467a8b4b169e313c27d818688bf17e42fa8595088103ae3a3874907b246344b980eb07961d2c5ae832b017a1cf41df85f9077a18c40f78c1b009e052c48d87bd185103ae3a48747077e17e42fa83bd088e2bcc597891b059a010407542d18e8e1d242fc85f50ed60b442238b2f00da0b32168c76b0e8e1d243a58b5d017a17e42fa82d10c62117c59742d18e921d1c3a58b5d05a215541958049139e077c39e870910d620e43ce8155023a2194433883307b21dac65f8c1b0bf217d42f3806d17921104669819b165e10642ef852d0a8a2d3a168c76b0bf217d4168845f80da1102168c7470e92012422f89cf0e962d7405e873d165e137c31885510eda29bc16883290e122194434886710ba21643e986d1047a19941e68aa504fe2f223b6c7470e9225cc573806f12361d243a38bc9225e023c552476b8e8e1d243a58b5d017a19643b59193165d1dae3a38749139e17e42fa859500da11122cac7490e8e1d2c5ae859506520cac537807512e5165602487490e8e1d2c5ae80bd0e7a16544b985550ed618cc537807312361c1405e84e305a61d243a3874b16ba15540ef886510d6219c41c87870f3a03740ab809101ea2cf41eb8b4a8ed7196467a45958cb21d243a3874b16ba02f403a8a6f0c6633d20f7c4df0c6215440f7445f85921d2c3a487c48593186c1ec87490e8e0efc2f783b305921a5c0d88aa5167a034c04c89ce87b31d243a3888d07b2165459d85ff0c02117a3b4c48b15f116561648b3a8387041400741018c3a43b206ac59914c61654394406d8e961d24080806d07b21a5c30d919080db04040e1806d078a1d343a487470bf217bc1df83bd076606c406a876910b61094069812f01d203b40e5800f0e8e04bc0318b830ecf14e40a040d38e9a1d24069885a81ab17bc08083b3077e06c406a8767078a01b43b4c6970c361d2c3a486f707c6003a3b3c74d0e92216c2128b828e030f14015842d07d5035608081c300da1d343a485e7077e0eac32c869710b610945498bcd198611d4674857d030e03540ec46978bf217bc24684950cbe424a32cc61b2121122e3a4874709162d3a2d8c1e1065615540a991510e11165643c858d90721ec22a6c623088d122e0918c2e88bf17e42f790930c16186c24a44018e9a1d242ff86050c56188c313868f192a323c3658c9083870eac1d9834b03850de619289c9136a05bc4c14325864a28540b58b1686eb315c3658c4e86431d243a389cf13921c744da42c9877a0ecc30e86150529070e0e1806d078a0ecc1de917d051617bc1df81af0e9a1d243a385e70b0a160c00782ed060e0a0442d84250e0e2a4c1ba8996850317e42f7845b212612541f29090838717bc1d983bf035e01b41e280bd0e921d1c2fa85e7077a0eac8be828b03860a045908b17136a2a240b586690e0e285436281d50c2a21f4068800f16760f8c294428187660ef48be828b0bde0efc0d7806d078a02f43a487470bf20a045aa89c9153e0c94334870722ee1b1406a800f10fa0f8c24642818e921d1c0b6871d139d070e1d983bd05161d243a38bab187630cc13a82c881ab0f143a587490bf217bc25c846708da1804302865f08222e5437b40d1878a412a036c3bd07661a5c03640b98ede1eea036c401010a034405085ef07660efc06a81af000a0f143a6874b0e9217e42f383ab0386180430286f708be1994212848d22c216141a590910822104c05980b9017605fc1408321178a02f43a587490e8e1cf42fa83bf077201b40b2808f1232246c48688ab0c6215442ca43218e921d1c164caa5153e1c74544406d83be02f4164874b0e921d1c39e85f5077e0ee4024807902c204e4036832109c6023c06d8aa515461e2c1ae911f06f10c8605e874b0e921d1c39e89191236243419086310aa21772140c747132e0a0413089b488bf02141e285f90bde0efc1de849110b604cc54980ed016633a45e6841108ea10b466141c3810a03442f783b3077e06bc3a385f92126124442d813315260dd405980b1134202f43a381c31a121a7c4df44018bde0ecc1df80d5035e1d343a485f9077a0eac0748101011204cc22e845908be070c15e848b20ae1002245c5ef07660efc0d780bd0e921d1c24589cf0cd2265a245c3bf22ee17e41de80e9017a1d243a3848b0cd2246c56e8b47011e029c5d0448b817a1d1c54b8a7d13da2a7c34f816b18ad10061de83ab057a17e41df80e90e8e32b45e68bf91a120a8447e89a1011e29f2099c74d0e92216c2128a9302650dd66298bcd03223072140c0bd0e961d243a3873d077a0ee44e689cf1176265c4da8983069a078c27182d30cd20dd42008987091621cc43b87670ed61fbc42b87e507421b44140832b0c5e18c40f6893304be01d44dc448b8e921d1c4e7873d0bde179c394858d0b0a2722200c63306520e5e87d86d086af02f43a58747163e18cc52d432582da05a451742f5868a09a20e1c74d0e8e063e31386bc82ff1d243a38add15aa1c7455a40d58bf217bc1df83bd07660c94043808301d203440d880d510b6) (ReplayFast.packedGroup 6 0x4242b78832910f11242f785e70b0a17e4248885690fb112443bc345021121d62fc85e70f16133a225c44b180202146784873955a1c545594869868a09ac83d87d88f3b10741e8444b8f8a112c3ce486597a209ec684485f8482082a3d7cbd108f23422225c85f0bde0ecc04185ff0c0a1d343a4868f0bf211242488cb50bce0eac1a5858510ca21a43f387af08961faa3d7c5ff0c0a1d343a4868f0bf211242f784910f5d21a642d874d166e2c04598869b0fa5219622485ef0bce16141d983bf035e1d343a38109068a15bc5838b11135a2c5c541869b01322f4242fc0830bfe18143a687490d1e32d43a386c3089702c422485ef07660efc0d7823d0bf212443a485e707560d2c2c2844b10ae217c38a87231609217e3a68749166e26f459c839d1225215e5408723151d112e22485ef0bce16141d983bf035e1d343a4844b02120d142b787b1962226b458a839d120904260848c52889711242f785e70b0a1d24419844b0f6120ce541871715391e763e28449196a0ef41d5878b057a2ff42ff86050e9a1d243478bf9089217e42f7879d09222e8414e827b08f229ca3e2c3bd07661f141454825a1e609a2411c4490bde179c2c28451089e1f9c3f5c7eb0fdf1a8434f80bc8fd71d340bf869b0e462aba3f3c56f18ad1f4e1a28c568f8b17fc83347bd91e2243c05488c68f3b17e42f785ff0c0a1d343a4868f0922179c5d08bf117ca2fe4314862b08f2133c5fe8bed093a1e723ddc0a5014e27d23d8c56f189619642b78bab0e9217e42f7848d187e11d43d7c85b0e2a2cd23d6cb39166e19a4547479d90b61d343a48b330d362a343348b348f1718142fc85e70102189c2654787956e2c9c34e8b228f0b27c44844781836a02bc00090870f0102063a68747077a0eac36186bd0c520ada03fc081000601fa378c6f10c151dbe16f80e88edb1a942278ce510a11cee2e3873a8ed741141324163862e0bbc1c3813e80bb01740b1476986e21cc239ec4ed0b3a17f2367c7450d9d1c1e27a80e88da3079c0d845bb85be0a422d8c02b0c2226922cac13906620b22296c61707d5136e30b83ee891715642e584e70bf9117e32e86c687db00f405f43d9876217c41df873086a300b48b541a183be0d6404781a08653000486b817085a30f2488042c98aba058211ec5f90bde0ef41d98291092204ca0f7c7cf042d03ae1f483ed0c2e1242069c28b091a109203ac6210ca501be41c878a80db0b4c27180d880c31d243a3874b16ba0f64036918d12e60cac030862f0e7a1554384886510ce1e1c0f080bd077e17d42f783b9076606c44e7806f12360b4c271807501a60284020803f01b2036c0478091009e01345528b3d165e29bc1a891650df5034e05e87470e9201b4037891b05a61cf43a58b5d07b246344b9832b00c218bc2aa870910ca219c42c84e30d9e1a642fc85e7077a0eac06980eb008a010c26882bf15d903ae07580cd17b2052c5ed40eb974a052c5d340d38e8e1d24036806f123601d405e84e307660f642f783bf0362273c3a58b5d231a25cc19580610c5e1cf42aa870910d620e43ce886510ce20cc0f085e707562dcc5b78b7702aa066c08e85df03b2070451b4075817a0b4c39e87490e8e1d2c5ae83d900da46344b9832b00c218bc2aa870910ca219c42c84e30d9e1a643c381e1077e17e42f383bd0756012401d8039006e00d406d81d909a20afc51b8b4701522b72037c3bf0bf20ef4076803501d101b6030862f05920f643a487470e962d7439e83bf0bea17bc2f383b907660eac0368049110e01bc21b81b1139e077c03a897306561554384886b10721e740aa811d0a8a0c743b440758e921d1c1d983d90bde0efc0d889cf03be0184036806f087a012431782c90e962d741de807100ea246c537832901a6023c55290670515034e05e84e305a61cf42fc85ef077a0ecc06e878b10721f5442f823d181607b43328295092a034a037c3b307b20184036874d0e960d6c12887490e8e0efc2f783bd0362273c075897300de246c14587490e8e2a9467c808f179a16ec5d740eb80c201b43a6874b06b6094416487490df21d1c59780eb00922d7444680bd0e7a0efc2fc85ef077a0524195807903de03a41e5800f010a44bc2468707154903ae036804900c218bc1ec87490e8e1d2c5ae80bd0e9a1cf41df85ef076606c44e781df01d62cbc1ad84df0aa201a4032897312360cac169870910ca219c3c3885901ba302c0478665079a2a92075c7490e8e0ecc1ec85ef077e06c44e781df00520124030862f0e962d7405e873d077a01ac033897312360cac2aa82d309c61c2443288670f0e216406e8c0b011e199414a8aa480db17e42fa80eb05a201b422142d18e921d1c3a58b5d077e0ee41ec85f502ca25cc2aa832b00c218bc39e870910d620e43ce81e105a204740aa80eb0bf217bc1de83b308be0f5c59e81b101da273c48d91af009a02445738a6f225e034a22fc7490e8e1cf4030862f077e0ee41ec85f502ca25cc3a58b5d05a204742d885ef07662d2c07a81b1139d0b4603680eb0e921d1c3a58b5d077e0ee41ec85f502ca25cc19580610c5e1cf42aa870910ca219c42c82c9017a1d342fc85e70756110c32c853f20ce1bdc1eb8b3d09b6122c57c831d0c4a194c10d8add21d2199457840eb8e960ee403082c90e9a0ef41ad86510c4a)) (q (ReplayFast.packedGroup 6 0xefc2f783b907660eac17682ef063a00f40e581af001d05fe0bf8cf0873b00a400741af830a042c0d8417f8e9a1d1c36184970c4e1e2c310817f035e08f41cac2611a090dd65ab8a690c6e2ca2192c0810c0e17e42fa8441216e1112130cd0b0bfe1d2c3a48cdf19fe1bdc37c917d0cb214141788c79199209dc239841d0ec108f630285ff0e9a1d24346868f08de09b483f41af8c520d040d6c08107720eac177818d03960c720bfc6270c4218142ff874d0e9217bc2f3856b0afe114c409881910e220ac40387df035a0d04134826d0d1e08f40bf41ad8c0e18840408629035a18142ff874d0e9206bc346868f08de09b4099907e847b020466f90b907ed06be310813304d209b40bf83570c5217fc3a48713193242fc52c417f9a0209ec5e441338e421c6c03040b5816a32d4678823d07660eac1a586050bfe1d343a483bd02661a34347846f04da099c3ef882b1032113c22888230fce15bc15c849d0c56310a099c23d0bde179c2c283b307560d2c3a683bd0266188c31582b902fe21cc6858d0518b61b2c1a28260826708f42f785e70b0a0ecc1d5834b0bf21324099909b035d0c863a687490d4a1db45a0884b0cda1d5211ec5ff0c4218a411e8c4719120d1413587d910e21f2410a906718d508f62f785e70b0a1a641d983ab06961d343a4813304d61f7c415881918b615bc556845116222c5435d846f0cce33ea099c34518b502d665a83b307560d2c30285ff0e9a1d241de80b5047a1524099423d8bde179c2c28c4719da0d1414e87ef191222340d74133816a17bc2f3858507660eac1a5874d0bf20f34099823d053a1fbc0d784c9111a100461b82618ade2c4211ec74d0e9234243f38a83162219a458a41af8e921d1c5838b0d0e2a2c2a099c74d0fa609841a2829d18a630dc312862b111a0dd4621849d152904263898b14816b0ef41d985ff0c0a1d343a4878b052e1d1c36185490bde0ecc1df81af0bce16141d5834b0e9a1d242fc83bd0522124405a810904c208f438a813316362c143358ce8847b1d344d68b11160219ac1ca41338e92222c38a8b04821317bc2f385850e9220cc2fc85ef0922179c2c2887710ad02d62fc85ef09220ecc1df81af0bce16141d5834b0e8e08f442d8321016a0c940844081877a112c05083ab01020af43d88cb50c0a17fc3a687490bf217bc0998087178221d467682a10f8a1a3c2488ce9158609ec48b4133877a112c05083ab01020af465a86050bfe1d343a483bf0bf217bc2f383b306962404347891301d206bc1ce84d108b2118c31581331212221c15088ed089632d404085e70bf2028448085ff0c0a1d343a4868f12260e74268862b077a0eac15e845908c60ecc1a583bf01d217bc0d78133110e22ec48482a1092e0bbc18788eb21390e761d983bf01420ef41d5834b22ee0af43a68749073a117447c82a10fd605fc48b890d155123e62f783b3077e06bc62b87d310ca262c4f2816b15050e762f783b3077e06bc05083bd0bf203a41d5834b22ee0af43a6874902662424150891711f22b2456688f3073a267247cc69b11f202944fb491794f21a6c53a49098bde0ecc1df81af0fa62f444328a811316024446e49018896028430285ff0e9a1d241de83b3121221d422c8900921324241d983ab0696112c05083bd01020af465a8749122e05fc43987eb12332b3438b8aa890e71d243e988728fd705fc3a687eb0d362b4248bc081089632d41508d0e9227112c0508088921318142ff874d0e9217bc2f383bd0766161422e89018d1a0a42040c44b014232d430285ff0e9a1d241df85f90bde0ef41d983ab0c521e2c04086bb010e116423180e9035e1a34148834b0266221c45d829b120223b6557899915660e744764901889632d431480a10f161d342ff87490c0a020422c868d0d76021c23183bd07660a441d5834b077e17e407485ef035e04cc44388bb0536125c177830f043223ae3e6882b0f0602b4391874d0e922b44569839d133d22ee5d9827b1921221e1df80a122ee221c14d8a7314ee278c5388a7b02de314a443c749110e30da3d8c44b014232d430285ff0e9a1d243a383bd075611243d8878b057a23ac3e2868f1176240443282a1159e2b3438a8ac692031d1c4848a9691d7112c05083bd077e17e447580e9075611243c582bd0f6232d430285ff0e9a1d241d9917b03062404347823d11762424432890d05422aa2486c2610e2e2b32484c5f9089217bc248874d151a2a5453a869d0f5d22ee2fc84490bde17fc302874d0e921a3c24883bd089602841d5878b057a32d425088bb0f5e219414d8a72920317bc2f384490afe18142ff874d0e9217e41de83b305221a3432c848c91d7112c0508449011122ee250849f192a18ac66d488d8bf2179c314862b0991112e446808508961ec4678488d88961ec465a86050bfe1d343a483bf0bf217bc1de83b307562fc4043845908c603a45d081af17be1a341488bf9069604cc13d8887868a20ce4198715150d1ec62248875010602cc05d8cb50c0a17fc3a687490f8a1a3c3d8487d88f209ec41247b1889217bc1d983bf035e08f42fc84910e9a1d242f383ab06961614443887d0f62222c48089a916060e74582488b889215bc08447b18e9a1d243d8487d910e17e422485ef09221d24130887d0e2e2b02443c4490bde179c2c28749110e) (q (ReplayFast.packedGroup 6 0x134400782eb00220bc40ff825f00561bdc282828b0d1e1a5c234880706ae20cc1ce82a1035d0e766508ca9083a32721abcced0f5e215a140c0b50102181c1de83b90502188c1ce4281835a33fc03180a10102181c30285f90bce134414088071212175c177830f06ad0a061408063014206b41d583bd057e179c2fc84d10e921d1c567871315990a0603188eb035b02d42ff83bd07721884314906704ad02d60d680b50502188c682428199fe018c05080810c0e18142fc85e7050213442a489090bce17e403180a109a20ef41d582b711d6201c0d7ccf1035e32d22a4c063050223ac2f385f9014213441de83ab056e1d243a383b306960bbc187835712322b3a1abc06311d621a410c87c910e21f642a483b307560d2c1ab87d3068a1294621454999421294658435791d60ef41d580a1056e1d343a38aaf156a1a6c1358cb0850333fc05a83bd0756018c05082b70e9a1d1c31086c30f16323c6548887092e0a041ab852b111643ac3f042819952175c88187c4816b18bc1de83ab00c6028415b8cff0102181c30285f90bea0ecc05a862711d6343c190840707fe100c00788f90a0613fc1ef84a1088e33c4014846905160a0205accff077a0eac03180a1056e020430386050bf2179c05a854909a223ac48588f88a9318bc1de83ab00c6028415b8cff0bea179c3c58cb519320d5c14d88ed0a890efe0078103821a1b4205ac62f077a0eac03180a1056e0efc1dc83b322ee0d2c177831d0a92295c190874b016a040c318863511ad040e05a81030e961d243198872835b18ac2f385f900c6028431484d10c4a18dc6828cdf1a1e12940d646378c56189404086070bf217d42208445007242ea319c1b10c661c5c53041ad8e9a06b448986370c662c8a489c74d0e962cfc31a8b248cb3196467f490d846e085a485c807121315f42364901804a0f52083c00f020e050246bc9df0146235a47cc74d0e962904565863315910e7612b825d00760e72476c549064121d601c800e86431d2c19041ad8e9a1d2c0d641b18e9606c45284869990a129464a480790ea21a466d43218642201c5228631147d23ae475829b054a32c2475d19f18f922ee14d906a911b09b4104488b80c6334c6478395110f32a414d8c8e90ef0fec82787d890eb12842528ccc90e7286c55d80a3121521a624f8cec90af31d44b38cc4909b0fec352884b8ebe2022419c74d0e8e1e1a40cd0bd04311d7e430884c8803410c3fe43758ade114a190c74d0e960c82192c21904c3000486787cc844b00740f941b18c662bfa0bfc03d0649041618c814680c7018c65a40b582061d343a580b50e2e294458c863715f902d63a6874b0e920dd2031c0b50bea179c11280630c56041418c8818820b018c3158225016a020430382eb180200fc00781050801040e3a58747017a040c0bf8635165904161df85f50bde179c1d9853d0a8a15f40e5813f030e04140d84063844a1d7c05a83bd07560ae40318c010102181c30284b90082098423648078c6618d455d47e18c0a17fc3a6874919a60fec40388710fb21f84132432195ae290c31b8ab880c70ef41d5875f0572089405a80810c0e0efc2fc85f50bce0ee4190831d1802072c01e83ed001e20cc29e8063028120ce2be918486430ef41d5875f0572089405a85f50bce300419088198a8a100667f83578c0e15f428143218102072c01e832107d90c960e58146844b1d7c1d983ab069620642008d0f18b60d143a6874b18020c94177822504422ac4557863314790c96315862f0e9a1d2c177822106ae1a7458c8a550c6e0c9457e48238fde1d343a38b090d3a2c3240cc4010c4a3412200c3ab0ebe0ecc1a58401193221a462d47eb87f61f9e000880710e21d4a3afc0b50102181c3028c01097e11b43af857d19fd018e03180ec8ebf181c04084bf0c521d343a386c3052e0ee41d983ab06960bbc187831d007a003c64c82190f9a20ac3af801100011f16627834520a5152604086070bf217d422084450056428205ac0b519690c863038081001e0efc2fa83b905d604fc082806302c902d605a8cf0847b2abc38b8ad8835f1d243a38acf159a1c5c38a90cc835b2994533863114b905fe3a58747020629b205ac0b502fe30040d6888d035e18ac3128d052136343c1928549044a0bbc1a0823d1a161b2c19045498e9a1d2c5658ac90c622ada0d7c62b01020a5c22585e70bea151401f80c90c4a181c682909b1a1e0c940d781810a0633fa0d7cadb0e9a0bbc11081af0d3a1c5c58441af8e961d1c0818b44835b02d40bf8c010bf2179c1de83ab057206b431184c908020ee41d5808108960c742f385f50a8a1d243a3909b185e2a9c5678acd158a1c5409281af158e06044f9444b807a072c06441ad82fe0ef41d582b90a9218b402080810c0e003c008844b035a1ec61a090e28897112c40c882b0fbe04cc135476190261a9c3aac871109515260bf8400889715ac130849708a51006687829d19310e56862821884c302040648181035d05fe678817f052e189c31486210c0a17fc3a68749072a04cc13587d910e21f2468282610d1e020430385f50bce326467f8219042a140c1878235046e15141758c79173a080c85043cd99fe1964664439582fe0a5c31386210c0a17fc3a687490ad604cc13587df10562064228846f0d1a0e520d7c0810c0e) (ReplayFast.packedGroup 6 0x2aa6554874d0e8e2ad434d8aae952f098410b4a5f84ea423c11245d780261d8a0d8cd031962018c3a6822b16ee175c52f87d303612a561208b868e331c6438f806081a71d343a485f90bde0ef41d980d28fdf1fbc3a68747152a1a7454b4b87807208aa419c74d0e8e20cc3f78ab90d362af21abc615078e197c1ab4b838c32182a5bbcb991a0608dc64a432198be31c463a8c63053a0c825b9c65d0d7d2dbe32e86bc96bb197c2344b5b90f21ca25acc3330e212d5e16c80e896ab002400280e901ce0b8c03e4b53835645bc1b48118969f166c2c24b4d810a003a1b6c36d05212d2e16d86e49693011c1174b4785760af402382d704592d162af855708191f9e3f383f69687105c32a4b4185da0bac1a0830f20912cfe06480c1167b0b640764b3b893a113a566cacd10112ce63be881a966f15740b24b3588e60f54599c451166314142b58500965f434c1344b2d8322027c594c7790ead2c9e18182ec964b14ac591c50509fd2c86310860a963f141427e4b1d860a0bb258cc3c923012c5e2a487a502e52c360ea80c896170d9c16a83c09613189c2084aff978a2f0c1e04afd989631241e04af9a1a6099a57bc4ef22bd2bd623c84731bb52bb63128aec95e7451c3844af189d21042576c24304552b9e13d809c95cb184c12884370ca929ee53d881a95bf17fc2084add8c461042537c43d14dd2b6e1ea85050a012b6600c875695af2b5c00c80151d112b5e6a780231a652b562578a7695a7417c0f94ad1895e10bc2084acf8f822b36826826895971414564ca4f07a92b1e28c8500958b186c836488b882e222a561c56b0a56140a560c0211d292aee30d83ea956f146c27f4ab3949e0f42558c80b07f52ab600a8548954f1b2c31c4aa58c4a0aac551c24704552a8682689be953f06b43ef4a93808e2992543c77d100529f6840844e94f71d941334a79805610b48a94a77884e104253ac623085610424c3c233130d29c6150826694df00ac3e84a658c4629921f9c49d07e51ee63dc83a094db15ac2294a6b892e41da534c29b0431299e823826694cb10ac2094a63a152099a530c277130529761e186110c15296e0ac8a59804e01f252ad06f089d29460d28032949f1fec0004a4586824382521c01b21a128f62b5845094670a6c1334a1b88420fe24fbc241040d27b624f9075089d277e32d8241061608ac116838b078104ae0a5801502561e5c2a449cf802a1d8a4e6c08303960fb24e5c569023127262d683710da126fe1a08268937318a4155823f045526d600a90d0934b033404e49a184ee265a4cfc2f10df9222e4458410932f08e44c3c01703e5260e3ab8001209a423c4b9c26903ee20ee1a0883a92e302744b3c77b0fbd246e159822a923308bc116829704621f6c1334917819a004c3ab87790139244e18c82ee9217099c484c231052e08aa47cc3c3215d23b60ac811491d7187c01883ee91af09ec23c86749117125c227487181064192437c41708de0faa430c753209e0fe242ec42d109f00ec03c484588f2113a41ec6c10d9219ca41dc2f105d920e624f83fa905b191c41640eb878603aa06ac1df01a917763a085dc906b163c8a2482ba2d2456a3fcc06322991fb6043890880bb0cec02e47098e861c220cfc1df033d06760ef819c8e0b1d0c38240dd83c6037206cc1e301b1055e0f0815682a707840a9415583c20552394c7410e511b363a286cc8fd31fe43f447b990721ee23b1c7ed0ec51ea63f687a88efb1fb43be47758fda1dd23d3c82b0f4d1e4e41587928ef720ac3bd481d90ba20723f2c85d0fc91e9642787a48f23213c3c8483190c221123bcc8610ef11dce4388772905f21bc41e45df9076177a416c8350bbd1fd641885de8fe720bc2ef45c1905a17021d0c7f507411d3e3f983a080031d3c00047638ec600023a9c753000107763a680630e8e1af20e2c1dd0389071e0ee81c681b7078c06d41c983ba072239dc7470e75221e3a5913c8ed31d243b4476f83d61dba383c1eb0e0d0b260f482c886f700c41bd452d878614b2439c36122cd136e1e184da820300b4080406d83c601b2434c7451815196e014865a90cf0f0c5c84857808a460a403c3c322b91fde2af91648fc313b48b047d1878644ea076c1eb01d9039e0f580e687d70f0c1f540e983d603a20d5c1e7035511a61e3846883b307940ec41d583ca0752373c74d0dcd1b963a686e487d30f0c1f443ef87860fba27fc3c909fd13f61e484fc87cf0f0c1f34413878a104a207c3c5081d10461e284108a030f2428045038792140a232c3c708c911b61e3846c82cb07a40b2415f83d2057a0b0c1e902c1119e1e3846688d70f1c23547118e961c420ebc1e503ad1ce63a387388e6f1d1c39b47358e8e1cd2398c7490e6116c61e185b08b2b07a42ca47c990ce1f423e2c3a10bbe45243fb47af87421fe43fb478b839603023c1c627098a134e0208414899b072c861444b8106112a160c4d30bca133215dc2bb074e0b023add04f0f7d1a5e017800e820b010c082463799020fe2319d07308a515263ad8000879f46541fb439d804a0f4a1abc0630c150a0620e83ce84030f1c0d7c60f0c1506b64158782816b009c8504081877a0ee4100825680c702d411880630142020430386050bfe1d343a587490bf2179c1de83b9076606b414086250c56088c10e82210c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x31ae39886fe98c70b6405b80e898bf171c39b45d18ba20e3a62dc3890e6d315e35e86c705b6457a5f6c5c317d9314e27880ec989f1b2c3394c4b88ea29541ea4c498b561b42623c5a70da1310e21183d0987f155c2a247a98f52206a542c047150930ee0668058986f13cc3734c33805209041b34c2f807e18a4159822e9857301402c4c298b460a321b3c20b06ce0832611c2430c4a082c001822c983b011c20a4c1b90be09042ff822c89271394267448f892617b424749f7805227da605c5d10e7130163ba88029803107c1e84bfd814601525a4c62b169120fe0a5805a8c7720fc31d4bf98b8a172c2814bf784962e1a5f8c4f705ce03a25f6c55907712f5625084529757120c214828c96bb0cbc58d4b51871a04ec2e781d896370b741b0826496170ff42654b0383d607a401c802916052c160c88b7486af07940f483569607090403b4b01805a079c0f49114955308c420b807e953b00bc08a496b83ce07a408a494183d607940f4896b114602944a04a9b951213a437384c905820b9c2e980be951313a435782db0dcd20fe405883e950b18ac2084a578c0a17fc34a868f09de1b9a524c557142f172c14649df80060044827877320860fe402d82170a560524187814493ab11cc22749b3870e17240c081d4931b156c38841318aae04c24b3c5410a3e058246fc621035d1f8e1b3912c8507166487e87e3033e0d1414148b58b9a0e3a3f7c0c70186173c09d838d010607521c7c38f0e6d1e2e2428b5c8e971d2c048809911bd1d2e4c6809311691d2617380ec8e7b09ec573896704cd1c6630982088cb30dac39845fd8c421b4c360448b8b42169c28043cd8b3a168c28043c18a32046c08a8337221d01860308b0a877b01844ef43b980c21cf21d9c06109150a560308a16851b01842fe426580c20f02099c46f092e11a2069c3b91459018e0b589b280c304cc38c8659078e018406980630e961d241de83b31a160f3467f908d0f161bdc8be860b18460bc42828c790cc200846878cb5051a09dc0fb87c30f82435482683d504ca11bc3f784610529271e01288ff91fe0f4a4dec4b908d921963cb812690b726f450f816916010efe1df8b0287570eac4c7483384f641fa3fcc97713d605b44f2474d89f61602333c0a5014629ea14ac74d0e920a545478a9d0cce2a6a14ac26d0e9a1d245a882948f1701848284659996a1c6432c8cf108a2206c3b281330f1609a232cccf10ff21962411c34504d518ce2b786328ff311cc1e647d3882e0fda3d6c9d5149204844a6478b81a62f523a3c9870d8b005c82f45f984ee2b4a2f7c0830f150ee658a8169138d018603083b8875705ac4f342958e9a1d243d6406180c2186c1d5406181a6187403085f90bde12443a380d307660ef414a87490d8a2a423a3c06101a617e42f784910e26216a336c843102117d684781f48773018467843ab8cb20ef41dc83b3075611cc23c8bba8bcf00941e84321852e125c866423d808e08b20d8d04f07ed02f6418867280c333fc32c832100c1020611981ee80c31f4c040813300c21a74365861d0c36183c6548cbf18e21fe41354061810204cc1d583b30696034c3a383bd00c219a40ee8a88810306c41d983ab06420d2c04084550266034c3a68749077a0ecc58d8b030cda0774542408181020eac1d98321069602f43e9869903620ef425c8cb5057a3004150823c8103140c04085f50bce15123fcc02521a50c86300832107c11f4e0d8860106420f8404085f50bce0ecc1d587f906961f4c25b82ed0a8a2fc23e9c3bd0766034c14883ab0696179c0ea8c2b18ae32c443281b50fa627923fcc1b11a1e12fc60043e1810e15f423543218bf217bc06981b108aa14041f08494859b1c5450a41dd8c3a0a320d8c6010c060ecc1d587ed0696186c09983ab0c02077406985f90bde0ef416681b1057a021424a8468859b18040ee8d0e8363208c55440818c36180404080d30bf217bc24a8469010a06c2040c321059a02021dfc66b0cd22c12190c4ff0dea140c2be83b307560d2c17642cd8c021d342fc804517da010c5d587f88103186c16682f10a7214ac24b86010c06034c031874d0e8e17e42fa83b30756183c37a861d08821404231857d001e0d2c00882ef06322eac04086bf19be0c8436281f70f7e413c1fd42cd87660eac17682eb069604ec04383be83631804301806307660eac3f6885717ee0d2c17682ef17e20c6409c861b0c1e0ef41d5860103ba0af42fc85f50882020452b807f059a20cc0d84bf78c020eac1d986030fda0d2c17782ed027a2fc637a84fe97db17d42f383b907660eac01f803d063a1514281857d231d2f9624f8bdfa192113a5d7c04708251b163628bdf18c609ec5d74bdf84ee41f242fc02910bd02e605c85de8cb3342c069c65901a52f6e11a821486af0c6409f40d386ae034a5ecc031001d2f461e887fb0fad1a4e0128692979b0f245c14bc9892e0e525e2c4cf08212f068638840976f0c3c17882ea976719743054a7b94f6113a5d5c0630e9a1d1c1de83ab05720adc25f86bc974f06d405743bf878e17bc1d9857d030e0efc28041f183e20f425d2c23121052e8611a8216973b0a9410a4b998076104a5cac03b1723009c0074b8d8c2a182a5bbd0b304d108f63a6874904792ad610182ec81a745f40694aaf80ce03b22edc5db0fe9) (ReplayFast.packedGroup 6 0x1afa0eec65d19bd06c625f90b8825f0eec1d482b70c520af2084c2d30d99033e0f281e70312042406783bb07620a446288c39175209ec0f588dd11ce07ac1d885f10e621c7447440cf821207940f381891872077462881eb03d21acc89d8c45025e001400480850d722ea45ee8b7904f611ec05180a500f230f41338417019e1f640d88c40825f11bc1d885f1075211ac23386610e62302c61c8c5103d6079c1d883bb17520a44048827b025e264c38a89948d7302145d480cd17b91ace0f281e7031204246288c390d6617ec2f886b909220ec41dd829103ca079c0c48109187207745d489e5119a09a44c587df011643424f2cc391752079c4c9808b13d6279457c49eb83ce264c0458c3917ba028c57c48cd83ca079c0c4810918a230e44668bdd0e3a43bc4f2c08503d6079414b80c5017e12fc01f8c55053a30d2466c10903ca079c0c48c3903ba314405182670fae210c38e86749107094410546b987620eec1488a8f15020ec42f887310e3a2a4235bd089089d1ace13d8ba88d6312841508a7a83bb07942f483a913f2077439c82cd859a1c7438b8a2e859b0b3450641dd83ca079c0c4810918a227e4466866907620eec35886b3141a22044f289ef0e2a077450a46b383ca0ec41dd871d0e2e220c4f589f5145e077635c86b303b91ac60f281e70312042462889f9119a19a40f583b107761adc38e87171106232c4f58a2f037a1ac451046b783ca079c0c4810918a227e4466866903d60ec41dd8a0d1102230c4f28715037a285450386b18d6e1ac40eec1dd0c1527e60f285f107621cc45168725142506f614b81eb03ca125c0de48cd821207940f3818903d60ec42fd85f107761cc451586e5146228b450988cd0e4628dc8b286ab144606f44fc4a3183ca17a41d48a31141a1c5439b8a14946317a40f283a90e3a1c5c39b8a2e9457283c514871d1461288e0f286ab07b2288a0dec0c503791e6e02080be837b029c5ee41b9903e21ac38241538f3e1e348ae406d8372138c16987c5074206540cc806f227e01b40da815283730b4c0de81bb03720e84037913f1455154e0f28a0d03ce0e048b44377a27e01bc2a99160864f07940f38376859f0c9c167804d07421e6c037915a86ef0ddc8b4d14d06f145962fd83bb0d5a1b928b0c04f09c245760ab915b832203723cdc04d059e1e6c0ab51518d321ce28a6c5e907521cda084c5e907521cdc08449b183d6079446182d3141d24ee0f281e7142205ac4d8406383ca079c031492583ca079c0f4892502d624ea515c06d0322054a4e2c9c502d228aa8a4c1690b3228b28a3c1e503ce07a44a18169125d04260f281e706f217c41d88731228a44f4084514583ca079c391871701a544f60f281e70e2a018e0318a12a2772ea423c8c509cef20341fb40f9804603e41ea4293852639da63ac34705d9078e13a81f283bf440463a409b83be078c04d46a585421a92896c01d004a11f2895c5a122dd447e09d85cf03a91496290852505194456242846aa207462c5f68b08a203104c2738414a1f742ac13450f3836a049a876c36f05aa0a2a874c46b09ca11b2873c02b07d1437e2ce8490a1bb0ebc1d3818106951aa635484e90dcd2e662168b989803006460050d789424392867c005231142fe2be8502a1770bb419682ee8a9b178c2f284150a9a103a5aec383041e2d744074633893a18cc8204a4989ca0f342818a490a0142e6330846c86f70f0c1bd50b38f16171423550af8082030284dc61b07dd089613f8224a1270c14407509183d607941dd83a9018a030401f82b8a11b04fc0a180450a79421e01e80c0a0fb17ec2f88a5d0c16183424a506f83d6079486f5049a092333a836cb8b084233ca833c5f703d617ec0f4807700fe00ac220505783d60794829c04109720302828cbf30afa2f72825c41700f141262be8c40a08f43740f94e7d876e0ec41dd83a915fe15f45d4476783ca07a43b347ab860a1bfa0cec19d038a1ecc3d54e27876e0ec41dd83a915fd07c601281f08f371e6c3f84d0f8b7e0e040e34d0b845a17dc2f4862b0a8934263fd908f07a603dc0fa4d0583d607a4118804d00fe2db247fc0f501e623fa681c0a3173d34063b9875299ff0ba409f4cfb884610745c24c63866208b23a6c4eb18c50cd619a832d04590d461818350818f166c2e1874c818b031400480c699f30d1c1324cf58106072c266818519e316843684ced886e00ec2084ce980ee01f427a876e8527389c0da8e7c851f0a3c1d7829299bf18345904cdb893e1faa669c3b5075a0cb4666c20d040e18641484cc980fa01dc2ac84f50519331625290988a8f1ab439c45438a8e178c2a14cc3865e0b5c10d825c8e0b0cac38241d3998a0bbc0e9838703ae14dc6614cc5871a2d440eb8cc38b92140a65fc605196b08bc11682eb05de0e1416b833506020992658c55f0aae104a2c3c62b008e161c2c285c50a6a1052656c5e10bda133a143c289050e0992654c65f1705328604284b908d1327620a88b50d85326661b8af10dcd32563748af122bd32463158047150a10542ac844695130b6c5448c371509246e01f86291235323e31286549913198425f8468990b1dc402c431b80860c6c1174c7d848200a401c86130c4a2bb4106885f045a0e2c196806098f320241fb4c75888e104a639c59f0e6131c600181ff0455)) (q (ReplayFast.packedGroup 6 0xe3488f42cf808a1d9a166c08520ad0b1e3158c1c850b188c67642838c562eba10ecb0318f906e627b874883430e2462f41998b5a1da20cbc01908460f4a0cac33b02c1064e27580e882df0dbc0b6c5a50e61055e1e2913882ab1874185820882a710742f3410989ce2aea06bc4a5054a0e5206ac62900860aac11740d385aa0ada067c2e50c7a1aa2036c6cf15e62162031c1e503ce1ae48b4806d0e4603543a1806d0d72033c33281eb03ca076c0f389250aaa0cac069816b0b1e230c8a683790b6a035c02784e102a6042440f839b059621e439487f90d0a018a06bc06d03ca079c35c80d302d645341bc85b503d6230c2c780d5124a15543a181db01ae13740dc40d780da1ae4069816b03ca280c0f380cf0c2a22048a683790b6a163c06a8925065615543a186650bee17ec1dd8a0501ae05541e581090cee1a0c03185dd0c5e110488486e6821307940f588c303b6283c4d884e3021105560f281e70d72033c03680d302d645341bc81eb1186163c06a8925065615541db83b107760ea40aa8a0907ae44f434587f9011e2eea0aac0f502ae143441b879881af07945028a0303d6230c2aa87430bee17ec024804d0096275c55980d702aa111c43183d7106e282407a850c81a71ae4036856d00da1ae40f281e712f607ac4598925019e45341bc83810b6e035419585550e86076c069815510d621b440f87af09ba138c4d489af0d0e1a0c1a641558aaa1c12069c1e703d622cc35c806d124a034c02789a7009a26140f2897b019e0b4c16582c7135e262c4cc864d0cf20552069c1e503ce1ae4067914d06f201b44bd85b703d622cc06a8925065615543a1866503b605b40b789af01a60e6c165898b0d0e1a144d485db00c5034e0f381db124a07ac45981e512f616dc0b789af01a6137441689a882df0b4c27180d282db1ae42b6806c82ab079c03686b902d621fc06783b70776012412f825d0c32087430540d381a6177c3c680da81af07940f588c303b618bc32680d682a7013c270810982a6177a06bc79f141d035603686b901aa05ac0f2816d1422079c8a680d7227a0de206ac06d0d72162406a40d9803e2b2206ac1e503ce24ec0b7898081a706d40dd8c1102a901b60f3806d135a1ae40f2914d0e420de2036c6b900da034c06c832701a903660f581e50d7201b40b488cb019e1d143a08993145a1a0c50f809116c1034e0f581e50d7201b40b488cb0bd20ea416382d313ea264c2a381eb03ca1ae4036816911960b4c4c980cf03ce0b2c3fc8685059a034a06ac1e50d7201b40b4914703ce03542a78555144a23748a683790dd6451206ac1e50d7201b40b4914703ce0354195832311ba28048a683790dda451206ac1eb03ca1ae4036816911960d3c8a380cf0cca17dc0ed81e70bf61d3c8ac83a10fca207432390fd227e0ddc50c80d5059e036408487c52292165c0ca859310b6055c512868300920f5c4c984470c5e0e5a084c6b900da05a40f289db143207ac46580cf0cca17ec1dd85d502121b344c9864d0dce064c06982cd0d561ab43dd8a20832707ac0f286b900da05a4465834f228e033c33281e70d0a1a0c3fc8a1f011e0a140d0847d225a23fa084c0a103ca1ae403681690bd2079c2fd83a90d32129c51084d107fa289c2dc873906f103660ed806d069e456406a874f0c8e1e240f581e50d7205a446580cf0cca17a40f383a901b2023c04887f910b61a2c34380d3132604248a882cc81ab07ac0f286b900da05a4465834f019e19940f384dd09c6216c4c986830d0e034c3fc808f050501b635c80cf03d607940ed81e70bf60eec0f48889141a25a4482819301aa065c46e87430aaa18548a68379070201b458883550c5e1b9c32e8199160e1aa4305419983b61ae40f28a0d03d624140f48969032e23743a1855501aa064c0f380cf229a0de41c0806d162216fc33284d7014a06641658a830d0a034c2cc881f16b506663a787c50f12066406c43558e8619942ee8709162a21b434287af05962a0a0cbc6b90aa603540c981eb120a07a44b481e5141a033c33281db03ce45341bc873f11d22c44169806d0f5e17642a7887b161e1ca43758b1481ab064c0f5890503d225a40f28a0d0d72033c33281db03ce0e7c195832311ba2b848a683790b7e1bb437780d3161e16642a780f50e52035443c808f0122207c541885b09c61a1c58841938d72033c1cc839b06b2065c1aa819306ba2a0c5708b150d0a2c444ca81eb120a138c0f48969234a153c2aa8b0f0dde23724caca83019e19f457081eb120a07a44b48889076e0eec024804d009e294c57d81f90c86097a2edc72909ba176a1cbc2d309c60e5a416c68322791e7e271882d10d1035e0f281e70d7226542c4816b229a0de42da873f03d6230c2c7892503b607a437586ed022e28244fe854f01ea0c8c06b45898d72265449281eb03ca076c0f381e9116625ec8a685b706f21cfc89e86eb0dda045c4d589a30b12153c19180f701af142c414883717461e7c3fa80d702ad265635c81e503ce45343918378932707940f389c302d228a2474c5f7076e1c440f5890503d225a4325864914a601fc0268b9a91cf19745c648dd8d72237458940d38d7207940f380d28f1f425c3c7800091bb07940f389c4919b07940f4800302811c563108a5c8d7307940f3818918b11ace32e86d30c42) (q (ReplayFast.packedGroup 6 0xbb22a9c0230ee208cc2a9805aa25b13fc001861b220503f60a5801501f9447e0b2813e8cef181433b846aa22f155c3cc51158b36155c2e1828ca207440c8a949cb93961bf2885c47508a10cb619683330df1440e1f78bed0a0143f62e2828c9853454c1f5855718512bc62178af10ca13f4e7e982a51f2943d631181aea1df09d44c2480f861a203a859cc730dfd042e0858c489e13021c7844081883e02024b4c62712d115d60438574877b18741de4a21802a28824d6c01f1359317e3158c5e962300e45884b0f807e2c3a4e2c01f1389135e32f84d690bb00ac42e46ad8c461ab22eec6230bb90d5e0218356a10b07a40f381151811420e1e38041169941de21983b8a0bf02bc2b5834103660632039c0470c562c3c48d807320b70b9464a50578c2a055a829c401032d411e24a8466a01712dc8c54b95878a2e5262fc04718bd3a061288e77805208322ecc085097201042ec4c5f850a10dc125802718bd32e61e38cb889a712e4269484ba29e212c1fb4b43a09e410c1fb8b43042934be23d8d2e8fcb0bc43f24e6b836a0a944d24d2f8d9602f23b5c20d041e08c4136876b042934267ad865f1ea933b62778cec99f3195c676c2e50dc9337e00f876299a7197c33086e4993b0c3c5ce4c7da10a1d4a62fc22b0e9a01ea3a7c5cd0e6915d632f857480e713143c18c2f056601cc20885590e9e111a62ac6d30ca931462b590a2968708c45a14c45853639aa5fcc6ff0df21aac5fc496992d21b4c5874c3384da1a42611c261213930761308a68983711d46f14c118486082a192c29d0649302e0da81768aeb12ac25a828d090e15d42354c0588ea09d44124bf98ac214a25d7cb590df92eae11a8a96973b06d4096c12d0a912d7618781428bb310442ec841496b706d4514ca290a912d0600f90d0933f45bc08b47038e06267a096c79702592c465818b108bb30b3425c85d9194120fe0118423046e065c602883e96730d1457c4b158ade11420b7c6fd02de1be2589c23121252c466198a950482217c116820d05aa0e2c19a82648e731314142438987121ce2587c4c5056615b46174b078dfe1bdc19c898c8e1319843844afb894229521dec85f152a0b541de4af9a1a640fa579c23514612b9600f8dce95a700645694ae184f6375a569c42315652b4614b830f16912aee87a8672952329244c94a8f84ee099a543c41713312a0e211814b0472461a52ac2a10f01283e30a8a0e94a7205456c4a4f94aa179a524c473111528de150826a946309845ce4a2f898612c41464a2d8f86222e86a8ce51116179a4f7c27f004611ec0c889ef07a926168688984817b02f41ea4a2b84ee0a8457c49698f0613141598c2f123601cc4b487ee80e71e0c26282b3185e246c3f78073082128a63d28176944b0e2c15b4a2388da288c23441a98352045a511c455150a2fb41634a218842052c11b805a943f08dc10a4a1988f2416c59c8450942f127c8724a15870e0752509c23515a5284624f907692f7186c4bd49fd8c2a18744fe4a0f8c1e3fba506c60f1eb12826012801f1b99281e3b1880d1989281600f841d1565280e4e28dc8940309ec04f49fd8c1e3e224fcc27b04d127d630e860f1f0127be543809e93d7007413a905c93cb185430d90068ba7174c0ea49db84fe41724ebc47b04fe027a4e3c23503c5271600e801b1d11270e11a904717b526c66e3801f1ea126be1718192935b11ec3ce49ab9f3e09fc6ec49a980423aba4d3cf0b00423a024d2d10b07ed268e01280231d0921fe00b887e933311bc559499580463a424c9c2770f861f7c485c90b2105262e3ef8268930b1f7c519484d854212944264981894a1faa4bdc60f0c2a402a4b4c2e31209259e120891a927718042ff8c56924b08c403b4905845608bc197825e8d2701e403b841704621a4a47fc41f07ed06560ca807a91d317842f684c891bb086c465c15d00ed22ce3b1841f1ced02f605e87fe91130d145974881883a1f9a43fd05f134121ee16c826490f3005c0108d3690db00842108239107d21ae24b87ea90c70a7457c485ba2be1b0242cca4f032d0e461c881d48cd7107484787fb105e420c0a9866b0c71159e188822e82bb05740b0856700f520b62ab8528903b17145a747f9846a08cc69747ed866e157488747e5846207d23ddc8430ce51ebe2f985448f5717fc297879f996213fa3ccc46d21d2285a3b4c49d079d1d9e19881608e9f12bc36a856c8e9307a40f381128e8b14bc21982828e83200c1ea473b857a08aa394cbf909951c2625b846d220611a2382c31905d51b361a2903e8d730d0417646ad808a10cc29984128d57166c2d1846a8d5310741fc4685900a0fe233cc53109fd19de524846c8c7b0f5464083fa8bfb166c14645df8ad6140a2eec03b086e104a2edc41f0466271a2eccbed08d9175688791110aba10322dcc113222e046a2dac4171565166614e8b408b2f0e0c67c45898aba259a1dec039077915b63138c9c8aa7009468445478c3a2d72286c42717550426272810883c700740f144dd865e334a26bc4852165129e00989a488fb197c88a439f8c3a1eaa12dc61b005e149c8a9425984b60ed412c439b810a414a1ccc65d0bf904c62e18130872f00e460d43798c26308a1bbc27b04cd0d763118ae486ab189c568434d87921fb202ec1e900b90c9e1c4873a8617) (ReplayFast.packedGroup 6 0x328c657911d193e2f9c5da91ab054a267447980cd01222dfc4318be50052412a025c5e90bf61604264909107760ea415c826d03d6079c02589f3110a33646498bfb179e127c14d8d04910b27cc1dd83a9057207ac0f391ab110a2f8c5cf829d1a0b267404888f2910b0eec1d482b903d6079c0f491d504ce26744b088f30fb20244827904317622ef43e9c2150fa63412025c5e90bf613246658c8719d62fbc25282a5110a012a4f9d1c317d61ac466c486387760ea415c85e90bf613241db81eb076207a46518caf223a327c5f391ab238a0a945f2803712c223cc0278b7e809707ac0f281e703d2332c6438bef094a0a944c2899d12c223cc4f98a6701e2012c08f8c15171202d461345818b021e6e2f483b10be20ea443145818b020f1467d83b10776475c8ec879aa3af16041e28cfb07620eec8eb8c9323b3189c5c151d799f62c042c0826d07620eec14890af195e307c5e7801b130942be1e2862715952e0e1488acb8cba2e0a520c1eb03ca1314857479b83d607941dd83a905722fec041879a90c70d2c2c280628b0333ec8ee886301060ea48eb85e9076217c41d482cf0b022b2a431c26d148233ec58091d910c547761368a4119f62c048ec83bb07521a6415c81eb03ca02fc431cbe717c62f5c14e82670fb2410c3ef81eb03d226d4431917b16e2004449251d9807601045b88be717c62f5c00a8862a13b33ec1d883bb17060a42520d1d923aa09b40f281e9008a0b3c09f830f14820bb41a091dd213a322a8eec7cb209a098c65951db8bd217c42bf4a41861e475467d826d03d607a410181f900ee290413387d90fbe410c67282e9213a018c643856b17a947661d48cfb23af0edc18e9112a3ab0edc1d883bb07524752088c2cf0bee17c458091bd0222424a203c1e503d2100c2038140948317a42fd86990142133c1dd83a905720edc1d88ca316fe447425082a51481475615082a5223929060f581e912c223cc0268a40a35712742508beaa10f15fc0c34cfb87620eec1454ba5804a07ac0f48ab30002105c8478ba500fd2fe625283fa8b6b16d403f4bcd83d60794843468b8bf617c42464689847208dc62e467f8bd217ec311862109a107f61e581e503ce0ec42fd85f1075212340fe845508b2018c254c187069507f60fe83b107760a4434586890cfe17c42fd83cb091a0a2c254800504062c041e583b107522fe41a6834b156912a61e383b10752003c254845d15970d2c031422384d22f9a0fec1fd07760ec4148868b0d1219fc11149f1878e2e0a3c2c1eb03ca27c2294cc8316fa1e145f1422387760ec414582910796088c56580030bee17c40fc8749179a14a41cf4bcd979a190437c4acb8006424a111c00307760ec414582910796424c00185f7076e17c41dd825d03f2088c3a48bcd0e2246aa0fec5f10bf60f2c24683c707620eec148868b0d1219fc145846f19f6473c8ea8acb03d607a48eb81fd00fd475e01d85f70bf611045c1863f0ded47561d883bb05221a2414580290d160edc0f581e900f201dc0fc8251110e1be28e9c54509fd2d361e38b4ca3a312fc15c51cf8046007c5d14cfb87760ec4580828a99a333ec5c7841f19a11e16252841f0f0947362fd85e909a20f2c2fb844303d6079466c8b9717f6107c4f8c9f10f0a23bc05488c48f0b07ac0f28784a39717a40f581e50bf600fc05f80c1056613228e4c56b0682018a8e3c0bf018a010426451c5a38a33645f586b1193d47161db81e507620eec1d481e9238632bc88e8be7184a128415289ed12c204844f951c3a3862fec5f1829d093a29ea8e1c49f0d6229ec14d8c928d2707ac0f480370d253a063098e80969b00d45a64b37966e45828e0c2f705d546fe2e58540a2ab0bbc02183a7070a058c89d815922a946f6182861d0df946ee20e9196a37311d4838438d870e0e328dbd19f02c11d363a6807ea36b171c28151b38a0614042ab85cb0a8946c6001821f040d46be04280c8a35b1c444c6856109fd08b611682d7045d469e12282a9170d15b602382ab04560b942b651a586ca468e639917d0e61468635f84c10e6d467e2ae856309fd467617180ec83fb07e40fe86fe9107184c4414cd78aae16941464821806e04fa3f4c4e5091a123c2d4868e89530f1c66b42a789520a9c3f48820a3370cc418e519985b21b0a8cac5ff0c0a1a328c9c2dd051521ee1c5887aa32313c4246518f85be0a2a8c6c17b001d462e1c1831ca313187c1054771860a1dc21b6c2dd06d92c463158b10a30f0d8c895410f85d2140c280810f0312062c0418b50a30b0da4368518386d2311a8bec5170a0104d609a800ea2d70cc48b54ae986622ba265ac607001632d28bdc29d04290c6e158831a95772aec1335179850e21ca8bbc6230c1545be1188a96a2d7157457440fd82562ab4187879105d60bc407e40e581ca094c21f807ea2d33c342b78f76a2cb0c5418c81d4a2c3010c09f4fb9862a089a78ecf1d0ade3ee288bc6ab222d2d2e27486af169545762ce84550b09456e2ce8584a2a30c148a851598622010c8a382eaa2a31874104514d808a1c22882c2ef220a0bb28a4c4970f15201e4038582a28f0c4c19b813e8a87150c2a08559082145160c2838d871a0bba89fc2fd05d9174e05f85d3018544f627b86e68b5b16b48b7513b80860c64113513980060c1417587718a8e)))) (q (q (ReplayFast.packedGroup 6 0x79c2f881e9030606141a083f3119a050c850830f136e127c866829b16fa2ec44428ab7091926de641806f80de438247bcbbd170a0a6c3c2c0cd11ed0fce167852b1422320c87087df19ca084e22887d31779060e2f483a903ca1cdc2fd82cf0e520f241ab856b03ce17c40f480050012060c0a0813f05da14ac27d830f05e20454109848d07e6241c3c28581110a28445c243f38ad617dc0f585fb03d2105c221844100ee094432682310d861a1c22988131022413c84783f318ce32dc492c02503e9084e2fd85f101d6426c20b856b0bee07ac2fd81e908de437c22888131036413c4db8445124a410c827821307f2320a4dbc417087a07741f98c13139e2e12483c1eb03d227ca3a5c1eb03ce1d2c4db8907011e2a2a1f9cb1317de0fcc5fd4b438c26304258cca1118292c4e34383f4953b079c0f4851d15392afe24f883920e61132296c4850a592a861f1850094f7189452e4a53853632923acc7590159288600b906293ff12745ef47d188561f424dac087030926760f581e900ee01e4118841703dd261600285e903ca079c2f882cf210e1e6a4bcc5e903d607942fd84cb0d6a02fa471cc0d00361d8a442c1eb03ca1f4c06687bc8fa707ac0f287d3110a238c04c88bf01522362471c1eb03ca079c45880a9115922160f281e70126029404889768fa71dac048899c8ed707ac0f388e3013222da2c0c3b707620eec1d48b6d177a107c5dd400d8bd207940f385f1001a0f24843400b97121604665400799f6001c58181eb03ca079c005803f0ed61e6c0418b19017e03040c2818700620a5c24b83410ad633bc866845316fe294c64d476b801617a40f281e70be21e6c2bf821f8106061a005ccfb000e17dc2f483b10bf60eec1ab821f078a002c2a082c7099e1dac14841fb97de2e2448b8bbe8017001c10f862b008e0f1467d83b107760ea4005822b17060af2025c3b707620eec1d48c15219a303a005c007043e18ac02383c519f62c0c2f485fb03f6090c007804b00161404267851b1921087e67e85f7000e0d5c2f485450bf6132c67d85030fa6087a0fccb8902963052025ccfb03f2012c176421f8792001c67d9093060a0bb4175821f0096003a3e9c3c9160617dc1d885fb07760ea4001803108860a443b582bd15da034c3c28bfe81a7034c6688cb68ed718a456545818b02338a357c2430c4a08a22c0c5f70bd217ec1f88421099611143c24007800e33f2069ccd1197a10845c0400781a6001c00480050f362c645ff40d3800e00242c0826d03ca07a405086af027e0504187852b19661dac0698c83142220e42b588091542018a3b5c0d3190d1abe2c085e90752001c2fb8545220a140c0c180888d0f0d3c66591ab19b10d3e24f84a519d50c8e09087ea81a728cc037d04514d1012e0c1879a801700341d883bb1705001e2c085f70bd207ac0f281e9009601bc003803d07da2f3435a86bb02820c8c29e4007992e1e6c2c08007193e33ec13681e503ce2c046098185068209a43ef90d100362ef2003c06f01a6012c67d83b10776001c001800b006a0d3c3cd8687184a2dfc5808c0d002a1d4c3b98a21194e0774148468783ca079c0c283410ad633ec13681eb04d21f643ef904319ca114c24b80c5052e2c4c10a43738de646521a7c1e503ce098e0c3879a800f1604037804b19f609b40f581e5017e030414b86bb0d5e125c35a834f00c60d0484e8603000e0f2465282630ed61f640fc904f1686419c83683f6869f476c191c3c921390a6614b8bc881a701bc2c08cfb03d6079466580d3052e031405f8497006a2e2414c8b0118290a6600a87e70fd6107c2958ce1156e32ea069c06f190e328c67d906b0fb21f7c821821504622c0460a81eb03d226d48688b89002200d403b409783ca07a4827904307f608642958b5c80df01bc5f78687190e0a6c136826700de2fbc3438c870536160466585e90bf6132c1d480d3009633ec1d883bb0fb2413c8218a69042a08c404b8b89046e338c1cc829081e3014c0288896812f07ac0f281e9005201fc03b8417006e0fe46138123024a24e2037c6870b0217a42fd84cb0752034c67d806f17fd022e1a0818480df09b40f581e503ce01bc24f8c8314660a6c3ef8ce501162304458809708a215ac0b581871881025e1368bbd012e2612045c29b093e07940f381e9105602944bc898501e22c04609406f84da22144ce87d320fe29ec2278667069e0dcc14d829910262054641904f00de022c3ab406f83ca07a441583f716ce07ac0f281db03d2105c02784e116fa037403f806f03f20e8419189fe8fa726740f481e5105609b40488bb1177a28cc14d87d9209e410c3e9499d83ca079c4ce80a312fd221613681eb03ca079c1d883bb11e6232445b829b1906221423782911762186423a8097157e31fa442c1e503ce41fc1a08169030a30d2343c5810bd217ec26583a901a6012c67d8ca3193e2f9c4428c9f093e079c0f588b703ca0ec41dd8291176a186434387bd08ea025c64d8abf80620fac20b87e68d0f17a41d48686910b221424f85e903ca079c1d883bb0752028c4bf8291176a02443438a1c910b127c44249f3806e01e2442c1eb11e6079c4ce85e907620eec1d48291176a024455f86878d0e218e39b86c28097160467d826d0bd20edc0f581e7076217ec1dd83a903d2132415c90910096) (ReplayFast.packedGroup 6 0x7941dd83a906ae002c040803d010a0fb48e880c08103002c1ab83b107520224167857d06960bbc187816902e6020401b813d028502061ab800b01120b3c2be83a907620d2c177830f02d205cc075856b01ea41445f3834501022dc44ce8011004e060c5eb408181022f5c00a8183a1b22e7a040cb01153a2f840408be881eb02240b980eb06ae002c167857d07520ec41a582ef061e05a41dd82b7078e060c14c800f08ba118c109829b14d21f2c82680f511760252109cb7f176a004c10942998afa0ea41d8834b05de0c3c008821383d607940f490d110c21fac3e68219042e29a405480a716fe014c448418382e603ac044835700160b3c2be83a907620d2c177830f02d2267400881eb03d22a5c554886082e703ac044835700160b3c2be83a907620d2c177830f02d20bb417883bb056e0f1c2b58be318f630d41a2817309f604f40c18b7d042642840148c5d13d62ec2109c1eb03d2001422e846300ee2ec4897809483070d140c19085002a43645d84183868a00440c18205a1a6208a0c1c01103d607940c188c301521faa0c1c011014e1faa0b9c1eb03ca2aac50580a3120503ae1ab800b01120794167857d07520ec41a582ef061e05a4176856b03d214ac27f81410a0a00dc0a180ea82d3327c8248beb068a26da0a1c57d07520ec41a582ed09fe1bcc28282f10bd21cdc1dd82b702862dfc61c8169153a2ed460680130f1d05a627f850505e2326c2ed830518c1050e2be83a907620d2c177830f05da0bc42b5814320a22dc41a2816917ae1e845cf416996022a745f085db17d1050e2be829b14d21f2c82690e101ea07ac1a28b79019a23ec38b88fc81eb208c73e40eb98f630d41a28bb105e21e841838c0881130d5c64581e903ca02242958141006e00240a1830f06ae0eec1d482b7194a2fcc5c5829b14d21f2c82680eb01ea09aa075c1e503ce29140c2408986ae322c65980eb01110446066827511b103d61db81eb03ca079c1d883bb07522fcc57f8afd053603344588169118103ae0f281e9000604fc1878011183a2fca044c5f70bd207940f48089061e4232044c3bb07520d5c15b808917e6002c1d883bb0522197c14583570bee17a41db81e503d203ac07a81410a7a27c42038623120e1c4412e811081eb197c1368009006e11a43c5846f03fa2ee448b8b8081d707a42fb85e903ca423400583c706ae125c231800f2142011409e8c8b01d60e5414d8cb281d707ac47b8c9e817722e44728099122102560f581e503ce1f4c3de809514e6023c4cd40958146029c50e408983d217dc2f481e5211a0eec1d48357056e002c0f58cb3192e2ffc5e9829b011200dc09e87851735022653487cd05360f1c0f3800f08ba118c86887d314ce02544cd400b8bd217c4005857e80a315ac2288453092e1f4a005c35703ca17ec2f881e9059e01446658c87001600f40a0813f0a5613ec1878173000a26745df8b890026218420b841f01d632ea005c1e506ae0b3c0288ccb190e328c1e4800703d617ec1dd83a903d21ca415b8bef0536022429580bb027e0c3c53483950f9a1f1c3e5834f1016423c82683f9082e002c483802900fe31a411881e3177d002e5f7800b03ba339c1bb8bbe8177001c1e482cf00a217ec39483bb07520d5c15b8c8719462fbc14d808909f614ac665856b03d6079c0f48003006e25ac5c48bbf1632033444b88b101ea23d2044cbef199607ac0f285fb03d2050401b8b8900162efc066888511e6437c0ee834e80a30b3c00383570ad60edc0f581e5076217ec1dd83a903d2022464f911d01761ca415b8be7093e060c2268abf102614ac8279043028605041fb830f006e085c5bf805100a6227a0c1c7d3176902ee1d483b707620d5c1dd911d059e327c0f285fb0be207a401e8141027e14ac27d830f02e600144b5899d176a30345bf801b10c2105c20f80eb1935022616780bb177a02ec044803d059e0f241ab856b03d607941dd83a903060fb4060800f052e0ae424b89790d76114c866860b10360d043b282ed04ce081413a8c66830702242f485f10106161205dc0bb03ca07a4044803d027e0c3c0a084fb0a560b3c1e483570ad607ac0b98005133a060c53580c4830717ec2f883bb07520a5c15c82190f9a1f2c4058ce5209a0fe4228841701d61604069837708ea07746604173807a07ac0f283ed0532030205dc357176207941ab82cf19062d9c0f48089007a050427d80a1079215ac08e81db07760ea40c182b9017605cc5e640bb852e125c05d89790d76114c866800f0c16206c1a0876505da099c102827518b9060e1ab8b6703ca00f4050811d03d6076c05f8173800a020c84281731869022616781e5000e0d5c2b585fb07760ea40f48729056e02240c18c83142214ac0a0803716fa2ec40098a1683070b3c2b5829b0306084c23bc8131036410c238c765039329a487590e0830715ac24f8453012e204a044c183059e0f242b5811d03b62fac5b18bdd03922fa45cf808908ea05cc2288bd710222c0405a87fb17c22dc420f85e687e71414480434380461d8a0e4c2cf17d62f745b1811d03b62a745eb8b9f02e715ac0c8801b0ec61d5c2a4881b0f461e442288453214605cc23b847109360d041a181c905da1ecc17887f3212e153c07d418387760ea41ab82b7000e2ffc0f285fb059e1ca41e483570ad6)) (q (ReplayFast.packedGroup 6 0x14400685db052e199c006801f00a2034c5ff849b0129034e33f8661096e050c14d80d3192d03d666782631881034e028800d003e198425b849b0cce0f1c86887df04d209d463b85f70bf62c0c221874b01ea034a0a1c667078e003400f80510936050c5f585f70bf62fd4220841d0e9519fe3338d0d05422ffa333c00d003e01442fb81eb03ca17ec04282cd0bb60a5c06280bf092e12fc01f80350886199c14e8b9711663362333cc8316fa107c3a583f704da2b322edc01f21c500360288197001a2e7c2ed90e3010a07ac0f28297018a02fc25f803f179e0a745d845db86422ef40f581e50f362efc04181110ad6438c14b80c5017e125c01a84530b024322190c1eb03ca0b34020879b177e020c08880c1017e15ac1904197804600945d18b01175900363b18051101a065c006449b84da2cba0cbd0d10fbe09ac1508bcf0cc243845d8862904d20f1c0cb8bcb04ee43dc5d641978cbe065c24d8bcf0a7b0a84871449b892e0f1c0ee8bc7096e42645de4197872a1194234856b010e2d6c5d4400d903602843cd800d177e065c228845308e6176a1f9c0270229065e5df8803103617a40f581e503ce17ec0f4856b030e2f0c00280090a022cd42828bcb07a6105c03c8b6d0b02065c5e3862303ba2f12167c1eb03ca07a405480a7112101461a082ed00a20b3c1828bac859f0d04031840705da0b3c131856b00a20fcc00f849b2112442a24dc34105da0c1463443f3860a3192028c34100c615ac203849b000a0024167826305320fcc00382ef05da0f242fb81eb0bf60eec1d481e90a7a2ee45f48cbb003a09d4333845108a6014423c8497093e289410d82bd198232dc542807703ba111a333c2f1215a204229ec263079215ac012853d177e2e7c178876320ba206c13b84530bb72f2c24f84a10c2a2ef45e7854f8cba442229ec02508c709d44c143f383ce07a464d8bb5194611d4228881110361fec4718b01022a0fcc63042cf8682101c031849b0bd217c4177830f05da0bc42b58395076e0ec41dd83a90b0a14f40428463059e30e45da8be7003e1d8c5ce84a9100614ac0c884ff181e1414580854f20ba026448042cf86820bb41a282f117522f74167830518610b3e00f83b1077607b413a828b03ee02543e08297059d126e1a082ed060e126a2dbd0ab1465153e63083451861126e1a081e503ce061424d853d987a0d1464d449b868207940f38185239e31641a0840703ca079c0c285e90be2018c2c282ed05e215ac1a28395076e0ec41dd83a9181e2ed40c8849b059a2f9c254c1b5162d126e00585f70bd2151427f85050f1d101e03185e903ca079c2f88583136a15fa1d5c27504cd0e560058c2c86af125c35b434f868243ea167d04d04cd098e0f281e704c50a660f281e705310a8e2be81108533020c0c242638afa087e04381868427105c1bd41bd876e07ac1dd81e904ba095c01d802900f106761e290f48307147427f416b9a0201620b4c51f09fd05466368b01182d03ae001915281031f3c10c400b810203ac1ab8bb1000a002c03181e503d2002409f82e90e922e8c0b48151177905a61d483b107760edc0408183226200840f281e9001204fc18781410a5600144ce8b6d04662a5a0a8c2cf178502060b4800b01021e6c088c1e503ce087a04bc01d012d02060c1800b00c60d04131808116e22f845f38013012f09d4597408184c6060c0b48007001604741db81eb03ca076c0f383b107760ea40f48357056e09540408b69223a2dfc6308233019a23544578893117a2344467858f06b205ac2db82c5054606740e281510f7102061dd8183076e098c1ab825507520adc10981bd02d2001c0058063068207ac0f4811118ba2dec04b829b019a319c468889700a6020421588ee822307ac0f281e704ea09a43ef87d70ef6423c0888b7d053623644f189890122199a088c2750bd207ac0f285fb03d2033408884a7132e22fc44a88cf01520a6c237876b191a014c265842b0e95098e0de8183076e07ac1dd81e9006e00ac4838077087a0d5c12b4213837a060c0b4800703d60eec1d48ca317de31a41ab8275003a0adc643829b0222270c5c48ce3005610f448341bd830605a4003800b00c60d040f585fb0be20eec1d4848d06ae0adc0de8213012a125c1a782631946321c5c4829918d1098e23a8262869f07ac64d8c7f1702319414cc29b0221098e1dd83b704aa07ac1318c5d16f6318414d80cd11e1098e1db81eb07620eec1d48263223a2dfc11980cd11a5098e13a907e84270eec1db82550be217ec246800716e22f845f18be717de2fa413a823308ea28ea0dec3bb07520d5c15b85f10bf605a42468183000e002c031834103d607940f3821317c22f9c5f78be904ea301423a869311c229cc1d5907f000a061c0de421383d207940b4803702820eec1d48357056e17c42fd848d000e17a404a84cb07fa2614483418386ae05a4003800b00c607940f48183104200a41749132830705a400581e503ce098c0b480070016018c1db81e5077607a40028009027e0ba410782070c26097204bc49f0536438404b87d882e702043448c8c82d3002c03183b1075203ac043834a828719fc0d7404f947e2344027894a827b0edc1d883bb01ea097466640f58cfe46a2075c00b0113018c0f283a903ce0ec42544081846608dc637400b83d6) (q (ReplayFast.packedGroup 6 0xd0402980b880970d4c14c834100a6012c05ccccb01a6327a025c063001a2adc1a9808303d6079402080bf052e030424b81110532290419383410142003454e83c3001604c41fe8409000e012c8c080f301720c845da40f3801a0d4c0b383cb03d607940f381e9114222ac44d8891111e164c2a58d0f0f6a20dc28440b986a6059c0f281db03d203cc0cd808f126e25744ab89530e7e16fc687854b09c202e2079c35302ce00341e181e503b6079c2fd85f103d224cc48e892b124e1e1439f85bf1a1e152c270849107ca1ecc3f9860b0b2219ec49840638bd217c42bf8063072a002c2fb85e903d607940f381e90a8224544b78a271382047c57782e9032e2b8c00380f31532023c5d1435380a600341d883a918b22f4c3ab87a319fa2a74610834b1966018c1a28c5084fb00ac5a64123824609f2179c8f90019048e091839482e705cc5c78b7b046a2df213ec39503ca07a43d6412384fa0494091893484fb0e540f281e9129e047c4ec41bd801a185c30f8053194e2ed463d8c61037a284a0fec00900f1071e02990e4838312741ba41bf890a197c34641bd84ea09fc6554197801a00bc3a440f98bd207ac0f285fb238d03de60a84a1183d014e0298bd31602006c610405380a600740108ba307520edc1d883bb001a2a7457f4053802200341db81e707620eec1d481e92262006c89b8c06801b03dc07c8623076e18ac1dd85f70e22014c1d4800b063a0bac345800d198e07f431385f10bf6125452b86f3237a0bc41318cb3178627ac63640f981f2065c66340f981f20034663846f03d607a440981bd0b6a08c4029800d0d1607940f38087030e115407b862121221894409826319162fcc5298c7c837b03dc31283a900a60eec006868b03ca079c043818708aa188484882bd1026331c1318407068232cc2fb85fb0886473457c852881ef17c42fd800d092a1a2c07b83c7171903e6345805304c6059c663800d08de2acc679841d01e903de345800d0bf617c4055c65f0929014e34583c7001a071c2c0865f00a6188c83e405381ee1a2c0e382cd198e03e45e38bf5003e1c5c0c88c1900a61ef4013841704f9014e663839501ee1a2c0e382cd01f22fd45e3801f0eae441c0da85f703d607942fd81e9088e2e3c06688c5112202ac0298497117a2a140de40f981ee1a2c00681c7059a331c2378ad301f2105c0df827d16da2dc400f8717160a071c07c8417037e070413ec1eb03d2213a0e0ccc7001a11bc5698b6d003e2b24282896a837f03dc663800d08de2b4c34581c7059a079c0f48011037e2db45b88ac90e2e14140c88b75005a045c5bd82f113d62dfa0dfc01101f2105c1ca80f7038e07ac0f4807f005208c40de8a850506125c29581bf0f022b445ce41bf801a1a2c22a81c7059a331c2378b9f17c206fc3e190d5120214142808bf2837f078c5f340f9801a331c2378197156503de663868b001a2ea400f8395038e0b345ee8b6508de07ac0f281db03ce07a43b190d110061f0c3e78b790076221403f8079046200a40138c311806179c48081f5174a152c283835305e603dc07c827d123a223c0e081bf09c21f12442ccc7001a2ea400f8a868f9f071c663800d08de2b4c62686230d16160432f83c720f9160600685fb0be2125207dc14b155a1e4407d41c799ba003462c8cc703fa07ac0f487cf10261d8c86888030f8616040e38883110a105c03f823118ee078c6594885998e003423785e718ed220e0148882838f31643e78813198e071c3de4581998e00343e7881308de22142c08ab2910b331c00687cf102643443e18763100611bc00585f70bd20edc1d883bb075222140149131120214148e98e26910b204c0068cc703fa11bc1db81eb03ce0ec41dd83a903d2220c89885e71202105c282807f00f208c408a803503ea2e8c5cf80f90e2d204e0068cc703fa0044012801f00322eb44418b6c8f9f003466381fd0f9e009400f91cf02022eb23e7c00d198e11bc3b188030f3a2acc66387570f4600342378cd115921414679868b001a0e54280856b08ba11548378bf518160d1465347bd998e2664006468b8d16003210fc1e503ce087a3dcc51f060e1bfa3d0d08908991e6e3a5878501221e3e04c88948f0b07ac0f381e90e962484049888e8e2f0e542a487a50e2d065e00f81968d272be414e8753068241ea04ac69301291d2e0f381e9125207ac0f48955011e2272394c341165d1c5e0da8171239212a2349c1eb03ca079c349897d011e231a349c1eb03ca079c04c809311591a261e490f68cff15bc845437f8ade2d6a006c00d19650d5e0428c88838f107c5cd40d383d607943b190e310360a5c2298497018902560f581e503ce279c4bb8091117d014605490e2801b331c028800d01a60254677879b000e007c23a8b2f038e0d5c2ed41c788ea059c00f81eb03ca125c0e38111018a15ac14b90cb2215071e8718b63072a07ac0f281db03d209d4138827917c22c045eb837f011e22740e388c686ff0e540f281db03ce07a44be8929038f0dfc2de81c7029a1ee22edc1eb03ce243c546808f137502560698007001a007c02885e90bf602842ed82970536025424b84cb099e189c33f84750d6d19fe00385f70bf6321c023822b0462199c6348b0315da2e24671844708461d2a333c275159e078a0a1c1e703d22484048895481a7) (ReplayFast.packedGroup 6 0xd41a0805303d607940498497018a0a5c04c8bbf01a62ed204cc0630682001c0f581e9012a1e6c1ca804b00a643443e6835301060fc48e581f9023e08640698c7a8127001c0f581e900b602543cd805300960c8c1ca409183ce176c3b5809301222642047c35300ae15ac02580630682020c1f891cb001a0f0c02985e903d607942fd80c1017e132414b86bb12f2297430590e30379018e14c835280af0d4c1518cfc8097012c02b852b001a2adc66740578a560d4c029800d072a07ac0f381e910ba03cc0028087000e03e414182c7092e015c090805b012a11bc1eb81150f4207e202dc0532112018a02bc52b01f20b1c24b8283082e0d4c0798087000e07a400681eb10ba014c0f3805b111e22543b1875310361dcc0318057013211345c4405b8bd217ec1a98083010e0b1c26784970506105c003800d001229940f481eb10ba014c1db83bb01ea08c412f808f16da018c02d87751035023e0f4800d03d621742fd85f1011e1e14857849081eb17a42fd83530106021c26784970c56001c004800503d200340f5885d078617c411591890d6a03d4088808f0f0a2e34248408f80a6024404787a103f504465b68bc704722eb207ac00700a6079c0f4891f01ea252207cc35301e6021c003800d0a560024532800503d207ac42e800b076e0eec1d4825d231205cc18e812281e714ac1ca8111024203cc089812f03d200340f5885d06a617a40f281e70bf60eec1d48007057203e42678151030e0614193813d076e0eec12e83a9057200348c48124825f03cc0f4800d03d6217402983b703ca079c1dd83a90c4e1e0c00382b7042609740a1918902e622f44e9897513a21d8c047881b173e029c03141138a560b3409782cd001a079c0f58395024207a442e852b06a607941dd83a9057e04f40cb8113030d065e1dd83b704ba079c1a981e5030e06141939093024b17ec1dd86e7076e09740f581e503ce0ec40b9828b024904f60f4800d03d621741a983b703ca079c1d885fb0776000c0188a65030e061412f817305161b9c1938125917a274c4f0897513ba071c4e840f3801a011c54980f320160b34315804703d200340f5885d07860eec1d482bd044503ce1638283008e17a42fd812501e6133a092c2c7001a2a4c31582f2822314ac2f485fb0222049409e84cf0c4e084c0cb82f386421ad41794321808e189c0f4800d03d621741e183bb04472f644824197800e0eec1d482b7032d084e00683c30bf617c4308842b14ca000c1f5819b83ba12420cbc1e9001a07ac42e83b703ce0eec12e8143231205cc48f88931292252c49a808f1a05050e006835303ca079c0018413030e0f7c27f91da827b001c0f4800d03d6217429583bb07520b1c15b813d09fe05440a1800307be103a0a8c62321f1050e00683b703d607940f383bb03d209748c48173123e224c4a4882b033504f60f281e706a6476c0c34125822214ac1a981e503ce04bc0928184826317fc1ff83ea825f00342fd83bb0752189c25b86610f161034163842b056e216a092c35304c6079c0f5811103d207941dd83a9057a04bc092891d111e248c0518bf2824b00341ca800b076e07ac1d481e902a2185c32f84850f16065c09281311132055c18e4131868200340f581e910ba0f0c1d883bb0262023c048814312ca0a2c174803102ae04f20cbc35304c607ac1db81e507620eec1d481e9112224f40488afe82a30c9c1dd83a9057a0d040f283b10bf607a41ec82910dca065c0a88945126e24e44a381c7811e1a745e741978bf60eec37281eb03d2229c44a88ab112e22a434e86691a0d05461d883bb05220ea415e805303d204c404789510eae028c82682228263014c5cf8bb50146438a097c00d03ce07ac0f283b1077607a423e88a5128624bc4b182910146066c4ad41138c22188c215840d08aa0faa088c1eb03ca010429583bb148202fc16683a9057203cc14140f58ec6023c40d806281e70d4c00683c30bd207940f385f12302061c2bf83df09fd018e2298bbe80970d4c0b3804b01ea0d4c0258263001a07ac1ca81e910ba0b345f980f31736018c066814b001a0e540f581e503ce0ec41dd81e9080e329460b8151005e044c580827505d20a2c46d811f117d03ce1a982631785018e1a98263059a2fcc066835304c6101c1a081e703d207ac447800d00a6329424d889504f6026467b84851139012e029800d078617a42fd804b00c6332c2658beb0ec6206c22984510d0e001c5de84790fa6335409780b880c7018c079800d153a3082079c00703d200340f5885d00c62a741ca80f317de07e46518111177e07a400681eb10ba2e241ca8a9d03f2014c00580cd114622543a9813104ea1dcc634821300ad04460f581e703d224bc452895b011e2efa079c00d00c643c41ca80530ec6206c079814b02560c3c00380530ec6206c1dd83a908a2114c237849702220adc0e381971a1a435c5ff41c783d6079c0f4892d114625644a0819b811e2e7a0cbc627001a002c2f485fb07760ea4098873708be1b0c363915f0c0210ac1f3411183d200340f5885d00160edc1dd8047058e342c53a813111d6097a079c1e9001a07ac42e83c316e2114422984a1172e2db43138479172602e630b8bb280970d4c031800d153a0e540f581e503d2020c02580b910ba01040fc80c1092e071a05cc3530532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1426022841083e311ec13f81f08a0f08d449241518afa054428140918a72024226dc573158d13665a9811489af1fb408a41518c0215f4043815089a3107431b89ac8847108c11c866b0d09024628180450121132e281815182a21402261c319169112a6172832f012503763c480dc850717cc2ad828309a1126e1d183af0579126601d8701085a2b7a088c045085629d453286ad0b9612ac088809509060f9a1c9c3930e6d117e28a8500888f1a34876869088130e9c39b440788ca119c300800507dd0ffe25b86610116189c28a850f00b60254004853520150c8613d81f70f861f04672904d10620c8422843e58ab202521f1c3830151001e003911287bf192444343d985ce46621dfc443098615321dec6010ded0eee19f8569221d0ee61c381d880bf017c88843b7a19e21c21d9c5a3076313b404a43a983c2155440f40db89c6036a1d0c3a907423f6c13f8dea87533dc46e5827b1ea50e8613b82751c110e56117822d066a0bbc1bec35f070a024a1acc62500860c6430780bb037a182a1a9c3ef09b624ea193c6d316dd02663c5861708fa026429643238a1e0252190c27b11ae1c74134414d8a360532179c4eb23390b3e00c801f1a290b3625282a50eb10b2e310860d18a90b1e74282371d1d0afe11a8d34854710bc04a429f895e025214cc02500423f5428e8ea8852b14d404a428d804a41520bac7df0f4e05d2143c2751bc509e67f084751fa1036e16980da836300bc28e81b084e317142a642678c560b1c88085c50129099600d81910951012e0a081470ac6012a131c03d03960502124c623008a215c06885390d5a17140fd91010ae60252111c5c90b9e140a10fc1590281085612282490125084e272843907d507ee27f881d0a0507e65d782ea83d7146c0d841e98fb609a20f3c437007601ea069c02d01a5079623983bf150106c60d884fe83b7431410a4007800e1dc20e3c007227106f60038cb48363001c881419f800e21ea0cbc007185105ce0038cd682a3001c88b414f800e1e620a6c0072259050e0038676827b001c88a4131800e45e2097c0072299049e0039076824b001c2ba4123800e0ef2090c0071445047e0038a2e8227001c3844111800e149207cc0070b2d03de003828681eb001c66440f3800e2fb2069c0070a8d02ee0038cbe8153001c58d40a7800e1432030c00700c1029600383b88147001c1d94099800e0a5204ac0070519024e00382648123001c2ff84150b8a440427f87ab0bf9022e23f808b011f0014234405b800e016c045846908da0f5c88a840c8113001c02d808b14ea054400480888117109c23f846907d6002456f4089a22a11b2031c007090a185c26d83e7000a000c2158429084e135c384847d051a167c346869505c230da02dc00507c611a202cc0850361015e39f837d0fe101563af904d094a0a8435282670d9230ca029c083039a2cfa025c33102c90036003802b085a14e420784130bfe04c48a980d1079a139428790fc800f00340f381e900aa001489b835300aa021c02b8cef00960d4c02a808317ce014c3b1881b001a17c400385fb010e124430b846f0786113c250849f195e153c64f404b80a60d4c02a80830ec6206c86887df000e012c23781e503ce1144227856b03120d04134826b04f209c45ff85b3001a0e540f581e503b6079c0f48499093e0a7c05480a7059e22b40a6814b029e163c3e28b6b10ba2d7a02bc00d0be2001c2fd835300aa021c2488617010611bc1e18053182a2f5c3b1881b089e127c07b854f18250156003805500a61d8c40d846f011215ac2288cee80ab0d4c0f281e701160034003848506a6098c02990d10fbe012c67b89f91949012e5e1800708de0d4c02981e503ce098c5df804b030e15ac845404b801a0d4c1318bbf000e11bc029800901062e7c3b1881b08a2113c2b58497093e12842808bbd179e0f5c584400b893e114a003c00d00ae001c5cf8bf300c62dc40158ac4800f012c02b800b000e2f0c5de8bb516c20d4c029800d072a17a40f581e503ce17ec0f48263153a132c5df8ba3093e016c86887630ad61f7c40d8189089e0d0487182690146227c45b8055029e0d6426c8834800f012c0058bbd176a2d8402b835302ce014c00683950bd207ac0f281db03ce17ec0f4805904c62a7400384cb177e2e8c24f8a1d13d2016c464897f0eae0b2c1ac858b220e067c057893f0b1a0a7c0a683a080b32f0c005c04b00ae0d4c005826319f901560298395024201463b1880d07e9002e00585f70bd217ec00384cb012a02440528545072a025402a812103d6079c05d404b81260fc4025856b03ca079c1a98189068207a400681eb10ba014c1ca805117862ed45b68a9d1746061c0a58aad00121d4c87187970ee60a5c150829b179e2ec43138b4904560c3c1188bfd024d014604983f1009615ac0f281e706a6003402b8051030e0014562405583d607a43a5878f0f0901461f8804b0ad6023c003809503ca079c1a98189068207a400681eb10ba014c1ca85e90bf632945c580cd00a2340404890e3099e0a5c14d86271916011c115823100aa01640a5841704b6305a049c1e9001a07ac42e8057173e2dc40318bf2811f087c1a9406386a600341ca81eb03d2098c54e800717ae052c3cd405783ca079c1a98083030e015c8ed80570ad6018c0068a9d011e) (ReplayFast.packedGroup 6 0x14bc20948d5953e02b22e9c2e30ba50cee19d8c6291a7126c482425f874a097a468c01b0a91233e13a8a12919b00746cc46c58d8a230a078c65719da1942027ccf90ca1013602780f111de01344af40f5919a03d472348cd9fa60a6c1508fac89af135c08d48c98ae202522b0c6f90dfe15845ac48c7802e08cc2a647f78db601d22f3c3ad07bd0f8e2e58b0a877f0ecc1eb87f700820efa133c59b1962099a1a8c02d0c260c0c593835105d60f8c1074109973210b408485e7082104260848a76918b11d45694281883a0a0459283f8918708e400b81f48643007419043ed807a0fb21dfc5e5077d21ee18b91548a47148c4e5476b883e21ea2b2c4b70ed50a0e2b28282847f0cbc11f4637894218da029c5e500a51ece30a87b284bb0e9412e41118c22044202fc52700bd099e02382669183007c62548bf8692451245ec66b235904c61c281308adb18a42b648bb807e25a234ec61d141903be077869c917313b45574145806e05122b1c03f0ac50b3e01282ce916f00a4588421f806e087a069c30d01a5018e32f8062837f185c0df400d80760032459c62715a922c62e2915c87c70cbc1f1485d898a2172457c36518e517c62ce85f08767157c1d948ad8c4a2fda18dc6290635216600c885891572a24415469787861a5a109c623042514fe29f813c9153156c04a489384fe261a3f8c89304ea09dc6cf46c78b961734363469d8042008c50140e781ce01e227bc5cb0b9a1af227ac4f70d3903d607a8e5c898f156427a809481eb0a7472840e98182131c3f840e7812a157407480e705c603d2453c2e7227922961d782b89147127c3f3450d804a14323f8c4b30129075e2e483870302075a1c4c5cd07110b1e1c28060857f0afc3f882c6914316742e18094913f1f4c6bc82351ab9129e13d84a6913b1e2444dc5790129226640d87651022423c13b8972912f170c2a285eb0b09068e18c80430106072c8ac81a305de0d24049856305520b8c05f41a383460d1c0c2489585f60c04049417d860e0bb40b4851f05a2045c0be91869127365c13d8e4091230214020811282eb0bd41a28174911f00a40034887861a4252442c9a315823d0a3bbc845002611e406688110eee2b9a43dcc01003230aa42ec041161112ee2f286610975216e40190b10ffa410c42bc217109f2edc492484b883a2a9a41ac2d70716086c15c40fb802a03ea415c0470c5608aa25ac57d010e119c25a84ab0a02140c1dc85570b4e025240fd17b208a427a109c42b0425015625280050cbe14b4242841700aa31e240ec71f0d4d204e0ac81fc872303041c880c2901f00140f5c61b03d51fce13f8479094d1fc611982391d311fb62328469010e160a0fec00503f912ee25d8c568fb70b9412b47d39a9e3d9411b8f42857f34f415f8d328fa33d0c7a4841d1e890da62d4867b0e61042e1b4810a8f9f010c18c83948a7f17942f9853e8f3b1e7464086a8889b41d422647c588fe02523b8c771164d1ef62b086ef16b20baa3dac003000a17142e480c88f671cb437b4395872a0baa3d6c15103610d3604385770bca17841a680ab08cd1e862bb85e50bc2132c281865f0b96411a193c621064d022e255808a8f37444c5ac91bc845f08b4117833506f91e6630881b082fb13ec0be81168f2f14e4022878f809613fa3c4c5030a021e1629a851501291dc618180a905d51dae330900b0c4e002420683b308d11d8630086fc8ebb00c43e847598bfe1bf222cc4ff0a6a140400487ab08b215c421380948ea3139c27a80c08e97107429486a88e9312b423442138c22104c20882130c22179a39fc413237e104239ec61b0a360f9c55091528e3b107c00c83f508a614ac2b58b1f07a50516298815b02891c5e0ac8820899b156427f44c1876e13341b186d0853f130414f4709860e0baa380c36705211b9e18385b985da0bac1a0806f861e01ba103c66b06061aec17682eb0b720e0c05483630bfe186411f820722ce08aa26bc4d702d11b960da875c8da70064012868b1ab11aee18187048d6b170c2c246ad894a212a34ec4f10d211a2e00880068d0b1a14343c023003e006468946858d0a34dc0098daa8d0b006c00a8d1a847f0c7411f809284bb0e9c18a825c8cef129452a466b86224702334c2f700c118de3b08bd4887b092c21e461f810a26f222cc009000a454c1f485ff08b210422fec5030bf713fc20a91010b8a166c65880948bef0d8c0be85ac8be3171427280948bd31cd42e385cd09f9179e2e581968bb7184401585dd14de1c0414285570b46172c10980948b630f148bb40a98706083c106832f015110f63128b8700720f0c21e802b0b6201ec27888750b6b02c45ab45b388ea293a2b1c2a9044d0e8e8db85630ece45c215bc3a3075e0ada289c47b04f619d219fc5130cf1096e2be847f0906021c28e850f012a04d40bcc5cf217d04d60c6818706c6312202fc61b0dfa1bfc1e1802f04b6046417682eb02360cfc1b285ad02f245d409a805e8b2f11ec600459189d602522c6c2d704aa0e9415b423d8c5608f22c5c02d101d16062428eea8aff033423c873c8aeb021423445698a6e02521f6c3ed05e603222aac03714b5110601b802702b211022a6c75103e9110603e807709ea11021dcc1870772062a2a3c6c10726063a294c52b16460f4a292c56b15b5143620f823314fd)) (q (ReplayFast.packedGroup 6 0x642008c4281d712dc31386610d82063c075839280b7016c044c089096e189c5a280f3001242e42bb84fb0ac9022625b86270cc202242f28127161200240b88468824f179425b86270cc2049a044c0890a01029e2bb88c8811315dc2b8849880b712dc330805b08d21194004900b0b861fb42cd808900c64022044c4b70cc2016c23284690012402c2e187ed0b3617b480484b70cc2119423480092016170c313841109ee02241a983930e6e1b041d386e880b7016c25b86270cc20ec4097900b081a45fc00484ed1dd642e404480a70b8e315a097c3b100b613dc25b86270cc204bc775808b011212ec62b85cd0c36065a097c3b108de12dc313866111221424097853b09da12ec0438fcf200e39646fe8f2d04f60d1413487df0fae1dec42184a7029235da1d8c05b096e189c33284870b0245fc29983b080b7016c22c84f3090a4022279c05b08b2047425b86270cc211a423280092016170c2a14459896e189c33084590822402c2ac853507fe11942b8812701290ffe24383fe88b3116433084b7001242e423485770ae2120424cc0950a5e13fa22cc4b70c4e19845a280f3001242e423486ab0aee0ffe240809481e712dc31386610822402c29a84fb0766119202dc4b70c4e198402d80f301160ffc00490b908d215dc2b880a7012a14bc20643ff87fe13dc25b86270822044c805845909760fba079c4b70c4e1984079846908ca00242bb85710822402c2ac8937024f13cc2a340f3896e189c33080f32016103400484ed217215dc093893881e712dc31386610a6a14bc0798b09001242e4450817189de151a079c53501e60ecc2804149850a315c1c9883c80b713dc25b86271122016c24c857b217200240438411201613b429584bb1e5a39647e784951bfa06d41a285ab0b4609ec13487d90fbe1e543d3812902e205240c881151d5d12ee3138089014e173425d457b893212dc3138661100e15ec804808b011224e662b83930e6e1b041d38af6900f12642ce86270b0617942e384bb0112125224cc05b096e1984448846908ca021c2b584991e5a39647e78dfd036a0d1413d911a893312dc330846508d2002480585c3010e13dc30d880680b712dc3308891200e39a470c805b08d2119424c8fe9010e15ac6c58f390026248202dc4b70cc2401c04586270112315c02d841120161734053405ba00e022425b86610116189c62b84f7001242e402d85c7014e27948a945818b023bf249bc095092a170c232437797a20dda499c933003a004c6a749339b92005c68d490b84661f4a31cc2370c71175619b85d4876314248bf853b076113de0028003022510ce219809481d712dc33084f70b8e402c00490b8811312dc2158611011203ac53a48dd94be1f5a044c661096e0222400c31111b918c613a90b10eca242a166c0cd0599180e18291bd22260bb4386918a8b6b183c02380bb154a0c4418a8093112a4494176455187aa20043ff82f1209a26fc17643dda16a20043e1850519ca094e51e850080db18c42a8806c833f088c50a40b1a2e6094a03dc07b0c36380a03dc5ff007201ec1158245046211b418a892d0cca24c444a82ed068237dc6eb827716ed01ee4968665126202c403d80251bad01ee49982ed06820a5c03d826b1bed01ee482803908da0c4410d86030162004443a87070b6a0c5449982ed00f6067c701407b8436180c00888750fb21e546dd80390e0e16d40a4830f06960d8c08d807b1b8643cc6cc851d1b3901ee03d8e02816324b433289311bee29846eb407b843600e4301802b10ea1c1c058807b0b69067e01582ed007211b410d83110c06062c8ba819f00f7046c1ee807a92670a5c49686651262180c178893310ea00446eb8df7125a09dc53181f6926700e4236821b0622241438383070b6b00143b3815d0be616d2498c03908da0c4448285ff12662a541208029126224dc18182fd033e057249bc9f7109f21cc1764207805a081a133c04704cd0fce11a884f174105660ac83f2859317fc01d8431082213ac03f807b22da0b22461c4e509190b2601382c886470b6403f42ff8aee15c419184fe83530bfc28c81a88eb7230c3ad8a1a8c7708e4210863b143524d611890609267180c014887492632a541208706925f14d428b809490af140430a860f05da22bc481474b846a009442b885b101a1d2a496c6151c451c1e004800500fa01dc05882d90e0d017e183805e925709142b14927916a249a494c6010bfe024c2b682ab045612a48d049278ba210520c5c2ff18e9043e28082ef05da062c087918290ef129443b8a3692472adc87884418a5615ac508433f867e1102490c34516b5247e66d8b251591247614b83aa922f09d485a883b04d1245601290d0922311d451681e2920f283c4fe897b004a118c48347b1853643443e68219061e1ec4177490f84620a5c4154857a18e42c442b49078c2a183c70e490580860c64236448b84ea09a20d5c48b035508be01f822e92070bac37d8333235923f601288fb8eae1d8c40a88f990062cd2236c5ff072902ae2d187e107ae02ac23648f789e2228247ac03d019123ce19b81c302c923c604180c88ba70e9c2e948ef842a2e1a475c29b18f9239625082a12199238e23c819100362802470c311012511ae874846b090e025246dc4a50fcd12f625e809484a7094c04948d98852) (q (ReplayFast.packedGroup 6 0x11c2d682a901c61fba0cecf3b1e6206747898f370eda22d679f86811e511db613080251e6e183479a83c90f9e07743f68f410a0a12741e78417083e353412588ad191e0a5c364876d08ea370a0cec19d1e751d360238a90833b098430782491d9e067402381a1017622a4295830f06223a0c8db812b1a9a092c45684370e9a0a122dac04706aa06743a281a1125e16d2454c2d10f72167c2c348a5808e3cc479f8a911e51227e04a842f0825224e01090d0912310741fb83cf1012141440a8a6d0a01219e30d810888ef11dc22947ab958620e23a3c2750e8d141e0b1834a89330d048344445a162141a130cf1f1e26111413043e990ce0fa2222cf3b0c360f0c79b851b03d61cf441e90f1156e29bc20b842b0ad614ac44b8d4d1b863cd411989df20f21efc7a0889311ce3cfa1afc0890a3a04245cc803b09321eac29a88a106bd0fa6017851d102e13fc44b85310a6e16142f683cd0b420fa4476844490cf022428e8817079a13fc29a85848e7b146c39e8ab707ce170c8ad4471885618440a6851b08e229d445883e681730f0c05c483d8a362adc87884b70d690426015803b021120b6854909e900f140427f86e98ad614ac83c46b38dd22ada130c2611e610c961cc85d10d6509867898f3b1e520f240128f371e3e0c9479e82350d023cfc4738f4104c245ea192cf371e3e0f2401286811e7e07744038f41061e0c92403c3c905de0d040ee8af91e811fb6280889709fd1a0613b8473004a1a023eec27f21691a0644c8b330aa1104e020868108250d3e13b82eb05de0bc41a747d385d60bc483047cb803a36fa3e2c66b01ee4542293c89505d9076e25282a503b50d8e017861b060e4464293811b06c64504433435d80520944142835d03ce02cc5f847b38c3a0c1488982ed0ac20e0c45787858e5a0d2a3b8c2430cd60c140e3915105da04c45764703805a1dc2357c41f073918ee18a88e08bdf18ec381875a872f2c1c2f78500844f090401c8397058e089a1bcc6af058e0de23aec505232d1d6601581ea8e930d841a546e98a6a14bc30d851b096e121c04a46aba0a62432340c5ad082119a608f840e8bf714e4022c0450bf60342304c51b0eb917be2cf858481530bac05482ec84bb0c1430e91130ac2097418c823f06ca0bb2198c2eb05da0e0c18e832f066229622f3c2a50d59175601188808b9b09d400e90fa832b065403c42478126091c18e45c989f620b22e3c5c311510f962e183e48b5b14bc08f45a3884242f450f45818c52239a25ac4310129057e8cf815e884f455c33443eb951e42a44d0437186e216b2045c4270956022c25a83ea897b0e14452834a82db0d940b640a38c36146c55b80a307cd060e01781830a3a028c1f443eb8c020faa256c43907cd10a625684bc811300bc28e818307d210b401784290a3a14d429c83e9084e0ff42018789012a1684044450f8a1e0a941508f988a1f392414e8e52896b000c00284690c0a10421f0c0870afa0f842338609096913362af84cc89fb15c422f404b808a012c2e480d08853143c21483e707d2000c3d544bb897632821ebc58109da0f5c214889b09f90ce62ce8711075a0ce4635459d8eb2196437b4583807a17ba2c0c59d0b4613f22bdc2e309e2019407645658186031401e8547871a075229dc61f097718142694175832205d2232d129160d101e2978535086612ec2328601080d12ee29784ab0f0a029c28044078a6a14bc21984650c0a101c21384bb14ed101e29a852f08661e14053840688cb022c05384648a6714cc70c82751f0514ce13d81211b9d14262178085014e02541e68466896b12e425a44f7810a01041c884c7082113ce2cf86f68977000c1f544b78c362c1c2cf90f0894f09dc0f44487884e454c1f38003090d1266213803b14f2439c2ff848789ca29da241d02b1ef209fc708447188561cf222ec7df0ef6416222cc39101da2cf41d38b0c8867120c3e24125810e053c32f8087024a11a2200c34510461f74605414f8cbe121c24088a1029d0fbe3b3917102c104f632f8063090a022c09e847d08ca00141fe852c8763170c2e5846486ef02143a4435f88be0252047c3e707de139c0474353967641cc8204201903623e20d0c62b09fe099c28141978c4644042198412831f431c2384171810e15f40a14127913e1f4c48582391f51045671580151a5103ae00d801d002634ca044c11b0baa045202dc3c70c4e1984305861d096e189c07590b9001210443308465082e11bc02d8089024e2aca075c0eb0c4e19841e390f68293193482d412f803e11ec1bb411385de0d7c17540eb81d6021c04480092016170c2c1859f0b3612dc313841108ba198408986150d1a1a5436b828b0bce1eca089c113011203ac04380092016170c2c185ed096e189c3308c57116a06841774127804a2b92090c27f04ee37ba075c0eb02271984313820081d7049c25b8661024202243138891078e04bc7de8e67206a03ac3ef8fe705362a3c4fa860a81d7016c04481130076362400c8661096e189c234846f21aa0f4420b840d0b8612dc313866101d613bc49c412f8cc2189c25b80890242044c01d812711220f1c0978d2d1b1635840b881490f96413487b8d53151e35ba0b8c29b1add05265ed90f71aa504be02d8661096e11a42378ad2824f12dc3308469078e03ac340854e81e7) (ReplayFast.packedGroup 6 0xc440d085350a5e104453a842f012a0f340b985b50a6a14bc2178095008e18ac1e481e50c1a126c1ef864f0a2e069c37f41e583ca3daa24dc49b0c9a1b8439d449b8c1a109432987e3232507961a2856f008e18ac22486630b62190c322822b052e126c15e82d510460d2c3ef81e519ca3e3c5ea8e4088cb01e422488b5094e18ac3e7846508920f24473883d0c56161c3a68e6f06fe3c022c3ce5b06fe3bb2253c079089211943158047072a0c5418881a10a6a14bc3e786eb150a133c65684eb0b0e14044be858900fe08c41228215112a0bb41a083650ac2129c48346eb834214bc3158047072a01e422488b508ca2d6429a87cf107a25f4218809502e6145c37b89070d02226440083748b4f1f8c14582d511dd05ce2cf81730a0111962da862b008e0e5418a8311034214d43e78449079211941fe854f899e32b424984e90b0e140430781af15e2195433186eb048e1f8c2124465889218ac0238395062a0c440d085350a5e0f24208842f012a0f3430781af22fa145c331859f0dfe0ef423283df034f08ac0308424811334c40958e2c80f301e47c68047034e29d404441fd89d20c54188897683133b5c6ac812b1d2102263158047072a0c5418881a116a214d4297852b0f9e10441428417085e02540d285730a0214142d3818906820d1c123822b052e09ac3ef90d507a63b4c6a780fd1d1101e63158047072a0c3c0d0852f0a561f3c4bc897f03fa01e43c484e5011225ea0fec1a107fa18ac0238395062a0c445a8830f0a6a14bc29587cf08920f244c4829f095e15cc5638501236e14142d3818907720d1c5aa81fd125222742a7874d0e5638724c4c1a107fa14bc3158047072a2d6418a831116a214d43e78cad099e13ac4be8987068e261410a82c8930f0bb488c9185236e07f40c24985862a0c4417483470dfa08542c4807e92fb0c3c295897c92ff25e4023862b072a0c3c0d0852f0a561f3c20882d912fb2ba40be897b9e063b1c0958d8e913b3bb46bc812b1d61200672d84a120191e2644e85730f110b663158047072a0c5418881a116a214d429787cf086202542b98ac70a02169c0c483b9068e03e400288ef05b220024bcc62b008e068429a852f034e1044204c42f0811069e3158047072a0c5418881a116a214d429787cf08920ff40d384e912ef183c647824712eb0c0463a41a7899e0254552857301f2024c0d38188808b14e4315804492e71124124496f86fe393222fc37f1c9506961e480950ae60694002896e878315cc22f41a5834a0f024b7c00f14a20ee22c6c5a707710cf6307833d0db210264b48094867b194432a833d0b1a095420486c292d714e4311804492d315cc8be437f868a0dfa243ca6514ea146c29a8487099d259644a82ea896312c453b44c1a2f62f04553410d821a13024b1c08312b50ede01080171a750436438810d076d227e3118535113d13061db85a70981117613a845d0755257e44a8093065a0baa2d9c72b166216ca4aec763103611d48858b311591256e1e190b692b31a4c81945b3a216204440d908f0eca16ca4abcfe113de37b24aac01d004236c246ec025003a37f2409c8dd075515565ca8285086e204c4d7855492a7308c7fc444f8942113a4a8c41f002e1d8c43088030a562c8c357444185a211040b4494f8042005c689494b893e1da24a4c61707cd251e30685b08267007c099494580260334210823702d5250e2528ab1039125066428804927f265450140a5886a029249ece3b003e365a40fcf6b0eab007c6eb46359ea6016c7ae43f781d6345400a8da4826710740998a04835b004c349408d894a0a6c40581ad07ee02b4046881f213e18d43ec87550d4904ce09987e692770a6c24c84a5035a2e9a49cc0211d4121e6012887889331f7c3e6829d093240fa49bc297018524be0ee901283931f343ef81c8921743443e68217061e0bac47fc2f1144123e6015809891db08d447548e1806a2e42467c82d05e21662416c01d04ea20b40fb46f5804a00746f446b98dea1ae2464c01d21c91f4e2798f3a8b67007413a897289e73cdc0c987d3116a3c4c2798f1f0c5618a479a8f41093a20f4798841d0b66370a3e9c4f3107a3cc445a8f13046a00943e9830f175522d62798f3c915314ac55b476d803a233a395c02504ea11d42a844f39e76064c27986211e6e1db47a08f311b860d7e24e835e8d6b1ee41689119115e1ee416881690e561ad22a9c41f11fe154c40246e985a21ba40b444f38bfe146c39e90f1156e10e431f84f307c9228e28d88068edb188c79a4387870e0d2a1afc8c10a0a201a130c4171145067630d81b08327064c0ce82611e76146c3b64193833a3cec03ec4710d6501e6023839511b20f0c015835f085a003c3b38a8500f201f417180b30325229601f82a91545214612588ad086e0a143078b4b0ca90526023885d161e052448d46a38d961a8a0a9c1530ffe205459d47ef893a1da63f58ac321c91c4e5618452833b3cec0ce82611e6e3c4c7988f3d0e2622d479a841d004a3cd41e48f370b021db47a085050ed11db63e787ec8e273cdc78982610eda2292351c4730942292442388510cde1c4c351476d9e62098479b87cf03423b3c29585350a5e18543b683971d06141428b80fd012a35342188a85092e23046e1476d915216b6183851f10ad038e29a852f012a)))) (q (q (ReplayFast.packedGroup 6 0x36aa164c02500463a1a14ac93d004a23320ebc1d71a4a006c69f41d7802600546da4079859201e4108836d052a001c182802903ae0bb214ac2951c660a542d380790592178c2c38031806207aa2c3c61904220db408e800722260c14014830f05da0d041c1831d22e60cb419991510dfa09b433e85050b62434410887cd0fbe0864134858701e9178e03c8211059204742e4d113060a18741768383063a0eb42dad1a30659169e03c821105920474107c3c50c4e2b2c107459d8f66034214ac2950592167403c41d781a2075c3cb459da2260c1418785b912a5137679e86cb1e7d0db63818303164e00b404882eb0706137418e42958c4e17ec1e282c9159601e4108820f852a444c182861d0ac24694176420d841a0db410742a38c4e0a8c35945879caa38a441f8d2685b325746d142c9859201e416c83559cea1a4c72b42c985b2391431382c90d660b641e288e71ce623f472f42c985b20f1431388e705920a8e31182a285b301e42c3835505b113ae7748ed711da3c0a249d00f12ba387a1aac3c50c4e239c35984eb06aa3dac2498f9086ab23b41aa458780f2161c16cc7b105b23fe22c3c3c50c46239c15187b109d73f5447d8ff6896f12dc88c870902fa0d248cd4493831e08021f7c4b706f70b440fe818b18e50d5681e8ff30d02403a16cc2a50c990a8e238814d11b2161a14fc47314f9065e2f585e30a5e065a03cc35506f618ac02381a1072a14bc18a831116b201e4182879b02460bb4575825d0f8a05b203cc37b0c5617ec1aa86b3053e011c224859d05b201e415185c885b30684297862b0bf60f5c1f78047072a2d6418a85350c2a169c16c83970a2e02542188a85092613ac274842500fe1cb410a42d98342011c315839516a20c4429a852f0bf625a416c8095150a13ac4c28986854716741bd862b06aa1acc14f84490cc6055c15184f30a7e0b2673985b51cbd0a8e023862b072a0c440d085350a5e17ec4b482d9012a2a1416484eb048a0a8a2cec37b0c560a7c2fd859d1c663c1c3218ee88b3b0dec315835507ae0a7c0238395061e06842958089008e18ac1ca830f034214ac2ce86430c1119363b186458942206c429881d17a9190e15090d70e4a438a304cd7502563aa21f5c2a107d5174e6c9812b1d9117267198ef11dae3c1c3518f048b6b395c3408e448b3b36540958eca8adb081c1818b270e9227da26fc3af11a50a7e1bd8355078a18ac4738047072a06842978b5906220c54493829f075e0c0464a82ed06ca158437d86010a2e137a14fc0472346024c49486f70ada145c14f458d81260aac477458791661e222c0c311062a26e407c913f0125113e24483e687af147c0b4852f0b5a1c241838bae809714e427f80d1169e0fa4006804a86f70f5c2af8e4f0ec6206c1bd8f4f1f46118c6f3437b86f63eba1ebc55f06aa1acc7d7437b8c4e1124018851b158a0dec237840307ae113c78e84508a9f23ec7e043558a9e1dc42c042958c46071c30185170a2217f41aa82948b03153c2af86091f5d157e4ae8de686bb0f1401d802906ba003a2a7c62f00f114fe02381a1072a14ac64e44f984ee1f0c3ef81f312122a3a26fc29f0d790976121825c83cb17840f244cf803e275a25bc5ad0d6912be315874c865f186c39e4247865e091a253c5ff0b3901b626f806c809714e4025449b8a3612da055c4ed0155121e16b85d2864311e4190447f8d7621ea0b9c5e102e511ae37a89b0884f109c176408f88fe023a08ac6870229119630c893088bf197c23543bf8abe0efa141c5e3050509c62e1827087531d0c1d441498c560522206c0251329102e31288508813166c2e44405879216021fec3c9001d0f8e332892c84cf18ac13342cf859e24ca1e0c4fb0a7d0cf627383e283fb16b43dc408b88fe022a02ac61700a9036623a80d8834f14bc44f41958c22188c0a68486826b15bc872407980f23fcc03c8fa30b6a112409a88b51cae06842958623008e0e541878b9d0892092477441358c46011c1ca81a10a6a11241248135034214d43a28408826b2a140fe84ce80fb189c473407980f23f0c03c8f4f089201e409a88b50892092431183c9067a07740ca868100fa069a19ec44904923b844b78afb1c9d069e76d837f1c8d065622f8ede826b01e409a8497032a140c0d2c56b21c9065603c8135089209241e4852b0a5e14d420583fd034a077414f84af0ae60f040f28501158e001428283ef16aa06540d341a580f204d41fe85350892092431184cf195a124c27584e90792183c0d786510caa198c38681a504aa0a8e15182ef05d60d2444a42a396a203e44c341a5874e0b7418e84250dda0baa09ac3c9050a0a8c09a81dd067a10ac0d2433d8a6a14bc14286230679069629a852f0a561124124842f080a02540d285730a0214140d3c1a70d021cac6f14135826a053453a4135854614d429782850892092431183c90c1e06bc4b48663012a1b7c217865115ba195438683bb001209540be83a705c6076488284f9068211bc09a856b104a114413a88151a2e2b646ed42a38c4613fc281840d0abe15e42b982a283cb15cc2c68500834f3b6c6ae80fd1d2901e6224862b008e1f3c0d083950a560c3c03c88b508ca069c76a8b9d1c7d069e0d385b503420ff43158047072a0c5418885350f9e11241e4854e834f18ac0238395062a) (ReplayFast.packedGroup 6 0x188c02083950622091c04982a91055038e03780410c560e5418a8311034225a4071835581f2149a08ac62b004a045219dc0410552121c415408b886e0a142ee862300de01041ca824b115a317c2ca808a83f311d439582750a0a0f7427f82f10c2a14bc0fc414f80de010431581a1072a469c0a783150bda05cc44a85171205034600f80d081e703cc48641798022003a092c17902490bce17980be82af01bc02081970c46055c3c48470864f0e641c98326867301bc02081970c4612e42698add0a6a1422191c01f12b9065600f91b882f325a403781710afa0f840a7841322461402092c1790249053e0378041029d05e6302806f0082021425c861f08d215dc1c884f1014e14bc207843508b1049603780850972176426986010a6a13dc2b88517024a119a0a7c14f0bf9055e02084b0829f14d4297806f096a104a092c5a9160d045623a8911121e1172068c4752102442a045c0b700fd022659488e280f33f946ba8ff3118a37da037c06f00f20224068808a81130224092807900de001c2e480050cbe13743d984ca81130224037862b008e06841ca81570a560c3c37585551d9e3a0c0958d4c811301bc0b38089011725ac2ce408980f2045402d8e7500f2016c08a8089067201bc1b6808b0d7643443ef8ff9068a19f2044c11500f2022c02d806f0c56011c0d083950a560c3c37585550d0a053c0448e30829f2e74783411580de053c1b6817900f2022c19c81151cae1a4c727417980de053c03c817909ba17220bcc06f029e0db403c808b02f20ce432187431dca35040ca8ed882f301e402d814f05761cd40bc81b506720c8c037836d00f2022c2f18fa314623fcc11b8d748673223c03743238542100438f89fa829f01bc315804703420e54295830f0dd615540a780891c65053e03780790c56155404586eb0d0a14fc774814f0fbe36ec5218e7a814b103c2bb80a481a315f4068412580f242fc03c8151010e05c41f0857d00de14bc29a8125077216ac04a84ab09da10442808003229608320abc15700f10a8e19d910e80f301e4732806f00620a8c03780791fca0c142dc42a380f23eec151862700de01e402390030bf60e5477d8581062a3cdc2b6853f05ff008c75f42a380f23eec037862b008e048e1ca83150cd61a24091866304ba1f120cac237146101be037808b00de065403781d98c361acc28d8ab7093614bc29a8403012a113c19c408b8116101c17f8502832b0a8c0ca414f868a28da037c06f1c8a053c37d806f052a016c1aa414f80de1bec0a781571c9d053e0378e570df6393c71b862b008e06843e78345072a14ac29785351c660c3c0ec84dd059e102c04a80a7029d0766037862b0f9e011c1ca83150622068429a8e5f0df6016c73881d90a02141442c8d311b4618c4333880304620e7441584170b120c8c15e41d980de39c431587cf1c66011c1ca8311061e0684297852b0df6016c2b884fb014e12ac5428431222234c426f80890d8a0bc44cf414f958e0222037c6fb00de053c0ec83b30afa0f84280846f0a0a3d7c7b583d521aa07221d9c6fb00de053c0ec805b07e20a6c78884570c690a6e3498f5e83b301bc40f417983a60e340bc857d01a207620a7c06f1e9e1bec037881f02ae18ac3e78ed70a7e3c4a037c6fb00de13741d981d300b61cd431185fb029e084415d842f05363c1c7678ee91e0a0d142cc827705e243ea14dc05b09d60a6c10286931e8113ae7948ff9036a0a944fd87210e3e2d6a26ec65f128d10be012873a829f1bec03783b3029e10ba1d9c6230bf6016c2be83e1010e05440ab85010a0614bc29a812507720ecc078914b021e1c341758349063910be02d874d03421d1429a82cf012a029c8be42cf895610bc542414f804a005c010801d0ca6346c62f8daa80df1cf401286fb09ba053c037857d01a213aa037c6fb0e7a13740a7802503a60b3c47684eb1e7a43041a2806e859f1bec39e84dd029e009402d874f059d053e08e87b90afa0f8404381510a02140c3de852f0a6a053c1dc819922961be23dcc0250f720a6c47682051e791ee6012805b1ff21d3e5798ff289bb1cf401284dd0df61d3c012857d07c2021c280850308de1414297814f1f463f1c13b85508e9f016c3a6cfa31e3e1d0c7e447358e9e46d439a47498afa021c265473d89ba1cec7ea8faf11da403a26ec6fb00b618ac3e7873d004a137429f8f071dd21d0e150820489bb055c315805b078a3d0479487430542137479f8277157611ec6e147438cbe2e3239ec1570c561f3c7988ef10a7e1cee00e8e028e4b298481846fb80f23dfc03c825f1fca118c70a4457853608120abc15107c215f40d081570a0214d422b83b315091bd600f8dc4859f3b9c87f85fa84bf28246fd801d1ec108b6116823d04be2d1a03cc079002207ac03c8011000e0b3a375c70306da011c23282068aab119445b42cf80f20b3c07784490dd61bd42aa84b68deb0f5c07746eb80f20b3c0778c5f07ad1aee34386ba8d4739fc0118f1485930b2435146df85d6462c17646bb9d6600546bd46b59ed200646ab43f79b4e004c69a40eb87ee03ac4a746a392723d4233eca3721c23f22329cf43003a376a326cd7d02563ad2321c6871a86005473c45e38d0e35a400a8ea08b631a1c6ae80151d29169e43c8ad68b0f1b4c6ae80131bb503be4e280ef081a)) (q (ReplayFast.packedGroup 6 0x18b43054127824e05247b5841d02ae056c19f80ef020d056e71781d11da105261e3811d02b610740d481491c6a3c240e8ccc5032f202c0e44149832e052414a41a9883a06a2093c1271ab106967c981a51f1906a60078011020d069e32f808508520ffc23441a5810a0f1c092800f002206940d08f0a834b0f1c042800f0022065e59c8f51083a065a0d0c41d020d065e0838f508313436c6eb414f801e050600881231ab104960a681250282053c6aa8f0f1f1638fc01b8ed512763d620a7cf930282356401b814f02b73c2c7698e3b12763d420a7c1411ab200dc722814f140e39120abc41d046245cc12b87db074e0ebc16e834b05da0bbc187821703de1f343e3852b1016435441784ff0502331442586f308de1094720414f8046107425282a5103226941878709052505262528e6a82833e34093cf931c8a129415285a2824b3e3401a81271aae3da435a8124824f00d46ac812300323daa091c23708421d8c3f38c7d1082048a092c421020d048e34f8638823f10a4233411588422182083c00110c21fec29440e7800a002410940a597aa1284150905f146d02460e583ec80e722ec0a4404588ea18ac022407184ea11d4358406b801a3cea01dc02b085a00ec0068b990822172c39f85f300d501be041800d0b06105406081cd0a8501ae2ae85eb01cd012e3138866808b244444582310fbe2474415400d80de0104039853909fe003425c84bb01220efc207400d80e614e427f806f00820f140068045001a01cc2fd86230a7213fc281806f0082012a006c0730a72140c27f859b0342003403780410f0601ac0fd8b4f081e07440a0888f00e2031425e82ed05e204940398539034200347dd409180e614e40378041097214ec05284ba801b01bc02080730a72112428184ff04920034048804b809609c45a74091801a01cc29c84ff00de01041e28044801b003403985390a0613fc2cd8449049201ac20184f280d701cc29c806f00820f14438826302b601ac334400d80e617ec302853909fe1414281856b08920924006821100de01043c1809102ce012c0fd8b4f081e074413884172182050410f888f062e01c407787e1018a12f415c82ed05b60bc42238107237241c41e98473100638742228dd2820f40547b58fd5105a380a022c1cb0106041c3cb400d80e60034022853909fe1414281856b032a379a006c00d12e601ca006c0730a72003455b8faf00e614e403780410c561e7c0ef4045808a01ca006c0730a7200341ee40fd804a1bd2071caf51835022e0938f651ece3da42608f5080e701cc0ab81d900e701cc03780410c4617f40d38123011601bc02080730c4617f40d385ed02e60ce407e80e31b0e3dfc307851711fe1bfa071c0e301de03f41e28073022a047c1e28f5f0d2623ec7c981dd1f21047e1e2807301c603f408a80ef011601bc02086230bfa069c2f68173079a0f140d7860f22fa145c1de86ff0ad60bc43b190e520ba0804510849704da364c56e8649084904560778fd51ed61a4c530892f202903f604580e300de010403986230bfa14ac19c811f1f76045407e411f80de010404580e300e6188c2fe852b023e03bc2af806f00820e74039411f9f5e113c08ac30f0729022e071806f00e60ce41ae808b0e7203bc08a81f900e601bc02086230bfa038c1ae80ef034e0a1424b81a522f9045e3499014822b3e8c6f38f4f1f7616cc7d740e380e601bc02086230bfa069c29a819701c60ecc2628117072a0c5415181a906d9038e039806f0082188c2fe81a7158e15ac19c84db0dd6064c1e28285086e022c47080270e72125c059833103ce0bc41188115023e038c092cfe51efe3854416903281c7038c2298811211e249440f86931f25047e7b58e031192400a08acfa31bce3d3c7dd89111f5d03f66c38efb02563afa071c46b1bee01f63b1847510362c5203cc4631c0501ce0a7812507ae01bc0208079000e0c1488981d7000a0bb4187838300e6102c18e8969066601f410791bd0a0a144408f8053080e14ac227897b0d5635d43498d9480fb3ebc7e18fbb1ace23146f3407987ae04940a780e3082601f4077843121a201e41f987c3205e271c70a407d81de0f147ea8f6b1afa403c349887f202a01f480940e3829e04941eb806f008218ac0d0839501c6064c295830f0312113c07e8ee91df636ec08a8e7a81fb01bc020862b072a0c3c0d0852b07ae182407e8ebf0256361a07ec34500de01043158395061e068429a852b07ae12bc2b785d3180a0f8c1cb8d251b6a141407e444f8c9a3bc2209c0ef1f5e3f0c7a78e9f1dc22a0c6b341f992b23f920a7c88f024a0f5c077814f03f2104c21883f31fca38543b6902e886b0d1433343f3a1a21f0c3e683f3092510c67bf895d1bad104e7ea8f6b1c061db480741f99f463ebc7dd8f4f1bce1a040fc8fc682471dc428b860280e701bc020862b00e6048a205c3050b92444c30e82ed0ac20e0c3c2440789fe140c0378041060a1444176811f012a26cc3a8840e88071ecc28143e18ade0d1443e43dd83423eba1d9c5ed00de010426d8519158e11642d0800509ad045e2f6806f0082136c28c8ac70b42135c002811702260bbc0cf84bd069602fc1d380ec822f45ac185811705f20c741d3838b01da02fa1cec6230bfa069c2f68173072a0c541b683998c1e145c18086fe86db) (q (ReplayFast.packedGroup 6 0xa8a007c03f0106003c1528f87032e3bfc7618c2f0c520acc01f90d10ea613e43b99039064a0ae2152c2f9054a0b92189c02513510a96041895b205240ec01f849d1d8640242ea82a5206d0b967c38083007e003c16d429385ca0a4c0de400f8022003c1e185a682eb09d40ba42f9a03e32e413182dd006d048629981211fd10b9631281af052602ea07cc31101f10b760088fed05b7118c70d42b9a06e21b46c642a58c4a0a6c151c39505270c54149429b8c4a2292149c31106a9098e314826284e3186c1384263810a12fc159826306ad09168c7828b048a01fa142c92b01250a062f9843f01c21d9c03f42718a420f9a133c26715722af434d878684cf0a5c3c386a10d3e2caa131c03f018615ec11542578c3203dc348411f801a047c0b887cf029d03ee0c890a3107603ea124c699006e3e1c11ec00d1ee908de00a90d680d3011c1e29181032e0c640e58069047908b6023862b063208b4261406f808e18ac84184d30972021454283950ab20c64185854106760e6c2e188b908cd019e02383c5230218ac26984b9150a01bc1ca855900ce0c640298540843f011c31588ab05ca3262109c56f22161ea4851413d827a11f4133806283f314ac31941e5a11207020c7c3a5031d06a62be84ca831f0ed418989648283063c23b880d0f5504e6406881b10061c7201bc0371f25041e3848169027205f201bc0371ebd02662888678806f00dc7c38099093a1da437480ee806f3dfc01b81e51f0e026408381410da60a5415081a91dae07e429585030ad6100478941f9824e21da0d4c0110792021c2be88750a0614ac4a180fc828300640088b4d1ab1041e0a08f87006e041c72284a50352295478941a98e863b320a0c0371f0e026404281f903521e841e4808511c20fc4107856b1e260d140a0420f8a0230fc28141a981323e1c0f2803703f206a414d8f131ab23d3c102841f19721f9c14b849703ad07e61f8814e8353140c29585010a0a06a20f3c3d507f611bc24b84668353356420f9196829f15f428085030aae15142e5834c828b140c0f38500806f07943aa80371efd04361e4810c806f3e1c01b810703f2074c722812386320414177852b0351041e043857d0a06043c295834110ee391201bc1071f0e0f2404280b5029e021401b87cf06321c140a182ef028a24ac17d88950ae210a41be838d235d041e0f281231aa2107c0838f8683cf14ac3ae41239f0e026409181f903871f3c021831902e2074c0829159027e14c40f3816482470f240429065007a077c01981e7024e3d3c14e826b0fb2410c091830f05d60bbc08981c30a0d07e63498f4e83cf0c6438282ef02260be423f834a83cb02647b541df879215f4086c10d0a0107661a0853c80d301a441041d7800a000c3da85470191026604c8f9283a313c42f8858283530d0443b40999f0e02644518f7e83470f042a285cf030d065e0d18196834b00fc8c041978632072c0bf9159166d062635b886f0fcd05ae4fc801321a5056e30d85f308761c2c0274123853a086204cc05f1f0e02640a78a7b0cbe10f407581231ebe3c4c6eb8f91068a055e868827b1315053e7a78e911ebe375c0ab8f9282833a440c48f1282671294352409981323e1a08ac485101e13f408a40999f1a1d640f58ab70132356208fc08702e215f408f87cf0a02140c08781e504b60d1c36884670b960ee2097c6150a220bec38786fc8117022c7ba408d9662436a045c08b011a3dfa093c3451e2502367c6808d1e9d0456051878a811b02347c38f6b083a3dac40f8106813300442958114811b02347c3875904b23d7c6ac8421046e3c4c1a291631c8a01641ab8577090a10cc14784cd14722b847c8408d8cc21d247c3408b9efe02347a780991eea15f4281852b0a02141404384cb0116048c0938f8b1c7e250c7ac4127825e049c7b48f5d032e1aa2093c943024d04be71d82952375049e71c8f511a1210742f341238afa43c2045c57d0a0614ac2808505023e022c7b28f8b0246355420f8019232d048e7ac8087079200d40bc86928117047c2be85030a561404282808b1ed246ec0088b4d0d69022e08f80870afa132c32f85030a5614042828123011646ec1bd85a68117353c210808a8247047c2be85030a5614042828087079200d40bc91bb0d263d4208fc57d0a02140c2ab80870a2a096c08f40999ede3ddc7c08f85024638f404c8f63198a049c40640999c7a129415285a31aa6021c01580991f06453c4298127831e3d5a091cf8102463d8c20e80871b9e3d5c14e812f1f06197c0994123810e09f46a98f57046e108414e84c10b4645247c1408d9e9e02347bb8f6d1ef2048c7b0841d1412041a091cf7d1ef21d646a881231b9902360468f74824b00440f5408d9e9e04947c2808d1ec63c346e78b410fbe1b347ab408d9f0a3e040938e3d1eae373c24c808d21a1049e7c28f81024e09f46a941279b9e048e0098122824b3d3c1e38125024e05040a78e431f163754407800f005625146ab414f9f1a049c3ac814e82af290c24c414f824e049440783c7029d05060938125078e021413e800f002205047c58d57084208dc3f3816b18fa125c06589368283049404281270d2e05046e88e8f148612647ac4141878e0494042800f024e09f40a04127824a06940938f691f1610746ea801f020d049e0938f8c8293) (ReplayFast.packedGroup 6 0x1bbc51a404580c608dc023803b053e14ac27f85030ad6011415088a920060aae47287210c6d0a7e11b80630076011c13290150eb2365400b8cdb2065099625282a117f221dc404875f06c501168199015142e1474022425b893e0d1437241b1a00206262b78a1080c708dc08e80470076003403183cb029e00940d8852b0a0615ac0c489211e8106c601289811e8200265ce830f05d60bbc08982f106820d2c8308b5b070a08c42b58fb9045200240a14063846e0474023803b001a018c043857d0a06140410791b308ce14ac111825b031a0d0443b901480c708dc023803b00c614ac14f826503610a7e55b8f3084cb0a8429585030ad61002031c0631e8206c680a811504ca007400b8d23008a01ec0d8426594c204447104063894a0a845fc8809220e41345d38a8f00c508de023803b046e0994141cff91fca0d7c6fb42659fca248c7ea4237823a011c01d800d046e021c2be85030a0246cc7fc852b0a0a119c252846f04b63f54012863c846f011c01d8237004a3fe479484a50f02254444082971aea22b47f942378076048429585030ad613fc7948fd50a3a37dc1328ea8845b0f24008801d002e21d46924121808e3fe425287eb003a37da031cf31022a3cfa023c03b008e018c012800d014b118c706406380e600ea023c03b008e01cc0068ffb00ce018c0068a61204501c6006901c808f0294023803b001a40940068fdd00e23832052c03b024201cc00680a4843f074c1ac8759063204148ac91610a620fa40b2412180760034812803b00e6052c0908021002e06f63ac819d1a7d052e0068ffa8243011c01d82a109420474006844905821cd43ac8d83033a3ae40af812102960e941da82bd12c10486250811d001a3ae48db814b046e14f4391896c80c70074706404780760034023901d001a018c0b887cf1de9018e039800d1dea3cd4382834500c5011e01d800d203a04740238025007600340de857d0e92021c280865f0a0a3f748d9902308ce09dc09041bd801a01cc81287431e6904862378550808f00ec0068047203a3fec01d800d1dea039e3ac81c2808f00ec006901d023a00ec03980e7008e00740068e0c808f011c03740e78afa1404043800d1ff646cc12d846680e700347ee406f801a3cd2023d0d10fbe011c13a82f4808f00343a18e0a807739b407380730076011c814849f0c52009409a87d31fda01bc81c8629024206f447341218cba18a418a831106aa0aac36b86c10ba21afa039c0e70076011c814849f004a40ec0908fec80df127c012829f00e600e46c64047a03e039c01d9029008e01bc7f640e78076039c7f68629078e009453088e72071039e736803b004a039c7f6903b03131294090c2a10ec614f4429836281cf00ec7f6901f2076048407390388243009451540d586320c6c06a896481cf197c82b40a59dea244c382834100c70bc42e68e0c8077402401d802100be3b0a02ac07b067d00ee01d80e71cda018c033806300aa3fb4052903a80ab018c01588f90a5a105c09080552075048646d8fea822309d444440639cda04440c4862900723fb403187d3024224640ecc315062216341d7835483130d74088ce6d20763fb4515903881cf039c0338110827b09d470d41119fda298481c40e78076039c736410983b20bba073cfed2076363470d80cd06990296252861700c61f4c8148189000a0292031c76310360ce4814404f8542213405680af0d4e21a42df838110aa071201dc04f00760074703403b80762374027403b8076098c027c04f1cd900ee31587cf0075013e80f804f2012018c7f680470c52019c81c861b09f204243bd8e1b0fe63632031c05b2051013e80f804f20523fb481d82a10c8a1d941d58e1a809f018c80482cf008e18ac30880e714ea10ac088813d0e7e0a0c0274063a012087c31580631fda08b401d9037207240ec1f58d8c845b18ac116890502110dee23c883286db11046d5436b90061074294886086c71c8435341a9810e197c0d4434d84ea0d320a8c151067d0d7630d833e814b1d4c3bf90d10fbe1d8c40d80a4853f127c20f829e869b129415088d514e10cfe1e3862922850cee30081b08673127c1ba41bf801a3632031c3c50cbe018c37881be866311d42398dd2864b189416e42f98ade05d2172c025003a36da16ec3c9035d0ae61248f7283bf077c0a742a58c36146c8788ab708b62c1c1f391a306d615641d687110ec10a8e22d84ad014d098e00e80171a3d08e67ef875b1ad9070638287e5227503e6627866d167502e624e884480e72754672899280cf18a405c4045803a00846d9400f807e003c03380f900e63e1c7f690291c3601141b1900881f33fb403380730fa63e1c07c891b046210d470d40f99fda407c1a290291c36122c3ef8ce5038240ea039cf8705ba32e2037c0451c35019e00780671f0d01a61318cb880cf3fb40348e1b1b1a446403383410536199c11c903680d3020c01f88e10c0e469c1ca818b0c75019e88c80f90e11014e2e28052801f3b0c7f6800f00e640ec0078067049201a403590290ade0ae2034c03f0c56020c03482a31dfe0e5415491a7061e20ac17180bf036636340a588651559019e033806e801f407c7f682f9001e1f4c15290290ade3b0c15cc1751c350a9617c800f1e1a45a4746834521b6373a007cfed054a18a400791a7007e))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc2918101023201748c6418b8a3e0c3437f41898afa0162080c10105a205cc0c48289225504de1e4802d0a3e0c34168816902e6046409b918c831300b4186820d02e5033620f80cc82f318743814171883a27fa027d0d519ca05c200cc019009e24320b9c51f110d05c600f84750a4a442a03dc01f00f5054614e8c44828317d440840cd819a2504890413984660b32094c6c30cc5049e009857e81c70f2c0714123879205e2090c107096d047e120825c821317cc0e84105801a083a07ec72f0731039e07e865281cb00348d940dd8bda05ca047c00f1e8d00260f68008801f003c0054047808e391203dccdf06d5011e0238f8680cf237c0454063822a0f2430d851b21e2182c04784fd094e171c55b404fa18e0daa023cf5f008e00dc00682b8808f002c0068f75009e18840238f7f00ab198416e404f801a022c023cf4f008b127c0a0403b8cc21d22005c00b0012003401d8043806e0ae201dc04300f600ea021c0e50077002472280091f0e00ec004823c807700247b58009007600dc31487cf1dad00ee004800b1ebe00dc01d8043008a007c36980551efd011608e80370c523dfc3308f13024e08145ad82970ad60112021c03b006e18a4224849f0326049c372403b806e18a401d86d3007224fc0318394807700dc314803b007207641ca403b8076127c3b181391ab100ee01b81511efd002e7c380098076010c0058009008e397c16c8e64808f002414a40438012002c14a803b001a010c32f80471cc5010e021800900160a545308e72808f0c9472f81a11ce1002e01d800b0c521f3c033804702a20372023c03b001618a43e78047009d002e004803b008e002c73288a31ce9011e01d80090086011c08a87f1101e08b44448e36801700ec004800a808f1eb408f40438012395a005c00d1cc50026073803b001600240218047080a0544082825f00420074012836c820b05443928a61202616cc71140e78076002c00480e582a218a43e7806701bb00344b490f1156e15e4057c545015b17cc266849104e10026021803b0016002405686290f9e0b942028a611e0902b601d800b00f718a43e7835d009f003407240098076010c0058047009e00243e9840500f614ac281856b015a248203dc07b015b009412d900280f718a45ce8a6121a20c3c3e182eb05de044c17883410696025c1588229046224946ff4009801214ac281842f080a15ac49080ae80131014004807b004a1f2a03dc33f015a118c03d40ad8c1e02b2057ca611e7d02b67988f3f1e7a108c6a64009885e0022027c0430016011c01d8067009e1f4c056852b09fe140c28e856b015e008412d8ebe815f285c39240ad907a10f43cc80ad10c2105c19740ad83120eda027c35d0015010e00580430076054402383c9009e14ac27f85031fca14142b5849f08a620443fd8ab71faa0094448828d1fe607747fb404f8016010c01d8151008e013c056849f142215ac28085051faa23046fb40ad8016010c01d81511fc9018e18a831103161632027c9231fc9011600685030d8e083a021c043001618a40224043808e00ec02787d300c614ac27f85030ad6010c7f2406383123f92027c00b00760cfc02780630a5613fc2818f290ad61ae45ad4063801600ec02780091e51013e19f861b08d5010e24f829921c9002e023803b0016010c0b38063015a1f3c18c80e702e20bbc2958349009e0c64177834102261f3c3028705120a40cc508883913da15ac402880908de1404847904d0de609ac134829704da09dc89d81c10d2a085400b8d90815b018c01d80430016011c0b381051e0e013c29585030ad60a841558efa809f0a84252884d10ee2fe41a0880905da441c826875f05e202b40578a71151e1a9c27182d30b7e0e040e28275009e1edc3ad80dc820b00342be80870a06083c2958223031a0d0443b8f0680c700ec021806301ce14ac09040e786320bbc28181810209018e0058ee8808b1f3c77440438076074c0058047008a010c3e981290246018c012810881cb43c444b8ab68087011401d81d30016011c0728f0700860c640e1870501ce0bbc089871705e20d2c0778385126a3ee2072c1d30246039401287431d9d039676780e50a562adc77840e5868a21da022c03b03a6002c02380450fa60394094cf07020a14ac10f81b1004a0414295831902260bbc1ac81290f7e42c4827836b107240b2072c03b008e002c0e9804501ca00940848319020a0bbc089852b17f220148478129a21a0702084c9810a56140c2b58a171df5039601d80470016074c02287d31dd2087c08281f91f99018e778812511522602022c00b0076074c022852b020a3ba2022c047001601147fc802517f220148478ee9063207041778113221901160058fd50076039c774400b846e011c01d8063008a009400581290a56140c2b580e5142e40ca072c03b0a56140c2b9857909fe14140238025023a129408483cf062a0c440b4851106aa107420f83a3012a1fbc81780e51b0d04a6132903300af16cc712400b808a00940318237008e00ec10881d30fa61d8c33b881b00ae14ac28190330ad6002a02bc02521a21f0c3a987950ec60dac40181b5023a00345ce8129061e078418f82eb05de0bc41a0905d124a2d6c194826f04e615ac2c785030a02083c1c485050b5e0f4c357841904761f543e483a900ae) (ReplayFast.packedGroup 6 0x118c70741258e960f243328e15119e06bc8194121804a1c92070cd2103ba348a029c017008a014c01282da80a71a042d983c9004a1fbc3b1836b0221011600b804500a6006410881211f0d01e61a1836a80a700647c38019006e0f2420681dd03423e32022c0790032005c022801907de103447d8f7e808b3dec1918dd2802f014c02280171cbe0494804865f078e006402387490dce051c0ee80e0828f07240a388931d61051e00c88ed046a269c1a29162824b006402390130b720bc413b85b70dce0064077410d878e080a022c053002e400c00c80471cbe1b9c022810d1d5501163d880450dce0c4a086c0210f61005e029801700be00640238955021a16e4178813d0b6d043602f8019008e25542318d9c815f12242564017824a0064023869321a2118c4c181c9015e36841e18019008e07743ac87f9002e3442057c0190fe1014e02980af201100f601e811305de051c0bf81cf069502be029810d015d06be81881dd205d05260b282048223388c71281dd1c3d043602f895505b502be029807980323e1a029c05300f202bc0ef8111010a041c0864117810a069c2b8845e822301e40ef8085020e02bc02c856b0221041e1e4851f060e16b40be810711c20852088cf311c0605d475a410d803203bc08840e1803203bc08b4079815e08440908078806b25a4041803480f30064077807880cf198403340af80323daa01ac10d039615e404c8035012a03840744053a1e2146c30d81b500a6018c08a86050cc20a940ad82a280a7014c55b90f10b86203c30d814d0a361d6402f83c9042202bc0a48585065e225c2f580fd079a23a42cf818f0dee059431f83df02c606bc1a580930cc60bbc212830b05aa03220a4c5c3101e186c28d805f003208444b480eb0be61334298855b015a04bc26482710dee1a0c4e4835b117e09548ce82d7220a437406240eb8b8602542a28109095902be55b90f10b86186c28d83c9107a18b40a4849b160e182c33d80a31292133426385830a89014e02f80190eb203ac55b90f10b8614ac30d814d0a360f2402981dd015e161419788970bd603f42cf818f0dee1bfc0b283df05e2058c1a5873701260bbc156830f0d86231c24b87eb1a3a35fc1908d8080a72adc87885c30ad614ac407861b0a36017c108883d160e014c05789c90e5a151409788bf099a156c8828737012609c437e8341136611bc17881b10b9a125c706844d1c2906d602f80190eb203ac55b852b0792083c02181b503ba02bc279832f082e21846e58f6d07c23dc20dac019036a3dd2057cab721e2170c4b48053015d06d600c805f00860f241078ab721e2170c2b5852b101e186c28d8211011620f458380531392151445f84cd0ab6441439b82710dfa26cc2378895036a1132029c963010600f408681cb00a615cc3c784fb0a62025407484b302121d440dc88f507ce0e4c2ff86010d7908561dd86fc82231a4c79781111c01083e22480190422022c02182038c1e070200bc017121505be101816e84171874184824f0411071624f880d10361c4c41c41c380362cb20cac015003634720bcc0930dae095a09bc613006a04da07cc47901f1058618282ed222618742b0816d0e6217ac3cd414f8be60582079c3c71951024669c80131b5900660e18018808301048c040199fda07140ff800d02f200c40a78031003207140068179032a02447e58fd71bd63a8c23a80072226223c182830f1ad60bb407983491fb206b4771818f01ee08060fc9150835b2b6409588150a56177c2284091838a0c141768349000e00144b4888f03fe00342dc8201031e083c07b809322a20b5c0488e611b3606b46954201860a07141768349068205e40ff9113001a08fc8a8826d03162cba0cac88f038a07fc8d1839f003200340bc8031031606547e58fd71bd63f6c6b585d70401065600c800d006207140bc819504160c142dc8e62841700f408681cb08121e3a102c03d19ea072c67f4195838a07fc0bc8c47042206540039113060a001445f8204832b07140ff91a3222618741828560803300c40e281ff001a05e400c814f8afa021c2808c47030e053c2be85030276444a00cc1c300320a0c7ea401982f207140ff81c312d21b440038005117e0c141769113061e1874447800d041615848d1820f031e0ccc0978fe5237a068c28285030ad63f547f98019032a3462107c65d0c3a024c07b86d722a2095c16b848d0fd208362f28c5b0d85082e18282ed069218744479113000e07fc00683c903ba18848d1832d073e024c0fc85110db6454432a91670886179427388628387001c00881c2840b091c18e8719076a0a420ffc2fd18e907e60ff824d18ea024a0e2c031038901de03b88d083c3003475c41d98ade03420e2c88f0389074e100877d11c5074646888610f2214ac07fc19109fe140c282856b01fe20ec86d41c582f21a148898305061e0bb41c1834b06c245bc0aa41c3a1a21f34889861d060a0c3c1768217068208c44468b2e8383198459041b5892e06c615683d9018905263318148831b0e341a485792185062e0b98dad004637e20b9c01f00363aaa0aec02904a21c044414137805209444418e8106ce01742dd833702b904661f08db8820312fc19340778f22425a016c61d02e6062c1b881370059017610583670b7601da016c3c9005a147c186858b05a2)) (q (ReplayFast.packedGroup 6 0x14042b581eb002213fc2e180310eb205340ce800d0a8a05940e6805105de04fc1a081b3030228a4279405180c2053428d84ff009a14042e1800d0a8a0bec0ce875902ca058c44a8737039a0c0467882f10ad607ac008852b0062203c30d82e90276061419784f30b0a105c1ed81510c9203740368081015e06c424b8051016e00ac0568f52816f07247dd40af882e14ac006833d008e1b0c3ab8297209a208c43080ad9fb6276c6f54081801a010c43090d10f8641840fb8d83046602da036c2f1001a033c21290a50085011603082f1008a06f2030c51b0a0213fc30d86ff0dfa0bb417580dd0ab6171c4578333015e1c42026c0310a36140427f814d001a002c14d83590526225c1ae815a808b00c40ce800d009a0c3c030806d03c202040228e848103067428d84ff0a56186c2f78e9900563a9a036c51b0a0213fc2e180310eb205340ce800d0176126c03185850092073c75c4061861e0bbc175803100c218940da4061861e0bbc175851b0a0213fc3ac880f029a0f0c03080ad0a6223cc0b1813f21ba2252030c19d03c101360ce800d1d72146c28084ff0b8614ac01887590c360674036818f0a6205940268b070936263404a86fd06021cc408a8489107a25240248205082e0afc02381ef0bde3a62026c51b0a0213fc2e1814d0a6206743ac818f02ca058c39b852b006207ac407861b001a0d640e6804d082e0f6c0a8864908720f942b980dd01fa13cc37f8081019e109402184c9231e01841fc80c31012051c40a80c08103146c27f850108720f9406e861b01fa257c018857309e60f0c0a8863f0c16192420b85c30e6e14ac0ce866306960bbc18580eb028e0cf436182970102369c7498fbb024e3a6a075c1b1092e0fd4404881506ea3eec0158ea481830ce47dd8daf02723af2026c51b0a0207340ce875902ca13fc29580310c3600341e183e7065e11bc1e688a10be223dc075848909de051c060810b0c4219044f682bb009a143c75e410b8c16195412a82d702510306253865080db146c28084ff0b8600c430d814d001a01b4056800b064a0a6c3128545052617cc266855b065e334c32840ad8a36140427f85c30c3600341e185450bd617cc26680ad07ce07040cd40ad8a3614040ad80ad09fe170c29581eb101e186c0a6819d001a17ac2f984cd0ab6161426483e70dfa1bdc237810b0d0622fc1ad91050af626cc060814713da3afa056c51b0a0213fc2e1800d0a8a17ac056415b822a018c0e6860502b501b60f580110a3613fc29580310eb2186c0ce800d039e0afc0368449011617bc2a68e9880db00c43ac81cf033a0afc28d850109fe170c006854500621d6412c819d02be146c28084ff0b86203c30d800d078617ac266855b015a16141f38b070dfa04bc341867b1392182c45f862d112a0c7434c82c3148e25345268a4b065601b20e7c51b0a0213fc2e1852b0062186c0ce800d0a8a2c1c24d84cd0ab60f9c37e846f06021cc42028115008617bc75d83531d89073630d851b0546018a0e4cfb31bba3a5c50c8f44837f1d8c40d82528373345c6f2804b1bb506d6117800a835f15e40e690c2810f007409085b3010e3eea0d3c9ab04ee0a1a0c9c0371e8905fe33583190e0a089c177417d860a090c576884f0e3105ce889811f062a1f120b4c115065d054628d8ab721e210e437b80dd07c9051e0a781471c9d053e0058771022218748898305117a0c541768aeb0dfa0d2c396816c828f00ac72b4111a2260c1463a8771062a058408f87c481530c64889406b815219ac035885f048244ec163842680d719ac12080390222217c181806a827b006c20f81d0824b008c47d40bd8d9609ec23d801f017904461208e76820301a400540f986863a4a024c19700150056024801507ed033e1e481dc802f13cc00b8192816f3ecc13f8ddc814b09247a6407f80b215dc0804065801e002c04284cb0ae215dc0d3919f099a00fc3a483fd00d20f1c22a80a50bfe11b48b2807f00ca02dc115407f807e02fc10d807e814b182c31280a5114e033c03f40a5a32a1a441b7824480d7232c674814f0edd019e30c866b01ee217a02fc1dd06d63e7202dc0830185011600c80451d0d005e02d8627002e3fb202dc6291f7d012e24e841f17bd010613f80f88057005c033802b004a003416d402b802e019c02d800d2012012c006805f0bb625540158041024a43bc733404182a208d440981108057003402f89550056176c1e2827d008201ac09e80a5024a3b0417c9026827b003409e40a5846a0d140f4405b802e0294033404b80b600340259008824b00346fe85db1c2d04466fe805f12aa044202dc05b001a06fc11982630e8e04464758d9c80b7003402d8627078a21740528739085a3ff446e8dfd200a09d411a89c703d21f0438d88e71062235c80340a5814a00343a38e1a814b003413184631a3d019e00b8019001a3e1a00bc045203e005c0228067004a0292033c017008a00641e483cb1b96014c0b9820f12ba3db2029c70900a605f40b4802722d5011600b806702220112043d0d51016021c2be85030a0214ac28281e6822324540908e1b122a0484012874b022104863ef87c3122d044608886931c4904461e3869914c20442033c019008a11241e3821100ce00da029d119060e07f428f82d10bee046a022c053008a005c0908025024a) (q (ReplayFast.packedGroup 6 0x225203dc0311fa9018e026802d805a00640228015006204447ca8ed91d26444c447830f1bb2356c02fc475035901167f2804500563eea022c045009b18a400582b300c2159c6178015079206940188053062a0d548d38032808b005408880ba802b018c00c8015008a01ec7dd404580c600b40228015003200c41e4804d00f63e5402f8e92809b018c0168045002a0064026807b00623c541e48e7f0d4604943b18f1b06d6077478c404d802a018c026807b823e246a026c063009a0064018802d068a15bc094404d808a018c026801900f61a2c0d0854e80f700540318019015a00b4282856f00f604dc343407b81c641c2026c3c903ba00640188faf00320c8c6f0868b034101160318019027201ec00a80a100c6006434c8031001a101401f896705662bb401680a3009a01146b540a39e56352c6e088c51e65013602681191de501361a2804d0ade438c2a48757026a2cbc3d28815058a05dc58a85bd036e1354153407b802a018c00c800d1f763cdc7eb840512ce0d1480c8d7f02d6381200ac063003201ec0a7801500c6187400c800d1c9e3c5c76e80a30e063a5a051c00d00323e5c0188fa500460dfa02fc0230686017a00ac0630032005403dc14f1f7500560a780630032393c220888f002a252a031c03100c6002c051807b0056393c7dd894b00a6221203dc0a300c61f4c005803100a6051c0b280b280bf017c03d40b38ec6206c19c8fe4814700347ee800d00c6002c3e98031005602040a380531dba05941bf407b9f7623ec7cf40638062018c067807b0166056c7ea802b01463eaa0adcf4300563d420a8c00d1f7602040158f5512a235b2059c063019e02b4282807b00a61f4c0598fbb00563a944ab8f548167103405980ed11f604ae0958df281db00ac063c5b30d02378a059c3310ade41c2056c00d0fd9022611181d480f7018c067860f00a600c40068061185e246c14d82b3062a1fb412588950a4e05b40cf86f90c9600cc1fe807b018a039406381fa80f702cc10680ec80c7014c3e98031001a03bc0d5815b04221014314891b051e123c118806300f602241d08eb71c0a40640c8847b131d022604480010ec6423c1b5848303e502260068f6d03423de203dc03101de003403d808902a23a2c7b881d31b95022600681511ea501ee04488fb001a3f6c7f7807b1be5022600685b30d0238740d08e0880c7018c7ff8f611f9a02b4756406381de0004868908f00c63d447b38e8901123722031c0631fa208946f4406380c6078c6ff415b80a600c4077818102c6060c3b1815f02b63d0a0c1c03101de00ac3b18fd506d60c8c6f84181801a02040b4817d801a02447cb8fa502f316cc6ee4169801a00ac7ee4165859200ac4424163801a3eec045802b1f9a1d2c7ef415f864605761b58de082b73e542318dda82a31d8c47d836b1e9210147c4414d801a37e43f78e00829345f428b90b28283357468b8d47042634d209fc011000e039a09cc00d1f6d04b60188fae82571d8c07541299bb6436c74a41278a221bf42ad84fe80ff00342248047032601fc045411b9bba11ec7d9410b9d32043474e40ff88c63e6a075c4751036200c8858b31120100be01784fd102e0cec28e87ad0aee13648cf8433030611a2035c02900d5037612781f88037006c07f40d38cba05e2061c1c702f903068d88060817700647dd40b7a2321c240698053001d018e03184f8815f094430986210596195436d815c815b00842fc40a39f4e09dc33281ed13060044442851f03fa0c1c0cc811a8123023c0068f4480c700fc0044061807e002a022cfcb1fb223146f5401587ee0054022404d832a0242009c0131875012610583490402001a022c01b1a2d00c602680450a3614040ce8061060233c427f85c30a5600c43ac880f0c360534006806300162c1c24d8731022a10140578049117e151444a85f305521324064818105de0c3c0518ef50256360a051c7590a3613fc29581eb00221404030804d029a018c30d8b0709360c043988115080a00340ce80310bd202bc02485c30a8a13340058cf1101e22fc44a82a90be613241f38683019206cc0c082ef061e028c23781be814704b477c82671dee10846a24063809a0184178851b09fe14ac0188759001a018c0568115014602dc04540a3815a0454057806300c20bec18087590a3613fc0ce8923028e028c29881488147018c05680a3009a0184180851b0a0213fc2e1861b001a0f0c583862d0a8a182c266836907cd028e491814700c2146c280819d060233c44078115015e22fc44a89690ad613fc2e1852b0dae0ab439b86c3092e028c237844c816f3eec0158238815b013428d8061060213fc30d91a3160d018e02680ad022a0a9403140ad815a02be026883c815b146c280819d00c20c04678880f117e13fc05682ef220a04ec0c240ad80c20bc4018800d068201b67ba8e0d0b9a3f72028d11f0a89013628d850100c20c04178856b03d6004427f80310c36003402680510bd613342ad83e70dee11bc1b4873100c61c54341804306b608c4036808102821142040cfbb00563f5a036c0610a3614040ce830119e2203c02884cd0bd6186c27f855b0dee1cc40b488bf112a0f9c341835b05ae170c006836900c617cc38a84c9029a07ac2bd80c3028e08c4026852b12463eec01581db1fc5014603082fb0a36) (ReplayFast.packedGroup 6 0x3e8c7fc860d00f600241e486250c1637dc32f835f1fc900f60058197007900e6033806b048200e41578fb88007000c00c8043006211ac7ea862f00120064108800d0e9610740a2808b0ad60342021c0030c5e00641088009001a00c4021808b0e963f52021c0310006002400c8449002600dc3a58de88007010c7f9830f0032002406780370062014c7fc806300a23f9400185050a220182031c0091bee0d7c7ea40618352197c00c846b1bee3f547548f2911a21e446118ac90036051c23783b1022d000e0678ff9003200c4235830f0012084427f85010a56170c06b814700c23f940d48117169a0c2c04c812f063a0e2c435800280c3201c0044051801235d401889511fa9010e7f980431bee014c177834105d60bc47948ea9011a01da021c05105de0d2408982eb05e2033c03d81a900a6010c0588019001200dc012896912ca1b840308417099a10fc44d814480c325a40d483cb0c1a002432a835b0c0a1bbc37680b30d1a1404237848d123e04240a3405183523f92021c0190422054400c8009006e010c68c8df51b5212742a940438032002401b835f08ea14346b9400982d2002201ec06100160034382831900ea00f404c818f06020bbc1c38050801304e40048449017e01b40b987d3016e00c40048449017e05cc00582eb05da0c541a5836101820d941d78705033e0d04006861500261fb42b086f90086145c312808904560a5c0318deb1d46084c7e54063801a0024224826b0fbe383417c8062811320d4125864b084a314c46180c480db0c041788139017e0024224800d006205cc05b801303161f4c0218089046207d48588e0d01d63f2c1a2806c811302240a782fb016a05cc030861500620034074913b1f7218143f680930a2e1bcc34a868f0dc61232044c14f05f602d40b98061001a44bc8c7828b01d244ec7dc82e10fda02243799195018a22c407240e980c2002c1158335016902fe03880bf01bf0ed41888964817f0024224805b92ea0444005806101ba020c038800d012602d402d82ed01d223c405f80e505be037c2bc80bb00c2002c48d822b0bfe181427a84c881d3088c4d9810480b70444005806101d20a6c06e808305d2043c0d7857301da246c11585ff0c0a03cc02d82df05ce1a44018919081e7003454d84c901aa13941b984fe81db0444005806101d20ba40d7838f01ba01c40068221225e12a4171805b01da2dcc26440ed801a035427284ff0de61092074c0dd01060bbc495856305c602ec02d89b301c9037603887050632065c0e5914702260a12038c3492269002600481a900e10026038800d1fba002400681731ee900260068009010a04543d0811701ba026477a40dd8cbe002404284cb03da04543d08061024632e4006811d016e00cc03281d708d20e4414b846f0196383413a89710755032608680128007001400180c881ab17943d740d39fe6189410e80f31aea165c7fb40c7803e406480b901b04f634ba05dc2f3019102d615482af0125018e0068eab009e3ada02fc577022d00564b480990896273400a8590805b00dc0168046806b0f2405a851f05a205ec0ac40158a6e15e42814013802a00c4029818f006a1874889888f038e0c1418b82ed024e01d400985610f3616941b28c5b012a024c36e816d01ee034c8a888c319861b0a009c01500a600d444781c700ea02a400c8fbb00be0c1417683410c3a049c0038005006216c48898317031e003406780e300c60d2c0a0836101fa449c0aa83650a0a08c437c864b0b0a0254281830b002619fc6de401381c6003400982b701d2032c3b58f971d2e3ecc0e98f1680eb088c29b878e8027038c00685e5071e1b0c24b84b30e82051c3ba80f90eee004c20f8fb280c7188400391130c3a07fc06e8049012621cc17086550886139c2f2838f0d85017e18282ed0682006401880a9111e3e546ed8d5d00be033c0b58faa80bf00c405480450032223c6ae861d060a049c1769113062e001c0c78fa90ac21e6c210836502da0d2c07b80d322a211bc2bd8cc317ca27340a34035802a00c406a80351f5e00c401a802b1fa901160068fcb00563e9201ac01501aa003401a808100e600ac0bc8090806b00d47f28035064637da01ac053002a03540158fbb006a1f4c022804d8b66379a022c02b01aa00c41e48165008a077400687d103b23712022c02b01da3a147a581d31b8900d6015803101aa05940168047028e031c24f83c903ba22447e1402d80620f2443880350065005600a8045005a014c031807500be0134051802b1d3e00ac1e481250ec60dac7e381dd1f85028e015813880bf00ac0069113111e044418780a31dba37746af805f1d2d028e4b481ff0da2444c1878111111e00ac05180e311f63b7c74d81ad1ac5028e088830505da0d040038005117e187409381ff222600ac00683c903ba1e6c11f81a322a2140c136856b04d220943b2847502b901d600a802d005600c403a81111f5d01d6016802b006201347d7406380a600c40088007009a0592016c02d1ebe00b4031801500f600c40298165008a00347ee8fa30e963fcc4b4860f019e1884051865901661bdc28280bb046201d432b8261028d02ee42d828d1fed028e63a82eb0b6a1b7a03ac0cf0c1e25a432c80b30dee01d43fb85110db2028a059c00d0e161bbc27f85010af21512051c095031a)))) (q (q (ReplayFast.packedGroup 6 0x46da010c015025a00ac00b401f8062005400b801f006e000c808827700563eb405b8eb30042260a00fc0030062404458e8341111e38040b58d7a802f01ec00ac017002a387a00bc015002e008c013801f1c49009e0298daf05fe01e2011c015002e37dc01583cb0046010c0d040239bee00ac20e81470046053c6f2402385421ab200fc47302e1005e00a80031c4500561e580030002002400a8017001600dc00f8023205616cc7f7402380120f2c00180231fea09e40a98fe08047002400185b32061007e001800d03be3cfa00bc0090002005c0018f3e802f044400ac015001200f200ac0090006006401580370e963fba004c0150a0a036400480010046005c00a801f08f614141ea87fd209e00241e58fe5021a3fe408685030a56183c28b8511000600345fc8147085202142338143015603c424a84f10dde179406a81df06b20bb425e8564802f007c23d80150a0a0f543ff88150012005c224910b017215ac281852b00261e747f8401780123fcc004800109a214ac0118502802b002400080150a0215ac0688022802b005c393841d083e105c004847b004e19d4136827f0d3a0054224802d1ae23d6400c885f1f3900b6001802d0026198a016c3c90069005623d8727004e19bc364867504fe09b428080010792005401680358c160c9431080370032220c6ad402d8002005400188af0c0a194437682ec804f14042b58001108e339488580230a01005e004801719ca0004280856b2216008e794857d1fc9005e3e180170d32008c17887dd073e00da011c8570dfd005e004841d1fe614040008417083e107400b857d09fe170c3e1800d0c1e1bdc37f855b05e215143ee8d75006a00b400c821d00263e8200bcd491e463c9c057810d002d00567ef857d1e45002600f80090a2643444234009803e1c6c0ab4001803e01f40138015001200047d18fe506b20c643828ff305e210740f891130045009e00a847b001200647af827f0386014c7544015802a0026000802b0012009c09080031f2202a47e3402780120d1400f87a721aa00e420e83d30a0a009a01cc009005600e4000403d80063f1a013c5010ad6428c013403980063f1c1ac903c804f000c0298ec880130d1400f827b08f627e43ef87d70eca1dec86a88430136027404f90a7135a165c1e883d50ce219cc27085930836141416984ff0a02142c295856b1052209c41b878d0c8e1fd406d86cf094606ec39985c08003059c00f8003000200247dd802b1fc211ec5648505015900260008009004e00647d140278002002400a801f001a014c3ab8779004e022c0868036804f133c0c88ea8802b000c7fb4009868a00ac00f800904f611ec4fc87df0fae1dec86a884315ce429c04f89ad0b2e0f541e885130ce6164c282854b0e4e142c4148053073e042c3c682491456036a004c3450056007c00181a11112025c7e0826d1e96220c1a88d63027a3a6a000c01f000606845a087df001200041a28823111204844fc829704da008c81e86130c4a090c5a18c710411000600f80010ff61d5c3bc81a10006034c7fb8f5f0016165c2678cb91aea06440138ea880133f945a087df00060d144fc9030800700240018053002a10140b98037007a015c01c85b30242290c75f403980a600540048173007a01343e98039006203bc0f2803d1c29015e0188e030006014c00a8405001205cc01b8275006203bc4c1404d80a6005403880df007a014c02d8014807b014c00a8173029e1854018865f035232e404284cb00a200cc02f80650132049c0eb8301016900e60298015080a00c480a804d007a014c00a8405001205cc01b800300ae04843bd90330006014c00a8405001205cc01b8275006203bc0a7803f0c2a197c0d4808509961e84032803900be11bc04c809d01960e4202bc053002a1014712404d80a600540b98405001200dc001805700a600542028031202900f60298031002a05cc077814f080a0f2401e8033197206943e987570f4601340308eef1d6635ec0a6856f01f50186026800900a600542028173007a053c018803319720f240d280ef0ec6200c00687ed0a0a00dc00185b303421abc070404d80a600540b9814f006200cc65c83c9034a1f4c202800920023af46c2813d1c2500560308013000600ac00a80a51f760134001802b025900560318003005601847dd801300620024447800722260c140e391510d0a001417682310682019c03a8015028e07143b2826b146e03d46f280cd1ac900561c18013106a185400a80bb06960c2c8938b4f0a05019e182806322a245cc36f4063800600c41368063111e001c55a86850e51018e1368003005601840098031014a05944c1800280c3000c015803100c204fc1368003005606a40188067165e01fc1a08ab5000d0186001802b0cbe1854018800900c612041bb8691028e1b2427486d508d2001400380ef00c201fa031c03100c60594001802b00fe06a4033c02b21a2379c3ef802b04ea048417a8f1480c7018c0d48051060a1b7a031c099014e140c8be856880c300ac3b190d110a604cc6f281211f5901461d283ad069642ea021c01119722d342c340398cbe00e400580650ae9008e08080368007008c20280028047010c7fc80031fe6008c05b8ea8804701ec004841d0062008c6fb806303a23f940d48f288007000c7d140438006) (ReplayFast.packedGroup 5 0x204090808500761dec01090a7020e3a5a013c0230016005c0738a611b89008e005800d005a3e5a010c00b001a36f478a80091e2d005e002801700522d34009401f8016000c0068fb31bc63eac0008f1a802f00c4002800b002e3eec1ab800300b215c424a84f109de15f42bb84bf010a1984002856500a20ad4156839301261af417e81130bfe18841768cc30262082200bc005002b1124009400b800a002c0a380690025002e050814e800b005400282ef05d6002c312801e801700840188017000600ac0054021800a0bac00b80031f4600c4384830502ca00dc1a78fc6800b000c01880050056005c005cfd51bee00247fb40058062005c005802d0006005c0028037001600c40108fab004a000c0118f1b034e2222011c003010e378a010c00b0062005c7d780091bcd0016018800b000a006400b8fbb00060c144478023005a0bb424e834100423eac1bd8dda8043008c00b800301c6012c0dc80091ac5001600a86130032002c00b81c7000e0c1409f888f000a0bb439a83830042082c38c80490dbe20d41a5836515d61904327864b0d12008c013850308c2099c7d7841f1acd00b60018f9f1f2a00246ec40278a5604ec05d8981028d008e00b80031f8a3eb40048de480430c141768383000e0014381800302de0d84199834b02921b7c2be86d10a0604ec0c3400b802a000c011800b00620c9405b8033004d005e0168015002e1894010402d802e008c005802d0067005412588ad087a0c54188829b01260d64001860f064a02dc44a80fd236e0a0409386630e0e1e8404a402d802e0054011800b000600c419280b7004f198c0198cb880471dc400a402185de0bac00fc1b505ee0de200bc00d01463f7200ac031003e053c00a800d204a003400f803f002e00541e480210046069404180dd004e15cc016850509fe03542e3814b1c1a003480e800d0b6646f47ba402d802e0054001800d20423fec81180bd1c19009e00685010a06043c082855703460d1c2f081028047005c00a800d004615ac28085051ff60054001800d00de15bc0638e048047000c006806f068a408c706887d2039008600681df1ff6000c0069021204600343658f35004209ec706402185ea38343eb847b0f75007e00b802b002a000c00680451f623ed47d986cb1bba046c13d80bd0ce6141442388490a02013c3b2808105ea15f478b4017801a3f7400ac021029e00c4010803f002a005c01182070d0a403c7018eb51afa10840e881111e61005e00f8017002a00dc00180272026380c13b801d11123cc2013c003001a077c809900f1c06010480140238cd6000c01482410cb605fc232805d0606)) (q (ReplayFast.packedGroup 3 0x347db800b0002011c00c80050062032400380111f5e06847e14001802e005400c801b000200347a98dc7001200c47a8401b8062005400b80050006004c029805906ae021425f803b0f4204342b8846f092a13c42b28297056a0ab444a852712ca22bc18789030432141427d87cd0f2643544808de91d42006c7904001802a000c00c800100563d6a000c0310006005c6f9801d001a3f6c7e880011e4a007c0958fe0803f06240024017805600560028015002e000c00580211e96378c7cf80051f760164042857d0ad6007c78d8175005e3a6a010c03100163ebc011802704f6005c0058005001a11ec004817d0122) (q (ReplayFast.packedGroup 2 0x3fb2002c0011bbe007407f4003860a0bb40b9811f018645441b081608003001c0048003000200c40028fd50e963fca004c00700e500160648004800f00ac001c0050026000c002862100a9000e001800b0259000e0008025000e0684003800b00063f040048de0800f00340058fb68003000402380190016) (ReplayFast.packedGroup 1 0x1c0008005000500060048001001d00260f680038012000c000800900323efa004c0070002023a003c02b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34751 : (runProg 6 (evenMask 217) (s34751,get4 s34751 0) p34751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h70 h73 h85 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34751 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3639,Z7744,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z924,Z5242,Z924,Z924⟩,⟨Z1798,(R (R Z6164 u59 59) u123 123),Z1798,Z1798⟩,⟨(R u113 Z2507 113),(R Z6997 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z4212,Z193,Z193⟩,⟨Z1117,Z5455,Z1117,Z1117⟩,⟨Z1953,Z6412,Z1953,Z1953⟩,⟨Z2772,Z7192,Z2772,Z2772⟩⟩,⟨⟨Z497,Z4850,Z497,Z497⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5720,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6656,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u122 Z2998 122),Z7383,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z660,Z5070,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5990,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z6851,Z2343,Z2343⟩,⟨Z3385,(R Z7546 u41 41),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R (R Z7785 u59 59) u123 123),(R u1 Z43 1)⟩,⟨Z971,Z5287,Z971,Z971⟩,⟨Z1828,(R (R Z6226 u59 59) u123 123),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z7027 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4744,Z300,Z300⟩,⟨Z1164,Z5505,Z1164,Z1164⟩,⟨Z1993,(R Z6460 u85 85),Z1993,Z1993⟩,⟨Z2807,(R Z7228 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z519,Z4906,Z519,Z519⟩,⟨(R u32 Z1420 32),Z5752,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2176 122),(R Z6725 u70 70),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u61 (R u57 Z3118 57) 61),(R Z7424 u85 85),(R u61 (R u57 Z3118 57) 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨Z697,Z5114,Z697,Z697⟩,⟨(R u32 Z1642 32),(R Z6032 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R Z6897 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3441,(R Z7574 u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,Z5332,Z1018,Z1018⟩,⟨Z1865,Z6314,Z1865,Z1865⟩,⟨Z2663,Z7090,Z2663,Z2663⟩⟩,⟨⟨Z348,Z4770,Z348,Z348⟩,⟨(R Z1200 u85 85),Z5557,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2020,Z6550,Z2020,Z2020⟩,⟨Z2836,(R Z7272 u41 41),Z2836,Z2836⟩⟩,⟨⟨(R Z560 u73 73),Z4931,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1466,Z5833,Z1466,Z1466⟩,⟨(R Z2238 u123 123),(R Z6767 u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7484 u59 59) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z742,Z5178,Z742,Z742⟩,⟨(R u96 Z1658 96),(R Z6072 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2427,(R Z6937 u70 70),Z2427,Z2427⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,⟨Z1044,Z5380,Z1044,Z1044⟩,⟨Z1911,(R Z6354 u85 85),Z1911,Z1911⟩,⟨(R u113 Z2719 113),Z7141,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z4804,Z386,Z386⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R Z6602 u41 41),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2879,(R (R Z7330 u59 59) u123 123),Z2879,Z2879⟩⟩,⟨⟨Z614,Z4971,Z614,Z614⟩,⟨(R u96 Z1547 96),(R Z5879 u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),(R Z6811 u41 41),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z7523,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5207,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R u112 Z2472 112),(R Z6965 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3525,(R Z7662 u85 85),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R (R Z7752 u41 41) u59 59) u123 123),(R u65 Z24 65)⟩,⟨(R Z931 u81 81),Z5261,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1808,Z6182,Z1808,Z1808⟩,⟨(R u113 Z2516 113),(R Z7004 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4536,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1139,Z5463,Z1139,Z1139⟩,⟨Z1962,Z6420,Z1962,Z1962⟩,⟨Z2779,Z7205,Z2779,Z2779⟩⟩,⟨⟨Z501,Z4860,Z501,Z501⟩,⟨(R u122 Z1348 122),Z5728,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6676,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R Z3078 u58 58),(R Z7399 u85 85),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z667 u73 73),Z5088,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z5998,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R Z6863 u41 41),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,Z7552,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R (R (R Z7801 u41 41) u59 59) u123 123),(R u65 Z64 65)⟩,⟨(R Z984 u81 81),Z5303,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z6272,Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z7041 u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z4749,Z320,Z320⟩,⟨Z1180,Z5534,Z1180,Z1180⟩,⟨Z2002,(R Z6472 u85 85),Z2002,Z2002⟩,⟨Z2819,(R (R (R Z7236 u59 59) u85 85) u123 123),Z2819,Z2819⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4912,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5784,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2184,Z6738,Z2184,Z2184⟩,⟨(R Z3184 u58 58),(R (R (R Z7432 u59 59) u85 85) u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z716,Z5139,Z716,Z716⟩,⟨(R u96 Z1646 96),(R Z6042 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),(R (R Z6905 u70 70) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3449,Z7591,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨Z1023,Z5357,Z1023,Z1023⟩,⟨Z1871,(R Z6322 u41 41),Z1871,Z1871⟩,⟨Z2671,Z7099,Z2671,Z2671⟩⟩,⟨⟨Z352,Z4776,Z352,Z352⟩,⟨(R u32 Z1210 32),Z5562,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,(R (R Z6564 u59 59) u123 123),Z2024,Z2024⟩,⟨Z2840,(R (R Z7285 u59 59) u123 123),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4937,Z565,Z565⟩,⟨(R u89 Z1504 89),Z5849,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2248 48),(R Z6781 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7495,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z749,Z5186,Z749,Z749⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6080 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),(R Z6949 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,(R (R Z7628 u59 59) u123 123),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3862,Z181,Z181⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5413,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1920,Z6370,Z1920,Z1920⟩,⟨Z2749,(R Z7153 u41 41),Z2749,Z2749⟩⟩,⟨⟨(R Z403 u70 70),Z4811,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u89 Z1281 89),Z5671,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2064 112),Z6612,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,(R (R (R Z7341 u59 59) u85 85) u123 123),Z2892,Z2892⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R u96 Z1557 96),(R Z5907 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),(R Z6819 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z7527,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5214,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1760,Z6130,Z1760,Z1760⟩,⟨(R u112 Z2476 112),(R (R Z6972 u70 70) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3543,(R (R Z7668 u41 41) u85 85),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z7759,Z35⟩,⟨Z936,Z5265,Z936,Z936⟩,⟨Z1814,Z6196,Z1814,Z1814⟩,⟨(R u113 Z2551 113),(R Z7010 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z4734,Z262,Z262⟩,⟨(R (R Z1145 u70 70) u85 85),Z5479,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1974 u70 70),Z6432,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2783,(R (R Z7213 u59 59) u123 123),Z2783,Z2783⟩⟩,⟨⟨Z505,Z4870,Z505,Z505⟩,⟨(R u89 Z1388 89),Z5743,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u122 Z2165 122),(R Z6713 u70 70),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3103 u123 123),Z7407,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z676,Z5094,Z676,Z676⟩,⟨(R u96 Z1606 96),Z6008,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z6874,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3417,(R (R Z7559 u59 59) u123 123),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7810 u59 59) u123 123),(R u65 Z71 65)⟩,⟨Z989,Z5308,Z989,Z989⟩,⟨Z1851,Z6294,Z1851,Z1851⟩,⟨Z2645,Z7064,Z2645,Z2645⟩⟩,⟨⟨Z329,Z4754,Z329,Z329⟩,⟨Z1192,Z5539,Z1192,Z1192⟩,⟨Z2010,(R Z6480 u85 85),Z2010,Z2010⟩,⟨Z2827,Z7251,Z2827,Z2827⟩⟩,⟨⟨Z544,Z4919,Z544,Z544⟩,⟨(R u96 Z1445 96),Z5791,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,(R (R Z6746 u59 59) u123 123),Z2219,Z2219⟩,⟨(R Z3208 u125 125),(R (R Z7451 u59 59) u123 123),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z723 u70 70),Z5145,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1650 96),(R Z6050 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),(R (R Z6910 u41 41) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,Z7599,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3824,Z160,Z160⟩,⟨Z1031,Z5363,Z1031,Z1031⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6330,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2675,(R Z7108 u85 85),Z2675,Z2675⟩⟩,⟨⟨Z357,Z4785,Z357,Z357⟩,⟨(R u32 Z1219 32),Z5577,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6578,Z2028,Z2028⟩,⟨Z2866,(R Z7308 u85 85),Z2866,Z2866⟩⟩,⟨⟨Z579,Z4952,Z579,Z579⟩,⟨(R u32 Z1523 32),Z5864,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6798,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,(R Z7502 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z768,Z5193,Z768,Z768⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6088 u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6953 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3510,(R Z7647 u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1098,Z5420,Z1098,Z1098⟩,⟨Z1928,Z6380,Z1928,Z1928⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7161 u59 59) u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z470,Z4817,Z470,Z470⟩,⟨Z1307,Z5697,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R (R Z6624 u59 59) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2989 122),(R (R Z7360 u59 59) u123 123),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5053,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5958,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,(R Z6823 u85 85),Z2326,Z2326⟩,⟨Z3351,Z7534,Z3351,Z3351⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5225,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R (R Z6976 u70 70) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,(R Z7674 u85 85),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,Z7771,(R u1 Z39 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5272,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z6210,Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R (R Z7017 u41 41) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z4739,Z267,Z267⟩,⟨Z1151,Z5494,Z1151,Z1151⟩,⟨Z1981,(R (R Z6444 u59 59) u123 123),Z1981,Z1981⟩,⟨Z2787,Z7221,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u73 73),Z4902,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1400 89),Z5747,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2169,(R (R Z6719 u70 70) u85 85),Z2169,Z2169⟩,⟨(R u61 (R u57 Z3111 57) 61),Z7417,(R u61 (R u57 Z3111 57) 61),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨Z680,Z5104,Z680,Z680⟩,⟨(R u32 Z1632 32),Z6016,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),(R Z6891 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R Z7570 u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R (R Z7825 u41 41) u59 59) u123 123),(R u65 Z117 65)⟩,⟨Z1005,Z5317,Z1005,Z1005⟩,⟨Z1856,(R Z6302 u85 85),Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7083 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z341,Z4762,Z341,Z341⟩,⟨(R Z1196 u85 85),Z5547,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2016,Z6536,Z2016,Z2016⟩,⟨Z2831,(R (R Z7263 u59 59) u123 123),Z2831,Z2831⟩⟩,⟨⟨Z548,Z4923,Z548,Z548⟩,⟨(R u96 Z1452 96),Z5809,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z6755,Z2230,Z2230⟩,⟨(R Z3261 u125 125),(R Z7469 u41 41),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z737,Z5156,Z737,Z737⟩,⟨(R u96 Z1654 96),(R Z6062 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),(R Z6923 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z7608,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3828,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1038,Z5371,Z1038,Z1038⟩,⟨Z1901,(R (R Z6342 u59 59) u123 123),Z1901,Z1901⟩,⟨Z2679,(R Z7130 u41 41),Z2679,Z2679⟩⟩,⟨⟨Z377,Z4799,Z377,Z377⟩,⟨(R u96 Z1235 96),Z5582,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z6586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2872,(R Z7320 u85 85),Z2872,Z2872⟩⟩,⟨⟨Z593,Z4960,Z593,Z593⟩,⟨(R u32 Z1533 32),Z5870,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R (R Z6804 u59 59) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,(R Z7506 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z775,Z5202,Z775,Z775⟩,⟨Z1750,Z6104,Z1750,Z1750⟩,⟨(R u48 Z2461 48),(R (R Z6959 u70 70) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3519,(R Z7654 u85 85),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z189,Z3878,Z189,Z189⟩,⟨Z1103,Z5427,Z1103,Z1103⟩,⟨Z1934,(R (R Z6396 u59 59) u123 123),Z1934,Z1934⟩,⟨Z2764,Z7178,Z2764,Z2764⟩⟩,⟨⟨Z478,Z4822,Z478,Z478⟩,⟨(R u89 Z1336 89),Z5707,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2079,(R Z6636 u41 41),Z2079,Z2079⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7373,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z652,Z5059,Z652,Z652⟩,⟨(R u32 Z1577 32),Z5970,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,Z6842,Z2334,Z2334⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩,⟨⟨Z920,Z5233,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6152,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6992 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,(R (R (R Z7683 u59 59) u85 85) u123 123),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7746 u59 59) u123 123),(R u65 Z19 65)⟩,⟨Z926,Z5258,Z926,Z926⟩,⟨Z1799,Z6174,Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R (R (R Z6999 u59 59) u70 70) u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4236,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1119,Z5459,Z1119,Z1119⟩,⟨Z1955,Z6414,Z1955,Z1955⟩,⟨Z2774,(R (R Z7200 u59 59) u123 123),Z2774,Z2774⟩⟩,⟨⟨Z498,Z4853,Z498,Z498⟩,⟨(R u89 Z1341 89),Z5721,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6660,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3052,(R (R Z7386 u59 59) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z664,Z5072,Z664,Z664⟩,⟨(R u96 Z1599 96),Z5992,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u125 125),(R (R Z6854 u59 59) u123 123),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,(R Z7547 u41 41),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7789 u59 59) u123 123),(R u1 Z44 1)⟩,⟨Z972,Z5290,Z972,Z972⟩,⟨Z1834,(R (R Z6228 u59 59) u123 123),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R (R Z7029 u59 59) u70 70) u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z4745,Z308,Z308⟩,⟨Z1165,Z5507,Z1165,Z1165⟩,⟨Z1994,(R Z6462 u85 85),Z1994,Z1994⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7229 u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z4907,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5764,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2178 122),(R Z6727 u70 70),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u61 Z3121 61),(R Z7428 u85 85),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z703,Z5116,Z703,Z703⟩,⟨(R u96 Z1643 96),(R Z6034 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6899 u59 59) u70 70) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3445,(R (R (R Z7576 u59 59) u85 85) u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,Z5336,Z1019,Z1019⟩,⟨Z1866,Z6316,Z1866,Z1866⟩,⟨Z2664,Z7091,Z2664,Z2664⟩⟩,⟨⟨Z349,Z4773,Z349,Z349⟩,⟨Z1201,Z5558,Z1201,Z1201⟩,⟨Z2021,Z6552,Z2021,Z2021⟩,⟨Z2837,(R (R (R Z7276 u41 41) u59 59) u123 123),Z2837,Z2837⟩⟩,⟨⟨(R Z561 u73 73),Z4932,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1480,Z5834,Z1480,Z1480⟩,⟨(R Z2239 u123 123),Z6769,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7491,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z745,Z5183,Z745,Z745⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6074 u41 41) u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2428 112),(R (R (R Z6944 u59 59) u70 70) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3495,(R (R Z7621 u59 59) u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3859,Z178,Z178⟩,⟨(R (R Z1063 u5 5) u17 17),Z5381,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1912,(R Z6356 u85 85),Z1912,Z1912⟩,⟨(R (R Z2731 u85 85) u125 125),(R (R Z7143 u59 59) u123 123),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z389,Z4805,Z389,Z389⟩,⟨(R u96 Z1244 96),Z5638,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z6606,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2882,(R Z7334 u85 85),Z2882,Z2882⟩⟩,⟨⟨Z616,Z4974,Z616,Z616⟩,⟨(R u96 Z1548 96),Z5883,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z6813,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R Z7524 u41 41),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5208,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨(R u112 Z2473 112),(R Z6966 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3528,(R Z7663 u85 85),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7754,(R u65 Z27 65)⟩,⟨(R Z932 u81 81),Z5262,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1809,Z6184,Z1809,Z1809⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7005 u70 70),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z258,Z4720,Z258,Z258⟩,⟨(R (R Z1142 u70 70) u85 85),Z5464,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1971,(R Z6422 u41 41),Z1971,Z1971⟩,⟨Z2780,Z7206,Z2780,Z2780⟩⟩,⟨⟨Z502,Z4865,Z502,Z502⟩,⟨(R u122 Z1351 122),Z5730,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z6684 u59 59) u123 123),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u122 Z3092 122),Z7401,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z669 u73 73),Z5091,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6002 u41 41),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R Z6864 u41 41),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,Z7553,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7803,(R u65 Z65 65)⟩,⟨(R Z985 u81 81),Z5304,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,Z6280,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7043,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4750,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1181,Z5536,Z1181,Z1181⟩,⟨Z2004,(R Z6474 u85 85),Z2004,Z2004⟩,⟨Z2821,Z7248,Z2821,Z2821⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4914,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5785,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z6739,Z2189,Z2189⟩,⟨(R u122 Z3201 122),Z7444,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R Z719 u70 70),Z5141,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1647 96),(R Z6044 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R Z6907 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,Z7592,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z152,Z3820,Z152,Z152⟩,⟨Z1025,Z5359,Z1025,Z1025⟩,⟨Z1873,(R Z6324 u41 41),Z1873,Z1873⟩,⟨Z2672,Z7102,Z2672,Z2672⟩⟩,⟨⟨Z353,Z4779,Z353,Z353⟩,⟨(R u32 Z1215 32),Z5563,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6570,Z2025,Z2025⟩,⟨Z2841,(R (R Z7288 u59 59) u123 123),Z2841,Z2841⟩⟩,⟨⟨Z567,Z4938,Z567,Z567⟩,⟨(R (R Z1516 u85 85) u125 125),Z5852,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u48 Z2253 48),Z6784,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7496,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z761,Z5189,Z761,Z761⟩,⟨Z1712,(R Z6082 u70 70),Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z6950 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,(R Z7643 u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z182,Z3863,Z182,Z182⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5414,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1922,Z6372,Z1922,Z1922⟩,⟨Z2750,(R Z7154 u41 41),Z2750,Z2750⟩⟩,⟨⟨Z404,Z4812,Z404,Z404⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5679,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6614,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2984 122),(R Z7355 u41 41),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z622,Z5030,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5919,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R Z6820 u85 85),Z2295,Z2295⟩,⟨Z3335,(R (R Z7529 u59 59) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1761,Z6134,Z1761,Z1761⟩,⟨(R u112 Z2477 112),(R (R Z6973 u70 70) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3566,(R (R Z7669 u41 41) u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R (R Z7761 u59 59) u123 123),(R u1 Z36 1)⟩,⟨(R (R Z957 u3 3) u17 17),Z5266,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z6198,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R Z7012 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z4735,Z263,Z263⟩,⟨(R (R Z1146 u70 70) u85 85),Z5480,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1975 u70 70),Z6434,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2784,(R Z7215 u85 85),Z2784,Z2784⟩⟩,⟨⟨(R Z506 u73 73),Z4871,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1389 89),Z5744,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2166,(R Z6714 u70 70),Z2166,Z2166⟩,⟨(R u61 (R u57 Z3106 57) 61),(R (R Z7409 u59 59) u123 123),(R u61 (R u57 Z3106 57) 61),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨Z677,Z5097,Z677,Z677⟩,⟨(R u96 Z1607 96),Z6010,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R (R Z6876 u59 59) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3418,(R (R Z7562 u59 59) u123 123),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3760,(R (R Z7813 u59 59) u123 123),(R Z87 u70 70)⟩,⟨Z992,Z5309,Z992,Z992⟩,⟨Z1852,Z6296,Z1852,Z1852⟩,⟨Z2646,(R (R Z7066 u59 59) u123 123),Z2646,Z2646⟩⟩,⟨⟨Z330,Z4757,Z330,Z330⟩,⟨Z1193,Z5540,Z1193,Z1193⟩,⟨Z2013,(R (R (R Z6486 u59 59) u85 85) u123 123),Z2013,Z2013⟩,⟨Z2828,Z7253,Z2828,Z2828⟩⟩,⟨⟨Z545,Z4920,Z545,Z545⟩,⟨(R u96 Z1446 96),Z5792,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,Z6750,Z2224,Z2224⟩,⟨(R u61 Z3225 61),Z7455,(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨Z724,Z5146,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z6052 u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),(R Z6913 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,Z7600,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,⟨Z1034,Z5368,Z1034,Z1034⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6332,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2676,(R Z7110 u85 85),Z2676,Z2676⟩⟩,⟨⟨Z359,Z4790,Z359,Z359⟩,⟨(R u32 Z1221 32),Z5579,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z6580,Z2029,Z2029⟩,⟨Z2867,Z7310,Z2867,Z2867⟩⟩,⟨⟨Z588,Z4956,Z588,Z588⟩,⟨(R u32 Z1530 32),Z5865,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),(R Z6799 u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,(R Z7503 u85 85),Z3319,Z3319⟩⟩,⟨⟨Z771,Z5194,Z771,Z771⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6094 u59 59) u70 70) u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6954 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3512,(R Z7648 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z186,Z3874,Z186,Z186⟩,⟨Z1100,Z5422,Z1100,Z1100⟩,⟨Z1930,Z6384,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7165 u59 59) u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4818,Z471,Z471⟩,⟨Z1321,Z5701,Z1321,Z1321⟩,⟨(R u112 Z2073 112),(R Z6630 u41 41),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2991 122),Z7365,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5056,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5960,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,(R Z6825 u85 85),Z2328,Z2328⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5227,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6142 u41 41),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z6977 u70 70) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,(R (R (R Z7676 u59 59) u85 85) u123 123),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3670,Z7772,(R u1 Z40 1)⟩,⟨Z967,Z5274,Z967,Z967⟩,⟨Z1820,Z6212,Z1820,Z1820⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R (R (R Z7020 u41 41) u59 59) u70 70) u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R Z268 u5 5),Z4741,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1160,Z5499,Z1160,Z1160⟩,⟨Z1988,(R Z6454 u85 85),Z1988,Z1988⟩,⟨Z2795,Z7222,Z2795,Z2795⟩⟩,⟨⟨(R Z510 u73 73),Z4903,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1403,Z5748,Z1403,Z1403⟩,⟨(R u122 Z2170 122),(R Z6721 u70 70),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u61 (R u57 Z3112 57) 61),Z7418,(R u61 (R u57 Z3112 57) 61),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨Z689,Z5106,Z689,Z689⟩,⟨(R u32 Z1633 32),(R (R Z6022 u59 59) u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),(R Z6892 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R (R Z7571 u41 41) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R (R (R Z7828 u41 41) u59 59) u123 123),(R u65 Z118 65)⟩,⟨Z1014,Z5318,Z1014,Z1014⟩,⟨Z1858,(R Z6304 u85 85),Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),Z7085,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z4767,Z342,Z342⟩,⟨(R Z1197 u85 85),Z5548,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2017,Z6538,Z2017,Z2017⟩,⟨Z2832,Z7266,Z2832,Z2832⟩⟩,⟨⟨Z557,Z4926,Z557,Z557⟩,⟨(R u96 Z1456 96),Z5813,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z6756,Z2233,Z2233⟩,⟨(R Z3262 u123 123),(R (R (R Z7472 u41 41) u59 59) u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z739,Z5157,Z739,Z739⟩,⟨(R u96 Z1655 96),(R Z6064 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6930 u59 59) u70 70) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R (R Z7610 u59 59) u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3829,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1039,Z5372,Z1039,Z1039⟩,⟨Z1905,(R (R Z6344 u59 59) u123 123),Z1905,Z1905⟩,⟨Z2680,Z7131,Z2680,Z2680⟩⟩,⟨⟨Z378,Z4801,Z378,Z378⟩,⟨(R u96 Z1236 96),Z5583,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z6588,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2873,Z7322,Z2873,Z2873⟩⟩,⟨⟨Z600,Z4961,Z600,Z600⟩,⟨(R u32 Z1534 32),Z5871,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R Z6806 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R Z7507 u85 85),Z3323,Z3323⟩⟩,⟨⟨Z777,Z5203,Z777,Z777⟩,⟨Z1751,Z6108,Z1751,Z1751⟩,⟨(R u48 Z2462 48),(R Z6961 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3521,(R Z7655 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z190,Z3879,Z190,Z190⟩,⟨Z1105,Z5429,Z1105,Z1105⟩,⟨Z1943,(R Z6402 u85 85),Z1943,Z1943⟩,⟨Z2768,(R (R Z7186 u59 59) u123 123),Z2768,Z2768⟩⟩,⟨⟨(R Z480 u9 9),Z4824,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5712,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2110,(R Z6640 u41 41),Z2110,Z2110⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7375 u59 59) u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z653,Z5062,Z653,Z653⟩,⟨(R u32 Z1578 32),Z5974,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,Z6844,Z2336,Z2336⟩,⟨Z3378,Z7541,Z3378,Z3378⟩⟩,⟨⟨Z921,Z5234,Z921,Z921⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6154,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6993 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3632,(R (R Z7739 u59 59) u123 123),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7748 u41 41),(R u65 Z20 65)⟩,⟨Z929,Z5259,Z929,Z929⟩,⟨Z1800,Z6176,Z1800,Z1800⟩,⟨(R u113 Z2511 113),(R Z7001 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4392,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,Z5460,Z1121,Z1121⟩,⟨Z1956,Z6416,Z1956,Z1956⟩,⟨Z2775,Z7202,Z2775,Z2775⟩⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5723,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2136,(R (R Z6668 u59 59) u123 123),Z2136,Z2136⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7390 u59 59) u123 123),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R Z665 u73 73),Z5077,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z5994,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u125 125),Z6859,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3393,(R Z7548 u41 41),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R (R Z7792 u59 59) u123 123),(R u1 Z45 1)⟩,⟨Z980,Z5293,Z980,Z980⟩,⟨Z1844,(R Z6246 u85 85),Z1844,Z1844⟩,⟨(R u113 Z2605 113),(R (R (R Z7032 u59 59) u70 70) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z4746,Z309,Z309⟩,⟨Z1167,Z5508,Z1167,Z1167⟩,⟨Z1996,(R (R Z6466 u41 41) u85 85),Z1996,Z1996⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7230 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4910,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5765,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2179 122),(R (R (R Z6729 u59 59) u70 70) u123 123),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u61 (R u57 Z3124 57) 61),(R Z7429 u85 85),(R u61 (R u57 Z3124 57) 61),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨Z704,Z5137,Z704,Z704⟩,⟨(R u96 Z1644 96),(R Z6036 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R Z6903 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3446,Z7588,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,Z5337,Z1021,Z1021⟩,⟨Z1869,Z6318,Z1869,Z1869⟩,⟨Z2666,(R (R Z7093 u59 59) u123 123),Z2666,Z2666⟩⟩,⟨⟨Z350,Z4774,Z350,Z350⟩,⟨(R u32 Z1203 32),Z5560,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2022,Z6556,Z2022,Z2022⟩,⟨Z2838,Z7279,Z2838,Z2838⟩⟩,⟨⟨(R Z562 u73 73),Z4933,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u61 Z1486 61),Z5836,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R Z2240 u123 123),Z6771,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7492,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z5184,Z747,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6076 u41 41) u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2429 112),(R Z6946 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3496,Z7623,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z179,Z3860,Z179,Z179⟩,⟨(R (R Z1064 u17 17) u53 53),Z5393,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1918,Z6362,Z1918,Z1918⟩,⟨Z2734,(R (R Z7150 u59 59) u123 123),Z2734,Z2734⟩⟩,⟨⟨Z398,Z4807,Z398,Z398⟩,⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),Z6608,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2890,(R Z7337 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z617,Z4993,Z617,Z617⟩,⟨(R u96 Z1549 96),Z5895,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z6814,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,Z7525,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5211,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1757,Z6120,Z1757,Z1757⟩,⟨(R u112 Z2474 112),(R Z6967 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3531,(R (R (R Z7665 u59 59) u85 85) u123 123),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z7755,(R u65 Z30 65)⟩,⟨(R Z933 u81 81),Z5263,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1812,(R Z6186 u85 85),Z1812,Z1812⟩,⟨(R u113 Z2549 113),(R (R (R Z7007 u59 59) u70 70) u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z259,Z4732,Z259,Z259⟩,⟨(R Z1143 u85 85),Z5473,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1972 u70 70),Z6426,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2781,(R Z7208 u41 41),Z2781,Z2781⟩⟩,⟨⟨Z503,Z4867,Z503,Z503⟩,⟨(R u122 Z1353 122),Z5731,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2162 u58 58),(R (R Z6694 u59 59) u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3093 122),(R Z7404 u41 41),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R Z670 u73 73),Z5092,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),(R Z6004 u41 41),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z6867 u41 41) u59 59) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R (R Z7555 u59 59) u123 123),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7804,(R u65 Z69 65)⟩,⟨(R Z986 u81 81),Z5305,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,(R (R Z6286 u59 59) u123 123),Z1848,Z1848⟩,⟨(R Z2626 u123 123),(R (R Z7051 u59 59) u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4751,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1184,Z5537,Z1184,Z1184⟩,⟨Z2007,(R Z6476 u85 85),Z2007,Z2007⟩,⟨Z2822,Z7249,Z2822,Z2822⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4915,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5787,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2207,(R Z6741 u41 41),Z2207,Z2207⟩,⟨(R u122 Z3202 122),(R Z7446 u41 41),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z720,Z5143,Z720,Z720⟩,⟨(R u96 Z1648 96),(R Z6046 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R Z6908 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,Z7593,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3821,Z158,Z158⟩,⟨Z1028,Z5360,Z1028,Z1028⟩,⟨(R (R Z1893 u5 5) u33 33),Z6326,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2673,Z7103,Z2673,Z2673⟩⟩,⟨⟨Z354,Z4782,Z354,Z354⟩,⟨(R u32 Z1216 32),Z5564,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,Z6572,Z2026,Z2026⟩,⟨Z2864,Z7293,Z2864,Z2864⟩⟩,⟨⟨Z568,Z4940,Z568,Z568⟩,⟨(R u32 Z1521 32),Z5859,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R (R Z6791 u59 59) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7497,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z765,Z5191,Z765,Z765⟩,⟨Z1723,(R Z6084 u70 70),Z1723,Z1723⟩,⟨(R u112 Z2433 112),(R Z6951 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,(R Z7644 u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,⟨Z1095,Z5416,Z1095,Z1095⟩,⟨Z1923,(R Z6374 u41 41),Z1923,Z1923⟩,⟨Z2754,(R (R (R Z7156 u41 41) u59 59) u123 123),Z2754,Z2754⟩⟩,⟨⟨(R Z405 u70 70),Z4815,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5692,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6616,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2985 122),Z7356,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z628,Z5035,Z628,Z628⟩,⟨(R u96 Z1559 96),(R Z5954 u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u61 Z2305 61),(R Z6821 u85 85),(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3337,Z7531,Z3337,Z3337⟩⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,⟨(R u112 Z2478 112),(R (R Z6974 u70 70) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R (R (R (R Z7671 u41 41) u59 59) u85 85) u123 123),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3665,(R (R Z7764 u59 59) u123 123),(R u1 Z37 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5267,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1817,Z6202,Z1817,Z1817⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R (R Z7014 u59 59) u70 70) u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z264,Z4736,Z264,Z264⟩,⟨(R Z1147 u70 70),Z5484,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1976 u70 70),Z6436,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2785,Z7217,Z2785,Z2785⟩⟩,⟨⟨(R Z507 u73 73),Z4889,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1397 89),Z5745,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2167,(R Z6717 u70 70),Z2167,Z2167⟩,⟨(R u61 Z3108 61),Z7413,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z678,Z5100,Z678,Z678⟩,⟨(R u32 Z1628 32),Z6012,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),(R (R Z6879 u59 59) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R Z7568 u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7818 u41 41),(R u65 Z115 65)⟩,⟨Z993,Z5311,Z993,Z993⟩,⟨Z1853,Z6298,Z1853,Z1853⟩,⟨Z2647,Z7068,Z2647,Z2647⟩⟩,⟨⟨Z335,Z4758,Z335,Z335⟩,⟨Z1194,Z5541,Z1194,Z1194⟩,⟨Z2014,(R (R (R Z6488 u59 59) u85 85) u123 123),Z2014,Z2014⟩,⟨Z2829,(R (R Z7255 u59 59) u123 123),Z2829,Z2829⟩⟩,⟨⟨Z546,Z4921,Z546,Z546⟩,⟨(R u96 Z1450 96),Z5794,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z6751,Z2226,Z2226⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7459 u59 59) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z735,Z5147,Z735,Z735⟩,⟨(R u96 Z1652 96),(R (R Z6054 u70 70) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6915 u59 59) u70 70) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,Z7601,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3826,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1036,Z5369,Z1036,Z1036⟩,⟨Z1899,Z6334,Z1899,Z1899⟩,⟨Z2677,(R Z7112 u85 85),Z2677,Z2677⟩⟩,⟨⟨Z360,Z4794,Z360,Z360⟩,⟨(R u96 Z1229 96),Z5580,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6582,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2869,Z7314,Z2869,Z2869⟩⟩,⟨⟨Z590,Z4957,Z590,Z590⟩,⟨(R u32 Z1531 32),Z5868,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6800,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,(R Z7504 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z773,Z5196,Z773,Z773⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6096 u59 59) u70 70) u123 123),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6955 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3514,(R (R (R Z7650 u59 59) u85 85) u123 123),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z1101,Z5423,Z1101,Z1101⟩,⟨Z1931,Z6388,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7168 u59 59) u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4819,Z472,Z472⟩,⟨(R Z1333 u58 58),Z5704,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2074 112),(R Z6632 u41 41),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2992 122),(R (R Z7368 u59 59) u123 123),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5057,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5962,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R (R (R Z6827 u59 59) u85 85) u123 123),Z2330,Z2330⟩,⟨Z3359,(R (R Z7537 u59 59) u123 123),Z3359,Z3359⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5230,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6146,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),(R (R Z6978 u70 70) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3618,(R Z7678 u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3675,(R (R Z7774 u59 59) u123 123),(R u1 Z41 1)⟩,⟨Z969,Z5277,Z969,Z969⟩,⟨Z1821,Z6216,Z1821,Z1821⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7022 u70 70),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨(R Z270 u5 5),Z4742,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1161,Z5501,Z1161,Z1161⟩,⟨Z1989,(R Z6456 u85 85),Z1989,Z1989⟩,⟨Z2796,Z7223,Z2796,Z2796⟩⟩,⟨⟨Z512,Z4904,Z512,Z512⟩,⟨(R Z1411 u123 123),Z5749,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2171,(R Z6722 u70 70),Z2171,Z2171⟩,⟨(R u61 Z3115 61),Z7419,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z694,Z5107,Z694,Z694⟩,⟨(R u32 Z1636 32),(R (R Z6024 u59 59) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),(R (R Z6894 u41 41) u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R Z7572 u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R (R Z7835 u59 59) u123 123),(R u65 Z125 65)⟩,⟨Z1015,Z5329,Z1015,Z1015⟩,⟨Z1860,Z6310,Z1860,Z1860⟩,⟨Z2661,(R Z7088 u41 41),Z2661,Z2661⟩⟩,⟨⟨Z344,Z4768,Z344,Z344⟩,⟨(R Z1198 u85 85),Z5550,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2018,Z6546,Z2018,Z2018⟩,⟨Z2834,Z7268,Z2834,Z2834⟩⟩,⟨⟨Z558,Z4928,Z558,Z558⟩,⟨(R u96 Z1457 96),Z5816,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u123 123),Z6758,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3264,(R (R Z7477 u59 59) u123 123),Z3264,Z3264⟩⟩,⟨⟨Z740,Z5160,Z740,Z740⟩,⟨(R u96 Z1656 96),(R Z6066 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R Z6933 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,(R Z7612 u41 41),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1040,Z5374,Z1040,Z1040⟩,⟨Z1906,Z6350,Z1906,Z1906⟩,⟨(R u113 Z2708 113),Z7133,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z379,Z4802,Z379,Z379⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R (R Z6594 u59 59) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2876,Z7323,Z2876,Z2876⟩⟩,⟨⟨Z612,Z4965,Z612,Z612⟩,⟨(R u32 Z1535 32),Z5872,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z6808,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R Z7508 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5204,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1752,Z6110,Z1752,Z1752⟩,⟨(R u48 Z2465 48),(R Z6962 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3522,(R (R (R Z7658 u59 59) u85 85) u123 123),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z191,Z3881,Z191,Z191⟩,⟨Z1107,Z5430,Z1107,Z1107⟩,⟨Z1950,(R Z6404 u85 85),Z1950,Z1950⟩,⟨Z2769,Z7188,Z2769,Z2769⟩⟩,⟨⟨(R Z483 u9 9),Z4825,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1338 89),Z5713,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2130 u121 121),(R (R (R Z6646 u41 41) u59 59) u123 123),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7378 u41 41),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z654,Z5064,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5978,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,(R (R Z6846 u59 59) u123 123),Z2339,Z2339⟩,⟨Z3380,Z7542,Z3380,Z3380⟩⟩,⟨⟨Z922,Z5236,Z922,Z922⟩,⟨Z1796,Z6156,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R (R Z6994 u41 41) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3633,(R Z7741 u41 41),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7749 u41 41),(R u65 Z23 65)⟩,⟨(R Z930 u81 81),Z5260,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1801,Z6178,Z1801,Z1801⟩,⟨(R u113 Z2513 113),(R (R Z7002 u41 41) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4512,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1134,Z5462,Z1134,Z1134⟩,⟨Z1958,Z6418,Z1958,Z1958⟩,⟨Z2776,(R Z7203 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z500,Z4859,Z500,Z500⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5727,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2154,Z6674,Z2154,Z2154⟩,⟨(R Z3077 u59 59),(R (R Z7393 u59 59) u123 123),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z666 u73 73),Z5087,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),Z5996,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u125 125),(R (R Z6861 u59 59) u123 123),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3394,(R (R (R Z7550 u41 41) u59 59) u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R Z7797 u41 41),(R u65 Z63 65)⟩,⟨(R Z983 u81 81),Z5298,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z6262,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z7039,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,Z4747,Z310,Z310⟩,⟨Z1173,Z5524,Z1173,Z1173⟩,⟨Z1997,(R Z6470 u85 85),Z1997,Z1997⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7232 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4911,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5767,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2182 122),(R Z6736 u85 85),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3158,(R Z7430 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z707,Z5138,Z707,Z707⟩,⟨(R u96 Z1645 96),(R Z6040 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R Z6904 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3447,(R Z7590 u41 41),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,Z5353,Z1022,Z1022⟩,⟨Z1870,Z6320,Z1870,Z1870⟩,⟨Z2670,Z7097,Z2670,Z2670⟩⟩,⟨⟨Z351,Z4775,Z351,Z351⟩,⟨(R u32 Z1209 32),Z5561,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,(R (R Z6562 u59 59) u123 123),Z2023,Z2023⟩,⟨Z2839,(R (R Z7281 u59 59) u123 123),Z2839,Z2839⟩⟩,⟨⟨(R Z564 u73 73),Z4936,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1498 89),Z5837,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2241 u123 123),Z6780,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7494 u41 41),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z748,Z5185,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6078 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2430 112),(R (R Z6947 u70 70) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3498,(R (R Z7625 u59 59) u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5394,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1919,Z6366,Z1919,Z1919⟩,⟨Z2748,(R Z7152 u41 41),Z2748,Z2748⟩⟩,⟨⟨(R Z401 u70 70),Z4808,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1247 96),Z5652,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),Z6610,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2891,(R Z7339 u85 85),Z2891,Z2891⟩⟩,⟨⟨Z618,Z5001,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5903,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),(R (R Z6816 u59 59) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z7526,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5213,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1759,(R Z6122 u85 85),Z1759,Z1759⟩,⟨(R u112 Z2475 112),(R (R (R Z6969 u59 59) u70 70) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,(R (R Z7667 u41 41) u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3656,(R (R Z7757 u59 59) u123 123),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z934 u81 81),Z5264,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1813,(R Z6188 u85 85),Z1813,Z1813⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z7009 u41 41) u70 70),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z261,Z4733,Z261,Z261⟩,⟨(R (R Z1144 u70 70) u85 85),Z5476,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z1973 u70 70),Z6428,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2782,Z7209,Z2782,Z2782⟩⟩,⟨⟨Z504,Z4868,Z504,Z504⟩,⟨Z1360,Z5733,Z1360,Z1360⟩,⟨Z2164,(R (R Z6696 u59 59) u123 123),Z2164,Z2164⟩,⟨(R u122 Z3094 122),Z7405,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨(R u96 Z1605 96),Z6006,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R (R Z6872 u59 59) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,Z7557,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7806 u59 59) u123 123),(R u65 Z70 65)⟩,⟨(R Z988 u81 81),Z5306,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,(R (R Z6288 u59 59) u123 123),Z1850,Z1850⟩,⟨Z2628,Z7054,Z2628,Z2628⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4752,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1191,Z5538,Z1191,Z1191⟩,⟨Z2009,(R Z6478 u85 85),Z2009,Z2009⟩,⟨Z2823,(R Z7250 u41 41),Z2823,Z2823⟩⟩,⟨⟨Z543,Z4916,Z543,Z543⟩,⟨(R u96 Z1444 96),Z5788,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,Z6742,Z2217,Z2217⟩,⟨(R u122 Z3203 122),Z7449,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R Z721 u70 70),Z5144,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1649 96),(R Z6048 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z6909 u70 70),Z2401,Z2401⟩,⟨Z3454,(R (R Z7595 u59 59) u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z1030,Z5362,Z1030,Z1030⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6328,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2674,(R (R Z7105 u59 59) u123 123),Z2674,Z2674⟩⟩,⟨⟨Z356,Z4784,Z356,Z356⟩,⟨(R u32 Z1218 32),Z5565,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,(R Z6574 u41 41),Z2027,Z2027⟩,⟨Z2865,(R (R Z7305 u59 59) u123 123),Z2865,Z2865⟩⟩,⟨⟨Z569,Z4946,Z569,Z569⟩,⟨(R u32 Z1522 32),Z5862,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6796,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,(R (R Z7499 u59 59) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z767,Z5192,Z767,Z767⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6086 u70 70),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6952 u41 41) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3506,(R (R Z7645 u41 41) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨Z1096,Z5417,Z1096,Z1096⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),Z7158,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z459,Z4816,Z459,Z459⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5693,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R (R Z6622 u59 59) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2988 122),Z7358,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z634,Z5042,Z634,Z634⟩,⟨(R u96 Z1560 96),(R Z5956 u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u61 Z2315 61),(R (R Z6822 u41 41) u85 85),(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3339,(R Z7532 u41 41),Z3339,Z3339⟩⟩,⟨⟨(R Z904 u17 17),Z5224,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨(R u112 Z2479 112),(R (R (R Z6975 u41 41) u70 70) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,(R Z7673 u85 85),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,Z7770,(R u1 Z38 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5269,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z6206 u41 41),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R (R Z7016 u41 41) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z265,Z4737,Z265,Z265⟩,⟨Z1148,Z5487,Z1148,Z1148⟩,⟨Z1977,(R (R Z6442 u59 59) u123 123),Z1977,Z1977⟩,⟨Z2786,Z7218,Z2786,Z2786⟩⟩,⟨⟨(R Z508 u73 73),Z4900,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1398 89),Z5746,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u122 Z2168 122),(R Z6718 u70 70),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u61 Z3109 61),Z7414,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z679,Z5101,Z679,Z679⟩,⟨(R u32 Z1629 32),Z6014,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R Z6887 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R Z7569 u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R (R (R Z7821 u41 41) u59 59) u123 123),(R u65 Z116 65)⟩,⟨Z999,Z5312,Z999,Z999⟩,⟨Z1854,Z6300,Z1854,Z1854⟩,⟨Z2648,(R (R Z7080 u59 59) u123 123),Z2648,Z2648⟩⟩,⟨⟨Z336,Z4760,Z336,Z336⟩,⟨(R Z1195 u85 85),Z5543,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2015,Z6534,Z2015,Z2015⟩,⟨Z2830,Z7257,Z2830,Z2830⟩⟩,⟨⟨Z547,Z4922,Z547,Z547⟩,⟨(R u96 Z1451 96),Z5807,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,Z6754,Z2228,Z2228⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7466 u59 59) u123 123),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z736,Z5148,Z736,Z736⟩,⟨(R u96 Z1653 96),(R (R Z6056 u70 70) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),(R Z6922 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,(R (R Z7603 u59 59) u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3827,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1037,Z5370,Z1037,Z1037⟩,⟨Z1900,Z6336,Z1900,Z1900⟩,⟨Z2678,(R (R (R Z7116 u59 59) u85 85) u123 123),Z2678,Z2678⟩⟩,⟨⟨Z366,Z4796,Z366,Z366⟩,⟨(R u96 Z1232 96),Z5581,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6584,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2870,(R (R Z7318 u59 59) u123 123),Z2870,Z2870⟩⟩,⟨⟨Z591,Z4959,Z591,Z591⟩,⟨(R u32 Z1532 32),Z5869,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z6802,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,(R (R Z7505 u41 41) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z774,Z5197,Z774,Z774⟩,⟨Z1749,Z6102,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R (R (R Z6957 u59 59) u70 70) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3517,(R Z7652 u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z188,Z3877,Z188,Z188⟩,⟨Z1102,Z5426,Z1102,Z1102⟩,⟨Z1933,(R (R Z6394 u59 59) u123 123),Z1933,Z1933⟩,⟨Z2763,Z7174,Z2763,Z2763⟩⟩,⟨⟨Z475,Z4820,Z475,Z475⟩,⟨(R u89 Z1335 89),Z5706,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2076 112),(R Z6634 u41 41),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7371,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5058,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5964,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R Z6841 u41 41),Z2332,Z2332⟩,⟨Z3372,(R Z7539 u41 41),Z3372,Z3372⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5231,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6148,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R (R (R Z6980 u59 59) u70 70) u85 85) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3619,(R (R (R Z7680 u59 59) u85 85) u123 123),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3677,(R (R (R Z7780 u41 41) u59 59) u123 123),(R u1 Z42 1)⟩,⟨Z970,Z5280,Z970,Z970⟩,⟨Z1822,Z6218,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R (R (R Z7025 u59 59) u70 70) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u5 5),Z4743,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1162,Z5502,Z1162,Z1162⟩,⟨Z1990,(R Z6458 u85 85),Z1990,Z1990⟩,⟨Z2797,(R (R Z7225 u59 59) u123 123),Z2797,Z2797⟩⟩,⟨⟨Z518,Z4905,Z518,Z518⟩,⟨(R u32 Z1419 32),Z5751,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2172 122),(R (R Z6724 u41 41) u70 70),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u61 (R u57 Z3117 57) 61),(R (R Z7421 u59 59) u123 123),(R u61 (R u57 Z3117 57) 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨Z695,Z5110,Z695,Z695⟩,⟨(R u32 Z1638 32),(R Z6030 u70 70),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),(R Z6896 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z7573 u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,Z5330,Z1016,Z1016⟩,⟨Z1863,Z6312,Z1863,Z1863⟩,⟨Z2662,Z7089,Z2662,Z2662⟩⟩,⟨⟨Z347,Z4769,Z347,Z347⟩,⟨Z1199,Z5551,Z1199,Z1199⟩,⟨Z2019,Z6548,Z2019,Z2019⟩,⟨Z2835,(R (R Z7270 u59 59) u123 123),Z2835,Z2835⟩⟩,⟨⟨(R Z559 u73 73),Z4929,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1458 96),Z5832,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,(R (R Z6762 u59 59) u123 123),Z2237,Z2237⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7481 u59 59) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z741,Z5171,Z741,Z741⟩,⟨(R u96 Z1657 96),(R Z6070 u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),(R Z6936 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,(R (R (R Z7616 u41 41) u59 59) u123 123),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z176,Z3831,Z176,Z176⟩,⟨Z1041,Z5378,Z1041,Z1041⟩,⟨Z1907,Z6352,Z1907,Z1907⟩,⟨(R u113 Z2713 113),(R (R Z7135 u59 59) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z4803,Z385,Z385⟩,⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R (R Z6596 u59 59) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2878,Z7327,Z2878,Z2878⟩⟩,⟨⟨Z613,Z4969,Z613,Z613⟩,⟨(R u96 Z1546 96),Z5875,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z6809,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R (R (R Z7510 u59 59) u85 85) u123 123),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5205,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z6112,Z1753,Z1753⟩,⟨(R u48 Z2471 48),(R (R Z6964 u41 41) u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3524,(R Z7661 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z192,Z4148,Z192,Z192⟩,⟨Z1114,Z5453,Z1114,Z1114⟩,⟨Z1951,Z6410,Z1951,Z1951⟩,⟨Z2770,Z7189,Z2770,Z2770⟩⟩,⟨⟨(R Z484 u9 9),Z4848,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1339 89),Z5714,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R (R Z6648 u41 41) u59 59) u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R (R Z7381 u41 41) u59 59) u123 123),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z659,Z5065,Z659,Z659⟩,⟨(R u32 Z1580 32),(R Z5982 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2342 u125 125),Z6848,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,(R (R Z7544 u59 59) u123 123),Z3384,Z3384⟩⟩,⟨⟨Z923,Z5239,Z923,Z923⟩,⟨Z1797,(R (R Z6162 u59 59) u123 123),Z1797,Z1797⟩,⟨(R u113 Z2506 113),(R Z6996 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,Z7743,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34751 ok34751)
