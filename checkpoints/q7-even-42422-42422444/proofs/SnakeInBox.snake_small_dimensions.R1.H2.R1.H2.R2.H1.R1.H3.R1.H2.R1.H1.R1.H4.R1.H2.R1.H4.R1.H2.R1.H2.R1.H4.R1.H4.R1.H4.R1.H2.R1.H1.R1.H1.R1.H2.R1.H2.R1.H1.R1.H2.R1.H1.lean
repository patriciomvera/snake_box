import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s34419 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3195219) (lf 9224480013630762303526) (lf 548875)) (node (lf 30239992635415) (lf 8043492070646436053020) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443449557) (lf 141303082745889) (lf 16443449557) (lf 16443449557)) (node (lf 16443662547) (lf 1044917583901540364) (lf 16443662547) (lf 16443662547))) (node (node (lf 1745053) (lf 3473785) (lf 7748542346939895201862) (lf 1745053)) (node (lf 1548349) (lf 8043708244528061857822) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1157516373765963798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360920) (lf 1126029657402867724) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52231030431771) (lf 918821190502998046) (lf 52231030431771) (lf 52231030431771)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 778333) (lf 1157533967831318578) (lf 778333) (lf 778333)) (node (lf 9445881521099734106334) (lf 9002758787979561713686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59926403915789) (lf 963883575726948419) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 9372080996614564446262) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 1157560360003092588) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522845) (lf 7748524308352129875994) (lf 3522845) (lf 3522845)))) (node (node (node (lf 221195) (lf 3490139) (lf 9002920932959310135346) (lf 221195)) (node (lf 135802505322663) (lf 6863008536317934354460) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 137449758998536) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 1125984577425457164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100066162573463) (lf 3359103) (lf 9003074068540780544074) (lf 100066162573463)) (node (lf 12684992669) (lf 9371765736944066543656) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 141297579229210) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067229403) (lf 9529753614) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270365) (lf 837764093187670060) (lf 270365) (lf 270365)) (node (lf 12101532535098593321030) (lf 8855256906177794457646) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777873) (lf 14093533217) (lf 1777873) (lf 1777873)) (node (lf 3195139) (lf 135249997512726) (lf 3195139) (lf 3195139))) (node (node (lf 131404458746023) (lf 1117024657037197379) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 8043744288718243676218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 135247849160712) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162411) (lf 11945787428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9961593097067841052682) (lf 3211625) (lf 127556637229126) (lf 9961593097067841052682)) (node (lf 12416639145) (lf 8043735265026314502172) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 111061479538700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1125997771565187084) (lf 2023543) (lf 2023543))) (node (node (lf 50029725442059) (lf 918813493921603600) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1157562553523453978) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 129751902421006) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631833538599) (lf 1080959575597277230) (lf 161631833538599) (lf 161631833538599)) (node (lf 129207314800843) (lf 9298086850338686091310) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 945864784204152902) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178761) (lf 9224416954439885979670) (lf 3178761) (lf 3178761))) (node (node (lf 11879702697) (lf 6346391609265000529936) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 9372081006510169096264) (lf 14027448465) (lf 14027448465)) (node (lf 1648386740299874350) (lf 945853783786012680) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3359031) (lf 945866977925742628) (lf 3359031) (lf 3359031)))) (node (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 134154512400466) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 6862972508620426952734) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 891801246435426318) (lf 14564368585) (lf 14564368585)) (node (lf 1144050661371822294) (lf 945866977925742604) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1286173) (lf 774704902311346204) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 7896044227642150830124) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 137449758998564) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513899808129212) (lf 84672461881366) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127555698237606) (lf 963872580610580538) (lf 127555698237606) (lf 127555698237606)) (node (lf 1062970472298815690) (lf 9297996781644673400884) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132506789159081) (lf 1157560357721391178) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293463) (lf 97866870046746) (lf 3293463) (lf 3293463))) (node (node (lf 133602945179827) (lf 6346382606463792283672) (lf 133602945179827) (lf 133602945179827)) (node (lf 119861130461395) (lf 9150566962934502342742) (lf 119861130461395) (lf 119861130461395)) (node (lf 62129856946257) (lf 693632409685573644) (lf 62129856946257) (lf 62129856946257)) (node (lf 3457353) (lf 115459861659686) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40134926016521) (lf 3342675) (lf 127555295051826) (lf 40134926016521)) (node (lf 93694038668630720082395158) (lf 6862945485923151052828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907539) (lf 88520215609352) (lf 65427317907539) (lf 65427317907539)) (node (lf 16577880243) (lf 1107967979624251404) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 3219847) (lf 8560235114981610897478) (lf 1237015)) (node (lf 4094074909) (lf 9150566932148176764958) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 1157540563022135318) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 675618011847245838) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 981871586225709086) (lf 87421577519247) (lf 87421577519247)) (node (lf 12027664488512367419458) (lf 8855419034664868462636) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729169) (lf 1157555958064201778) (lf 729169) (lf 729169)) (node (lf 9445881518900173848766) (lf 8560090973405255712790) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 129754989985965) (lf 1135020364117164099) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858267791) (lf 9150485882748046737466) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600868396) (lf 1157560360137310318) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3178789) (lf 8560235090792355086362) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 8707809056576439468082) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 7527109337371195686940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 141297310679052) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641205973) (lf 108856349065228) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117659959279767) (lf 3473791) (lf 9224471026222716846154) (lf 117659959279767)) (node (lf 4228341807) (lf 9371846801737359360040) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 10805788698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 138004481663163) (lf 1125977980355772430) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319069) (lf 981879282807103532) (lf 1319069) (lf 1319069)) (node (lf 1044953874766045382) (lf 8043618181331607306286) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1712289) (lf 15570575464) (lf 1712289) (lf 1712289)) (node (lf 3260675) (lf 9002902903167637831702) (lf 3260675) (lf 3260675))) (node (node (lf 1071953480082833550) (lf 1144050653250650179) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 9298140900131284402234) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 801723200399654920) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3309867) (lf 13556596772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 113811198828687) (lf 3178861) (lf 135253218738246) (lf 113811198828687)) (node (lf 16711622837) (lf 9298140883638609985564) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 141303082745868) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 15570108428) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 981863889644314640) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 1318948) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 137448483930126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12215189671) (lf 819754092724666420) (lf 12215189671) (lf 12215189671)) (node (lf 128657491853515) (lf 9371909855430677545006) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361844068098120) (lf 1157554859894734918) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293453) (lf 9003083047152732979222) (lf 3293453) (lf 3293453))) (node (node (lf 11879686289) (lf 6346436645261274316816) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 9298276018015710412876) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 14093533192) (lf 140203907735759) (lf 140203907735759)) (node (lf 3408193) (lf 1107996566926999588) (lf 3408193) (lf 3408193)))) (node (node (node (lf 96767761850510) (lf 3178869) (lf 130857453863016) (lf 96767761850510)) (node (lf 138001394393267) (lf 6863008537417445982238) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564270233) (lf 1157552657113350158) (lf 14564270233) (lf 14564270233)) (node (lf 1144050111280234678) (lf 1098989367538040844) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 85837127663781805736280076) (lf 927827290380328988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9297996777246626889772) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 891803996489564198) (lf 6375989279) (lf 6375989279)) (node (lf 69827243728991) (lf 9076491721079005593622) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3154485259) (lf 1135009369000796218) (lf 3154485259) (lf 3154485259)) (node (lf 129757137731789) (lf 9371909858729212428340) (lf 129757137731789) (lf 129757137731789)) (node (lf 1080992018976014504) (lf 1157559258746617938) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424537) (lf 9002812833374113513498) (lf 3424537) (lf 3424537))) (node (node (lf 133053390684339) (lf 6862900447727854010392) (lf 133053390684339) (lf 133053390684339)) (node (lf 1744981) (lf 9298276023513268551766) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 9529573388) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293515) (lf 134151559610406) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1188989886728896521) (lf 3539285) (lf 135251876560946) (lf 1188989886728896521)) (node (lf 135802102669491) (lf 7379472334386467536924) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 2105352) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 801725399422943244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 3342715) (lf 8781713137456840015942) (lf 47832447049751)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 1157554856673509398) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243499579) (lf 7453160223793056235534) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 122606218043535) (lf 1144001175226966046) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 9298239971626505338924) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 13288128545) (lf 1827033) (lf 1827033)) (node (lf 1056889) (lf 9224173760060007530518) (lf 1056889) (lf 1056889))) (node (node (lf 3154436111) (lf 1144030862041055299) (lf 3154436111) (lf 3154436111)) (node (lf 113813078204559) (lf 8855355991966666555450) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 1157562559563251828) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309861) (lf 9224434971037418749978) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797121270329483274) (lf 3539297) (lf 9003074055346641010738) (lf 9887797121270329483274)) (node (lf 3825655833) (lf 8043618171436002656284) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 91270269943820) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 1062940778772611084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 702640711203520528) (lf 9224435001823744327762) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 9150566937645734903848) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1157536165243994138) (lf 6241869901) (lf 6241869901)) (node (lf 9372081034554964132026) (lf 9076545759876487626766) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 160531650773029) (lf 819750794189783086) (lf 160531650773029) (lf 160531650773029)) (node (lf 1663051) (lf 7600959373956556062766) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 17248927854) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 8707773012386257649686) (lf 3326211) (lf 3326211))) (node (node (lf 3288719377) (lf 5829873768000938803216) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 9298276008120105762874) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1125982378402168840) (lf 1957999) (lf 1957999)) (node (lf 3506479) (lf 15972810788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 927837191354318991) (lf 3244399) (lf 129755928952906) (lf 927837191354318991)) (node (lf 1531963) (lf 7379454321087469649950) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1157507577135939598) (lf 8120901717) (lf 8120901717)) (node (lf 1684415537855774774) (lf 16509747212) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407194837147) (lf 1143993478645571600) (lf 120407194837147) (lf 120407194837147)) (node (lf 516145) (lf 9150395803058917769260) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 141300800765988) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245757) (lf 9002920913168100835342) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727112241189) (lf 954863182198366262) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 9371927869829187059758) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803301) (lf 1126008769299300422) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293455) (lf 10335059994) (lf 3293455) (lf 3293455))) (node (node (lf 16174686353) (lf 7379472327789397770256) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046594) (lf 9298140911126400680014) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140203773255855) (lf 16509747208) (lf 140203773255855) (lf 140203773255855)) (node (lf 3522881) (lf 1098993765584617508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 114361021759633) (lf 3252619) (lf 135255768875116) (lf 114361021759633)) (node (lf 138001528610971) (lf 8043618172535514284062) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195859) (lf 1098966829294845966) (lf 67626341195859) (lf 67626341195859)) (node (lf 66528440393785) (lf 1062964968028782604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14832607389) (lf 1116978477548462108) (lf 14832607389) (lf 14832607389)) (node (lf 1515697) (lf 9150503889449974857772) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 1157552658723962918) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634747966) (lf 909809593067274262) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 163830319906826) (lf 1080973869248479299) (lf 163830319906826) (lf 163830319906826)) (node (lf 43435743043599) (lf 9297996782744185028662) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 1157555961688080488) (lf 16846266603) (lf 16846266603)) (node (lf 3244315) (lf 111061009776666) (lf 3244315) (lf 3244315))) (node (node (lf 11363716799950966136882) (lf 9371765728147973521432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1531274456747122770) (lf 9298276025712291807322) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 132507057856721) (lf 1107963581577674764) (lf 132507057856721) (lf 132507057856721)) (node (lf 3440973) (lf 8707773021182350671910) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 5033271307) (lf 3539287) (lf 9224263847445717893170) (lf 5033271307)) (node (lf 100617327796375) (lf 7600842270470639566876) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 130852689133576) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 945840589646282764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985504407) (lf 3441021) (lf 9224480031222948347974) (lf 100615985504407)) (node (lf 16980091067) (lf 7379481348182792060968) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 1157559254720086038) (lf 138003407855819) (lf 138003407855819)) (node (lf 1702429936633724986) (lf 6567734522651896659982) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8191210140627843104910) (lf 1116985074618228776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14362984647) (lf 9372080991117006307372) (lf 14362984647) (lf 14362984647)) (node (lf 1810649) (lf 13556596769) (lf 1810649) (lf 1810649)) (node (lf 2105593) (lf 127553416003606) (lf 2105593) (lf 2105593))) (node (node (lf 91277957943850287122137102) (lf 1080983764853276739) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 9298086856935755857978) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104396091597) (lf 98312) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227943) (lf 909818389160312868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43432789811215) (lf 3260771) (lf 9076897060438632464434) (lf 43432789811215)) (node (lf 3825541145) (lf 9371783744745506291740) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 1318924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618382004) (lf 891810587452260364) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269787) (lf 810727102260609040) (lf 9076897092324469669996) (lf 1269787)) (node (lf 12819325111) (lf 9298275998224501112872) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1157555956453589018) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 108861181181966) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 927837185984978990) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 9298077843139431333934) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443580645) (lf 17248993398) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 9224281846451064619030) (lf 3482023) (lf 3482023))) (node (node (lf 3288670225) (lf 7600761199080276983824) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 8855365006862502707272) (lf 7583965201) (lf 7583965201)) (node (lf 69826438094895) (lf 294920) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277107) (lf 909835981346619428) (lf 3277107) (lf 3277107)))) (node (node (node (lf 44531361898509) (lf 3342703) (lf 137452510462026) (lf 44531361898509)) (node (lf 4228341787) (lf 8043555122140730982430) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 1157516373229092878) (lf 14564384981) (lf 14564384981)) (node (lf 136905775308983) (lf 1071965570347876364) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119857371906203) (lf 927825091357073432) (lf 119857371906203) (lf 119857371906203)) (node (lf 466993) (lf 7379535393577343860780) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 141303216980004) (lf 6376087639) (lf 6376087639)) (node (lf 139104664527037) (lf 9003083042754686468110) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128105521160359) (lf 900822184887869498) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 9372080992216517935150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 1062960573539254346) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490065) (lf 1107970178647621658) (lf 3490065) (lf 3490065))) (node (node (lf 168228903354419) (lf 8043681215233716191248) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605092925651) (lf 9372026966613175435342) (lf 133605092925651) (lf 133605092925651)) (node (lf 1144046262788145326) (lf 1126010965704917000) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3293511) (lf 97867675353126) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1482905) (lf 3375481) (lf 137454926381166) (lf 1482905)) (node (lf 9224227824150620029082) (lf 9371783745845017919518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 1125988427059118094) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775554793) (lf 1062977062656868364) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870935) (lf 810734798842003486) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 9371873825534146887724) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1125991177113255974) (lf 14967038111) (lf 14967038111)) (node (lf 140204578889967) (lf 1107967979624366102) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3288702989) (lf 1080976068271767619) (lf 3288702989) (lf 3288702989)) (node (lf 100948774286038799349235726) (lf 9371900852629469298742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 1157562558757945448) (lf 16846250187) (lf 16846250187)) (node (lf 3391773) (lf 130852219371546) (lf 3391773) (lf 3391773))) (node (node (lf 134702859460787) (lf 6346391615862070296604) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368595) (lf 10805583884) (lf 14564368595) (lf 14564368595)) (node (lf 9445818464106941382832) (lf 801723200399654924) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3408207) (lf 9224416963235979001894) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 17314627594) (lf 3227987) (lf 108863597101106) (lf 17314627594)) (node (lf 65424633258023) (lf 9297870667660967264284) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716114) (lf 134151224172660) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443662515) (lf 1062931982679457804) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295670941) (lf 3506553) (lf 8707773038774536716358) (lf 14295670941)) (node (lf 4094124077) (lf 8043735266125826129950) (lf 4094124077) (lf 4094124077)) (node (lf 104576584816600607743361050) (lf 10805755926) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854497302812229816) (lf 1099009158747635724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882882575) (lf 927828389891956766) (lf 52228882882575) (lf 52228882882575)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 778329) (lf 1157540564901183538) (lf 778329) (lf 778329)) (node (lf 9445881521099734106302) (lf 9076545764274534137878) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12617908397) (lf 981897974504865859) (lf 12617908397) (lf 12617908397)) (node (lf 131405666967755) (lf 7527172404258653405242) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 1126029660020228204) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359007) (lf 8560181047596826542106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033385995) (lf 3318163) (lf 9076707909254282559538) (lf 5033385995)) (node (lf 135801968320663) (lf 8043600157037493141532) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 88520215609356) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 91262015537164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117658348617879) (lf 3383707) (lf 9076861044835752968266) (lf 117658348617879)) (node (lf 16980091053) (lf 8043618178033072422952) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 747686059164614682) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067163867) (lf 909805195020763150) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270361) (lf 900814488306475052) (lf 270361) (lf 270361)) (node (lf 12101460473106039095304) (lf 9150404811357684154414) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105561) (lf 14094180434) (lf 2105561) (lf 2105561)) (node (lf 3219847) (lf 137449020801046) (lf 3219847) (lf 3219847))) (node (node (lf 131403384938639) (lf 1135039055815114819) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 9298122885732774887482) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 675618010907656200) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195179) (lf 891810587452260388) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9961593105863934074890) (lf 3228009) (lf 129755660517446) (lf 9961593105863934074890)) (node (lf 12416639129) (lf 8043744272225569259548) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 115459526115340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511255) (lf 13288128524) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 927820693310562320) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 7600842279266732589100) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 91270269943844) (lf 14832853205) (lf 14832853205)) (node (lf 68727329366077) (lf 130851414065166) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100617059377319) (lf 1116988373153112110) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398221003) (lf 9371873826633658515502) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642281) (lf 1157540566243360838) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 9003074039953478221846) (lf 3211529) (lf 3211529))) (node (node (lf 11879702673) (lf 6862900443329807499280) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 8855419052257054507084) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735787) (lf 1044932977064558600) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506487) (lf 1044946171204288548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 135254024044626) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 8043564129339985739806) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 1157533965415399438) (lf 16711885013) (lf 16711885013)) (node (lf 1144050661371822262) (lf 1044946171204288524) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 33537051025421) (lf 783712101566103580) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 8043618180232095678508) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 141304022384676) (lf 8523604055) (lf 8523604055)) (node (lf 9445872510601273245884) (lf 8559982887014198624278) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1044936280432255142) (lf 981886979388497978) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 120960239378634) (lf 9371783757939645825076) (lf 120960239378634) (lf 120960239378634)) (node (lf 136904835670185) (lf 1157552661676752978) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326231) (lf 7305712378589747757082) (lf 3326231) (lf 3326231))) (node (node (lf 133603213631667) (lf 6862891440528599253016) (lf 133603213631667) (lf 133603213631667)) (node (lf 133055269994707) (lf 9298140915524447191126) (lf 133055269994707) (lf 133055269994707)) (node (lf 62129856913489) (lf 78067741605900) (lf 62129856913489) (lf 62129856913489)) (node (lf 3490121) (lf 127554489745446) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 40134926082057) (lf 3375445) (lf 129754318340146) (lf 40134926082057)) (node (lf 93696104730989123407855638) (lf 8043537106642709839900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 91270269943816) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 1125982378402168844) (lf 16846315731) (lf 16846315731))) (node (node (lf 30238650343447) (lf 3244411) (lf 8707809067571555745862) (lf 30238650343447)) (node (lf 8389107765) (lf 9298140884738121613342) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 1044923634303172630) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827377979483) (lf 6124994650483552600078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014032031887) (lf 1080950779504255006) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468216364308684866) (lf 9298140892434703007788) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1056857) (lf 1157559256599134258) (lf 1056857) (lf 1056857)) (node (lf 2105473) (lf 8707664925995200561174) (lf 2105473) (lf 2105473))) (node (node (lf 15839232173) (lf 1144027563506122819) (lf 15839232173) (lf 15839232173)) (node (lf 131405666967695) (lf 9298059835337991585850) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639371844329504812) (lf 1126030759531855982) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3195173) (lf 8707809043382299934746) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 8781596032871411892274) (lf 42334217707533)) (node (lf 9076626847213796245654) (lf 7600896313666168111132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 88521021014028) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 115454224138252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1253401) (lf 3506559) (lf 9224480033421971603530) (lf 1253401)) (node (lf 4228341791) (lf 9150503887250951602216) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 891801247240732698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9372081034555501134042) (lf 91268994875406) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319065) (lf 1080958476085649452) (lf 1319065) (lf 1319065)) (node (lf 118761216090310) (lf 8855274920576303972398) (lf 118761216090310) (lf 118761216090310)) (node (lf 9445732885817342951584) (lf 17248878696) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3285391) (lf 9224263832052555104278) (lf 3285391) (lf 3285391))) (node (node (lf 1071961176731410574) (lf 1144052852273938499) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 9371927876426256826426) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 10066509832) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3326251) (lf 14093533220) (lf 3326251) (lf 3326251)))) (node (node (node (lf 95668115996815) (lf 3244397) (lf 137452242026566) (lf 95668115996815)) (node (lf 12416524441) (lf 9371927859933582409756) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 141303216979980) (lf 8120901719) (lf 8120901719)) (node (lf 1684415537923154006) (lf 15838576652) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 50031738707979) (lf 1080943082922860560) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 2105380) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792886373586534460) (lf 8560199055398266290190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12215238823) (lf 1144013269854871604) (lf 12215238823) (lf 12215238823)) (node (lf 128657491869899) (lf 8855419035764380090414) (lf 128657491869899) (lf 128657491869899)) (node (lf 1621361844068098088) (lf 1157555959406379078) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162383) (lf 9224443976037650251798) (lf 3162383) (lf 3162383))) (node (node (lf 16174686381) (lf 7379454313390888255504) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9372081008709192351820) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735727) (lf 15570108424) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440961) (lf 1126010965704917028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 114359947894926) (lf 3162487) (lf 135255500439656) (lf 114359947894926)) (node (lf 138001394393243) (lf 8043600158137004769310) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 1062938032275816462) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 1107996566926999564) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958028) (lf 963856087936163868) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 9371783753541599313964) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157533967026012198) (lf 8523603999) (lf 8523603999)) (node (lf 69827243663455) (lf 9224065673668950442006) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3959808011) (lf 1144016568389754938) (lf 3959808011) (lf 3959808011)) (node (lf 1695823) (lf 9298239976024551850036) (lf 1695823) (lf 1695823)) (node (lf 1117020815994978472) (lf 1157560358258262098) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490073) (lf 9076599809669085937690) (lf 3490073) (lf 3490073))) (node (node (lf 133053390700723) (lf 8043492068447412797464) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610195) (lf 9372062999808240975958) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 909805195020582924) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342667) (lf 135251071254566) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1006739467) (lf 3359063) (lf 137450899849266) (lf 1006739467)) (node (lf 101717107859607) (lf 8043555121041219354652) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 115459526115336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 10334978060) (lf 2007157) (lf 2007157))) (node (node (lf 1252047977422454807) (lf 3375485) (lf 9003074066341757288518) (lf 1252047977422454807)) (node (lf 12685107381) (lf 7895981175048344272936) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 1071945232067444758) (lf 138003676356819) (lf 138003676356819)) (node (lf 1702429936701104218) (lf 8781325797102559870990) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 7010483411371519295630) (lf 837761894164414504) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117661570236615) (lf 9372026947921477763116) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 13288874054) (lf 1827025) (lf 1827025)) (node (lf 1056881) (lf 108861718052886) (lf 1056881) (lf 1056881))) (node (node (lf 7449468967) (lf 981902372551442499) (lf 7449468967) (lf 7449468967)) (node (lf 131406606491851) (lf 7896134307331279798330) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127639725) (lf 1126035157578367094) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326245) (lf 9224480007033692536858) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9887797121271134789642) (lf 3162467) (lf 9076861031641613434930) (lf 9887797121271134789642)) (node (lf 8120639543) (lf 8855274910680699322396) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 97867339808780) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 1098969576328445964) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028833030774792) (lf 711647910458277904) (lf 9224444009022999085138) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9150666016837537234984) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1157540563290570778) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 9224119712466432475150) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 160532187643941) (lf 837765192699297838) (lf 160532187643941) (lf 160532187643941)) (node (lf 50033081278475) (lf 8855337970971087274030) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990891) (lf 16375881844) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8781559988681230073878) (lf 3350935) (lf 3350935))) (node (node (lf 7583703087) (lf 6420169578360718196752) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 9372062984415078187066) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574799) (lf 10334978056) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162419) (lf 16375513124) (lf 3162419) (lf 3162419)))) (node (node (node (lf 113261375897743) (lf 3260783) (lf 130855440597066) (lf 113261375897743)) (node (lf 4094124059) (lf 8043537107742221467678) (lf 4094124059) (lf 4094124059)) (node (lf 5973385241) (lf 1157509776159227918) (lf 5973385241) (lf 5973385241)) (node (lf 136905775538359) (lf 16778215436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 120409073885339) (lf 711652308504789016) (lf 120409073885339) (lf 120409073885339)) (node (lf 1056831) (lf 9297969755648862617644) (lf 1056831) (lf 1056831)) (node (lf 14832738461) (lf 127554154201124) (lf 14832738461) (lf 14832738461)) (node (lf 139105067180253) (lf 9076707889463073259534) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 57727112241161) (lf 1116992771199623222) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 9150666020136072118318) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388489) (lf 1157562556476244038) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326223) (lf 909811792090529818) (lf 3326223) (lf 3326223))) (node (node (lf 1466419) (lf 7600833256674315042832) (lf 1466419) (lf 1466419)) (node (lf 1522266157712302146) (lf 9371927887421373104206) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1144046262788374734) (lf 16778215432) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3547567) (lf 1108000964973576228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1286297) (lf 3277175) (lf 137454792163436) (lf 1286297)) (node (lf 138001260109979) (lf 8855274911780210950174) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626341195803) (lf 1157559254183215118) (lf 67626341195803) (lf 67626341195803)) (node (lf 113643749955258445950812216) (lf 1071972167417741324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224602) (lf 1144000075715338268) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515681) (lf 9371864818334892130348) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157554857747251238) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186634616894) (lf 945838390623109142) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 163831125213194) (lf 1117002666804314179) (lf 163831125213194) (lf 163831125213194)) (node (lf 61028197556239) (lf 9371783759039157452854) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1157559260223012968) (lf 15906726091) (lf 15906726091)) (node (lf 3277083) (lf 115459056353306) (lf 3277083) (lf 3277083))) (node (node (lf 12416622771) (lf 8043618169236979400728) (lf 12416622771) (lf 12416622771)) (node (lf 12544308438262711230546) (lf 9298276037806919712880) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445818464107210014928) (lf 1125977980355592204) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3457357) (lf 9002920926362240368678) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1812062219) (lf 3359067) (lf 8560199075189475590194) (lf 1812062219)) (node (lf 135801968418983) (lf 8043564128240474112028) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 134151224066056) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 1062934181702746124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171548823) (lf 3473789) (lf 9076743951245441122378) (lf 118208171548823)) (node (lf 12685058221) (lf 8855220874082240544808) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1157560354231730198) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204713140467) (lf 7748326143371455447054) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8191210140627843072142) (lf 1134999473396146216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 7600869301964008489006) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 13557309514) (lf 1810641) (lf 1810641)) (node (lf 2105585) (lf 129752439291926) (lf 2105585) (lf 2105585))) (node (node (lf 97318524477583) (lf 1117012562409111619) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 9371873833230728282170) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091565) (lf 111055640559624) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260711) (lf 945847186716147748) (lf 3260711) (lf 3260711)))) (node (node (node (lf 43433863553039) (lf 3309923) (lf 9224471013028577312818) (lf 43433863553039)) (node (lf 8120639529) (lf 8043681221830785957916) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1056780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150688575524852891828) (lf 909824986230177804) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 17044376608779) (lf 819734301515366416) (lf 9224471044914414518380) (lf 17044376608779)) (node (lf 12819325103) (lf 9372062974519473537064) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1157559254988521498) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084797) (lf 111060204470286) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1324087980348211239) (lf 954858784151855150) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 7896134300734210031662) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443613413) (lf 16778535034) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 8560235088593331830806) (lf 3514795) (lf 3514795))) (node (node (lf 7583703081) (lf 7895909104260166680592) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9371873840927309676616) (lf 14027448525) (lf 14027448525)) (node (lf 1648386740367253582) (lf 11140382728) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3309875) (lf 1062958370958917668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 44531361898505) (lf 3375473) (lf 127557442535506) (lf 44531361898505)) (node (lf 8254906427) (lf 8855211861385427648542) (lf 8254906427) (lf 8254906427)) (node (lf 14564384969) (lf 1157522970298957838) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421687) (lf 1098987168514752524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 981886983952629915) (lf 1116976278525206552) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056825) (lf 7527109346167288709164) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 134151224066084) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345131228) (lf 9076870019049658892302) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101166882300070) (lf 918836583665786938) (lf 101166882300070) (lf 101166882300070)) (node (lf 12249124504285802504204) (lf 9371765743541136310324) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108474212521) (lf 1157554860163170378) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211543) (lf 1125984577425539098) (lf 3211543) (lf 3211543))) (node (node (lf 168229171789875) (lf 9150485859658302554128) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605361361107) (lf 9372062995410194464846) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144045712696787118) (lf 1108000964973576200) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3342663) (lf 7453286337776762372134) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1745049) (lf 3408249) (lf 135256305746036) (lf 1745049)) (node (lf 1126004373065261210) (lf 8043681222930297585694) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 1157562552718147598) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554777) (lf 1108013059601661964) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52228882915351) (lf 819741998096760862) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 9150539918246993887276) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1157562554328760358) (lf 17114587343) (lf 17114587343)) (node (lf 140204578889919) (lf 1125982378402283542) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3020201997) (lf 1117004865827602499) (lf 3020201997) (lf 3020201997)) (node (lf 100949364581849158054887438) (lf 9372026953419035902006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1126030764565946570) (lf 1157555961956515948) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3440925) (lf 134150754304026) (lf 3440925) (lf 3440925))) (node (node (lf 16443154611) (lf 6862900449926877265948) (lf 16443154611) (lf 16443154611)) (node (lf 134705007206611) (lf 88520216551438) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445818463007429755056) (lf 10066509836) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3440975) (lf 9076861025044543668262) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 22541666230281) (lf 3277139) (lf 111062620389426) (lf 22541666230281)) (node (lf 65424633258007) (lf 9371657643955939688476) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 137449759055994) (lf 1761367) (lf 1761367)) (node (lf 16846348531) (lf 1071939182068416524) (lf 16846348531) (lf 16846348531))) (node (node (lf 1745077) (lf 3539321) (lf 8781560015069509140550) (lf 1745077)) (node (lf 4094124061) (lf 8043744273325080887326) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825607806998102042) (lf 10067386390) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302006923448) (lf 1108016358136594444) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664234464075638292494) (lf 954849988058832926) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 1157552659529269298) (lf 761945) (lf 761945)) (node (lf 9445881521099733975230) (lf 97866601611286) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 129754989985965) (lf 1080977167783411779) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858300559) (lf 8043681238323460374586) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 1157562559026380908) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408159) (lf 8707755000186771390490) (lf 3408159) (lf 3408159)))) (node (node (node (lf 614411) (lf 3375457) (lf 9224281861844227407922) (lf 614411)) (node (lf 7010591510958326464662) (lf 9371765730346996776988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 141296773742604) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104933028053) (lf 97859890610188) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959230615) (lf 3408255) (lf 9224434997425697816650) (lf 117659959230615)) (node (lf 16980091037) (lf 7527172394363048755240) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 1157516374034399258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067032763) (lf 1062927584633061390) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270353) (lf 918828887084392492) (lf 270353) (lf 270353)) (node (lf 128107132035271) (lf 9371765740242601426990) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777825) (lf 14093918290) (lf 1777825) (lf 1777825)) (node (lf 3227907) (lf 7453376400973216923670) (lf 3227907) (lf 3227907))) (node (node (lf 855780697969049742) (lf 1144046255204073539) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 8855419042361449857082) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 9529573384) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244331) (lf 909824986230177828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9961593105864873598986) (lf 3260777) (lf 130855172161606) (lf 9961593105864873598986)) (node (lf 16711622839) (lf 8855419025868775440412) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 141301337702412) (lf 1777753) (lf 1777753)) (node (lf 69827109511223) (lf 13556596748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673615371) (lf 954842291477438480) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 141298384551972) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658419772) (lf 134149948997646) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100067236446375) (lf 1135002771931029550) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593524939) (lf 9371900848231422787630) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129453998121) (lf 1157552660871446598) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178765) (lf 9076861016248450646038) (lf 3178765) (lf 3178765))) (node (node (lf 16174686383) (lf 7526983229984559317008) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 9298140910026889052236) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090831) (lf 13288128520) (lf 132507192090831) (lf 132507192090831)) (node (lf 3350935) (lf 1071967769371164708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 137453047332946) (lf 82209907429036952849055752)) (node (lf 8254873627) (lf 8855220868584682405918) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 945844441963970574) (lf 14564368537) (lf 14564368537)) (node (lf 1117028513516011702) (lf 1062960569982205964) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 51129237069837) (lf 837755297094647836) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 8855274919476792344620) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 11141390374) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 8781343815899115896854) (lf 2089087) (lf 2089087))) (node (node (lf 127555698294953) (lf 1080966172667043898) (lf 127555698294953) (lf 127555698294953)) (node (lf 129756332400842) (lf 9298077846437966217268) (lf 129756332400842) (lf 129756332400842)) (node (lf 1117024664621449416) (lf 1157554860700041298) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375385) (lf 8707664928194223816730) (lf 3375385) (lf 3375385))) (node (node (lf 102266796671155) (lf 7526974227183351070744) (lf 102266796671155) (lf 102266796671155)) (node (lf 133055538430163) (lf 9298239994716249522262) (lf 133055538430163) (lf 133055538430163)) (node (lf 111225898279995991998988336) (lf 747675606019325964) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195211) (lf 129753513033766) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1188972293469110281) (lf 3391829) (lf 130853829984306) (lf 1188972293469110281)) (node (lf 93696104730989123407757334) (lf 9150341751067296202780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 141299189956616) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 84664811470860) (lf 16846315699) (lf 16846315699))) (node (node (lf 47830836387863) (lf 3277179) (lf 9002956972751445442630) (lf 47830836387863)) (node (lf 4094009373) (lf 9371927861033094037534) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 1157552657650221078) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827377979451) (lf 6567716508253387145230) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122606218076303) (lf 1116979577060089886) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762355195970) (lf 9371927868729675431980) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 106390194915959185433296928) (lf 1157560356110778418) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056895) (lf 9002812831175090257942) (lf 1056895) (lf 1056895))) (node (node (lf 129754989985965) (lf 1080980466318344259) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609439695047) (lf 9371846811632964010042) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 1157562559160598638) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3227941) (lf 9003074042152501477402) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 8707908135768241799218) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 7822257242551085383708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 141297579147276) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641074869) (lf 11140382732) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 48929945346057) (lf 3539327) (lf 9076843034835289964626) (lf 48929945346057)) (node (lf 8523341883) (lf 9150539916047970631720) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1157533966220705818) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501134010) (lf 7453232281387094294542) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319057) (lf 1135001672419401772) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 9297996778346138517550) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2900034) (lf 15839010924) (lf 2900034) (lf 2900034)) (node (lf 3293443) (lf 7748542320551616135190) (lf 3293443) (lf 3293443))) (node (node (lf 1071961176664227982) (lf 5756068777307456864272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465169) (lf 9298239979323086733370) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 891795194289242120) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359023) (lf 15570108452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 113260302041231) (lf 3342701) (lf 115462277578826) (lf 113260302041231)) (node (lf 16711622825) (lf 9372026939125384740892) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 134151224066060) (lf 5973401625) (lf 5973401625)) (node (lf 1684415537923153974) (lf 15972810764) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10404369013426366930954) (lf 1116971880478695440) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 516157) (lf 7822230229749414133804) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 108862456250404) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 8707773007988211138574) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1384489) (lf 837769590745808950) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9150566940944269787182) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 1157559257941311558) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211535) (lf 9076897045045469675542) (lf 3211535) (lf 3211535))) (node (node (lf 11879653521) (lf 6420241635954756255760) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 9298122896727891165262) (lf 16174948497) (lf 16174948497)) (node (lf 132507191861423) (lf 15838576648) (lf 132507191861423) (lf 132507191861423)) (node (lf 3473729) (lf 1044950569250865188) (lf 3473729) (lf 3473729)))) (node (node (node (lf 936845490254913678) (lf 3211639) (lf 137454523727976) (lf 936845490254913678)) (node (lf 105015911276699) (lf 7600896314765679738910) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1157554856136638478) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 1126010965704917004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861595) (lf 981870486714081308) (lf 12684861595) (lf 12684861595)) (node (lf 1548449) (lf 7896125292435443646508) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 945847192018108454) (lf 14967070935) (lf 14967070935)) (node (lf 69827243663423) (lf 10066624534) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1342104577880981514) (lf 927851479636181059) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 61028331806735) (lf 9372026952319524274228) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117024664621220008) (lf 1157562557281550418) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522841) (lf 9224173762259030786074) (lf 3522841) (lf 3522841))) (node (node (lf 1482805) (lf 6862963498122637312024) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 9298239996915272777818) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107217) (lf 1044913185854963724) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375437) (lf 137450094542886) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1812045835) (lf 3424599) (lf 8707755013380910923826) (lf 1812045835)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 127554154201096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867093) (lf 891797393312530444) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033067543) (lf 3391869) (lf 9224444002425929318470) (lf 1252047979033067543)) (node (lf 12685107373) (lf 8043555127638289121320) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 1157555956185153558) (lf 122610245066907) (lf 122610245066907)) (node (lf 1702429936701104186) (lf 9076473702282449567758) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8191075032088930599054) (lf 900812289283219496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13826064583) (lf 9298276000423524368428) (lf 13826064583) (lf 13826064583)) (node (lf 2105567) (lf 13288611910) (lf 2105567) (lf 2105567)) (node (lf 2105599) (lf 111060741341206) (lf 2105599) (lf 2105599))) (node (node (lf 7449468943) (lf 1135024762163740739) (lf 7449468943) (lf 7449468943)) (node (lf 122609439694991) (lf 8043708259921224646714) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091621) (lf 1157562559697469558) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162407) (lf 11140382756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171471) (lf 3195235) (lf 9224434984231558283314) (lf 1171471)) (node (lf 3825639449) (lf 9150422815860589019164) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 141299189956620) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298276040563618513108) (lf 1107976775717404684) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14563877015) (lf 774698305241579536) (lf 9003083094431732973676) (lf 14563877015)) (node (lf 8523341871) (lf 9298239969427482083368) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 1157552657918656538) (lf 6241869853) (lf 6241869853)) (node (lf 9372076526007534436538) (lf 7453286324582622838798) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 160532187676709) (lf 900815587818102830) (lf 160532187676709) (lf 160532187676709)) (node (lf 12175202411205714526218) (lf 9150485876150976970798) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16242262244) (lf 17248977012) (lf 16242262244) (lf 16242262244)) (node (lf 3416479) (lf 9002920917566147346454) (lf 3416479) (lf 3416479))) (node (node (lf 3288702993) (lf 6862891436130552741904) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 8855355999663247949896) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 891797393312530440) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195187) (lf 16509747236) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1187857) (lf 3285391) (lf 134153975529546) (lf 1187857)) (node (lf 8254890043) (lf 6862963501421172195358) (lf 8254890043) (lf 8254890043)) (node (lf 5973286937) (lf 141296773922830) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672215) (lf 909835981346619404) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073901723) (lf 783709902542848024) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 7896026213243641315372) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 141302814277668) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180221) (lf 9224281842053018107918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727112224777) (lf 1135007169977540662) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468941) (lf 9298239972726016966702) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789388457) (lf 1157540566511796298) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440913) (lf 945840589646364698) (lf 3440913) (lf 3440913))) (node (node (lf 32439284441139) (lf 9371765723749927010320) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846519874) (lf 9150666037728258162766) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1144046262788374702) (lf 1071965570347876360) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3211591) (lf 1126015363751493668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 12147990681) (lf 3309943) (lf 134156391448686) (lf 12147990681)) (node (lf 855787295844221082) (lf 9150422816960100646942) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626072694859) (lf 1107974028549603342) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 1098993765584617484) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 774706001822973982) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 8855364991469339918380) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 1157555957258895398) (lf 14967038159) (lf 14967038159)) (node (lf 115457138711704186097745982) (lf 1071939182068531222) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 163831125229578) (lf 1144024264971190339) (lf 163831125229578) (lf 163831125229578)) (node (lf 61029271330831) (lf 9371846809433940754486) (lf 61029271330831) (lf 61029271330831)) (node (lf 16846282987) (lf 1157560359734657128) (lf 16846282987) (lf 16846282987)) (node (lf 3293467) (lf 127553684439066) (lf 3293467) (lf 3293467))) (node (node (lf 134702591025331) (lf 7527172385566955733016) (lf 134702591025331) (lf 134702591025331)) (node (lf 1531287651155116117) (lf 9372063014101892137072) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9445818464107210014896) (lf 693636807732150284) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3539277) (lf 9076707902657212792870) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 122891) (lf 3391835) (lf 8707773027779420438578) (lf 122891)) (node (lf 135801968418967) (lf 6862999529118679597084) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 141303619682312) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675407239156768852) (lf 1098962979258581004) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118209782161559) (lf 3506557) (lf 9076843030437243453514) (lf 118209782161559)) (node (lf 12685058205) (lf 9150368779262130241576) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1125988427595989014) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204713140459) (lf 8781343811501069385742) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 1144006672785104936) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 8043591159733843034158) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 13557047370) (lf 2105565) (lf 2105565)) (node (lf 3162371) (lf 130851950936086) (lf 3162371) (lf 3162371))) (node (node (lf 131403519221927) (lf 1135026961187029059) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 8043735281518988918842) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 115454223941640) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309863) (lf 1062940778772611108) (lf 3309863) (lf 3309863)))) (node (node (node (lf 43433863667727) (lf 3342691) (lf 111063962566726) (lf 43433863667727)) (node (lf 8120639513) (lf 8043699236229295472668) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 2105356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 945853783786012684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 32437673631771) (lf 837748700024881168) (lf 9224480052113669275756) (lf 32437673631771)) (node (lf 12819325087) (lf 9372080988917983051816) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1157560354500165658) (lf 8389369933) (lf 8389369933)) (node (lf 68727732019293) (lf 115458251046926) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 161631296618535) (lf 963865983540813870) (lf 161631296618535) (lf 161631296618535)) (node (lf 129206509478091) (lf 8043708253324154880046) (lf 129206509478091) (lf 129206509478091)) (node (lf 134156258181349) (lf 17249026170) (lf 134156258181349) (lf 134156258181349)) (node (lf 3547567) (lf 9002956946363166375958) (lf 3547567) (lf 3547567))) (node (node (lf 7583703057) (lf 8043483056850111528976) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 9298239987019668127816) (lf 14027448521) (lf 14027448521)) (node (lf 1648386740367253550) (lf 11945787400) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3326259) (lf 1071965570347876388) (lf 3326259) (lf 3326259)))) (node (node (node (lf 44531361882121) (lf 3408241) (lf 129756465823826) (lf 44531361882121)) (node (lf 67624193450011) (lf 9297933719155262193694) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 10805690382) (lf 16711885015) (lf 16711885015)) (node (lf 135805995245751) (lf 1107994367903711244) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119859250954395) (lf 1143997876692082712) (lf 119859250954395) (lf 119859250954395)) (node (lf 96718788214909369626001440) (lf 7600896322462261133356) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 141303619682340) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513900345131196) (lf 9224443971639603740686) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1044936280432255142) (lf 927843783054745658) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 130306155323595) (lf 8043618184630142189620) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 1157555959674814538) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227927) (lf 91269800181786) (lf 3227927) (lf 3227927))) (node (node (lf 168229171806259) (lf 9372026932528314974224) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605361377491) (lf 9372081009808703979598) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 1126015363751493640) (lf 1974385) (lf 1974385)) (node (lf 3408201) (lf 108862791794726) (lf 3408201) (lf 3408201)))) (node (node (node (lf 14295670937) (lf 3424633) (lf 137455329034356) (lf 14295670937)) (node (lf 1126003273486450842) (lf 9150485867354883948574) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961290) (lf 1157509776696098838) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238745) (lf 1071986461069115404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870927) (lf 837756396606275614) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 9298113870836938735660) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 11946696754) (lf 14966972575) (lf 14966972575)) (node (lf 140204578824383) (lf 91269531746326) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7315234853) (lf 1135019264605519939) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 9298276005921082507318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1157559260491448428) (lf 1941613) (lf 1941613)) (node (lf 3473693) (lf 135250265948186) (lf 3473693) (lf 3473693))) (node (node (lf 1098981675520925874) (lf 7526983236581629083676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804051) (lf 1319041) (lf 14832804051) (lf 14832804051)) (node (lf 16577896691) (lf 891795194289242124) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 9076897053841562697766) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 40133852274697) (lf 3293523) (lf 115460666966066) (lf 40133852274697)) (node (lf 65424633159703) (lf 6346436651858344083484) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254355) (lf 17247076360) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880275) (lf 1098960780235292684) (lf 16577880275) (lf 16577880275))) (node (node (lf 116560313417880) (lf 3187075) (lf 9076707920249398837318) (lf 116560313417880)) (node (lf 8389107771) (lf 8855419026968287068190) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 1157536164975558678) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854496202495295672) (lf 1126034055449444364) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550765582) (lf 963857187447791646) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 9371909854331165917228) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 1157554858552557618) (lf 761937) (lf 761937)) (node (lf 9445881521099197104318) (lf 7453286328980669349910) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15839133869) (lf 1117005965339246659) (lf 15839133869) (lf 15839133869)) (node (lf 131405666967751) (lf 8855337977568157040698) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441600868428) (lf 1157559260625666158) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3490079) (lf 9224263834251578359834) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 8560235103986494619698) (lf 24740957921293)) (node (lf 9076653869361651925158) (lf 7379535384781250838556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068499) (lf 88520752545804) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104933028021) (lf 294924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419859607) (lf 3441023) (lf 9076897073632771997770) (lf 963870386419859607)) (node (lf 4228341815) (lf 9150485872852442087464) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1157522971104264218) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 138005018534075) (lf 1107963581577854990) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319071) (lf 927836086473351212) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 7600896323561772761134) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105553) (lf 17248698450) (lf 2105553) (lf 2105553)) (node (lf 3252619) (lf 8560181045397803286550) (lf 3252619) (lf 3252619))) (node (node (lf 1071961176731410598) (lf 1135043453861691459) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 909805195020582920) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260715) (lf 13288128548) (lf 3260715) (lf 3260715)))) (node (node (node (lf 113811198713999) (lf 3342697) (lf 134153707094086) (lf 113811198713999)) (node (lf 12416622761) (lf 9150566931048665137180) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 141302814277644) (lf 5973401685) (lf 5973401685)) (node (lf 66528440148023) (lf 14093533196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859659787) (lf 963849490866397200) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819226783) (lf 9297942734051098345516) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 141299189956644) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 135249460641806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11678318759) (lf 1144009971319988270) (lf 11678318759) (lf 11678318759)) (node (lf 128656686547147) (lf 9150548926545760272430) (lf 128656686547147) (lf 128656686547147)) (node (lf 66527500509225) (lf 1062958374515998790) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244301) (lf 9224434968838395494422) (lf 3244301) (lf 3244301))) (node (node (lf 11879686313) (lf 8043492064049366286352) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9372026965513663807564) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090799) (lf 13556596744) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375425) (lf 1098989367538040868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 114910844559503) (lf 3539313) (lf 129757942218856) (lf 114910844559503)) (node (lf 103916399648923) (lf 8043591150937750011934) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 1157540562485264398) (lf 16711885001) (lf 16711885001)) (node (lf 1144050661371592886) (lf 1071967769371164684) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10478164998020239958042) (lf 918820090991370268) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 9150422824656682041388) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 17248337958) (lf 8523604047) (lf 8523604047)) (node (lf 69827243729007) (lf 9002704744784033169430) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3959808045) (lf 1116994970222878778) (lf 3959808045) (lf 3959808045)) (node (lf 129757137707210) (lf 8043744285419708792884) (lf 129757137707210) (lf 129757137707210)) (node (lf 1117024664621449384) (lf 1157555960211685458) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408153) (lf 8781451904489196240922) (lf 3408153) (lf 3408153))) (node (node (lf 133053122248883) (lf 8043483061248158040088) (lf 133053122248883) (lf 133053122248883)) (node (lf 133055538446547) (lf 9372026971011221946454) (lf 133055538446547) (lf 133055538446547)) (node (lf 111225898279995991730552880) (lf 801718802353078284) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244363) (lf 130853024677926) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1188989885655154697) (lf 3424597) (lf 134152364916786) (lf 1188989885655154697)) (node (lf 101717107957927) (lf 6862963500321660567580) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 1318920) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 747682203089190924) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447000599) (lf 3309947) (lf 9076743949046417866822) (lf 47832447000599)) (node (lf 8389107757) (lf 9298239963929923944478) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 1062938032812687382) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731871803) (lf 82472901722126) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 105014031999119) (lf 1134993975838007326) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762757849154) (lf 9150666019036560490540) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827037) (lf 1157562555134066738) (lf 1827037) (lf 1827037)) (node (lf 1056893) (lf 9076599807470062682134) (lf 1056893) (lf 1056893))) (node (node (lf 1433647) (lf 1117009263874179139) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 8043699252721969889338) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873101) (lf 1157560360539963508) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260709) (lf 9076861018447473901594) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887797112474236461066) (lf 3514795) (lf 8781713126461723738162) (lf 9887797112474236461066)) (node (lf 9076653868811560468630) (lf 7896044218846057807900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 17247272972) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 891803990382395404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028833030774806) (lf 684626312694005776) (lf 9224416987425234813010) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 9371909852132142661672) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 909815645750247450) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501002938) (lf 8781397854696597929998) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1315079681447624741) (lf 1144008871808360492) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127557846040777) (lf 9371783754641110941742) (lf 127557846040777) (lf 127557846040777)) (node (lf 1925349) (lf 17248911468) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 8560199059796312801302) (lf 3318163) (lf 3318163))) (node (node (lf 3288719405) (lf 7526956208386795044880) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9372026955618059157562) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 1107967979624251400) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457327) (lf 15838576676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 113261375783055) (lf 3211631) (lf 127556905664586) (lf 113261375783055)) (node (lf 16711622809) (lf 6346436652957855711262) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 141303619682316) (lf 5973385289) (lf 5973385289)) (node (lf 1684412239320891446) (lf 16375513100) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404369013426501148682) (lf 1134986279256612880) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516153) (lf 8855247897879028072492) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 141300532297764) (lf 14832803997) (lf 14832803997)) (node (lf 139105067245789) (lf 8781559984283183562766) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 22542605918217) (lf 927841584031490102) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 9298140893534214635566) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361843598065704) (lf 1157560357452955718) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244303) (lf 9224480004834669281302) (lf 3244303) (lf 3244303))) (node (node (lf 16174686377) (lf 6862963493724590800912) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 9371909873022863589454) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 15972810760) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506497) (lf 1062964968028782628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 936845490254913678) (lf 3228023) (lf 130857722298476) (lf 936845490254913678)) (node (lf 138001528610995) (lf 7896044219945569435678) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 1157555955648282638) (lf 67626206978075) (lf 67626206978075)) (node (lf 66528440393817) (lf 1044950569250865164) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14832345243) (lf 1080949679992627228) (lf 14832345243) (lf 14832345243)) (node (lf 2105533) (lf 8043699245025388494892) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1157540564095877158) (lf 14967070927) (lf 14967070927)) (node (lf 69826975227999) (lf 891795194289356822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 163831125229612) (lf 954873077803057219) (lf 163831125229612) (lf 163831125229612)) (node (lf 61028197556295) (lf 8043618185729653817398) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 1157554862176436328) (lf 16040960235) (lf 16040960235)) (node (lf 3195163) (lf 108861986488346) (lf 3195163) (lf 3195163))) (node (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230546) (lf 9372026973210245202010) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192107185) (lf 1062927584632881164) (lf 132507192107185) (lf 132507192107185)) (node (lf 3391821) (lf 9224263840848648126502) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 106507) (lf 3473751) (lf 9002902918560800620594) (lf 106507)) (node (lf 105015642841255) (lf 6862972507520915324956) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038389123694614) (lf 141302814277640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867061) (lf 909811792090447884) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033116695) (lf 3416479) (lf 9224471024023693590598) (lf 1252047979033116695)) (node (lf 12685107357) (lf 9150359772062875484200) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1098966829831716886) (lf 122610245001371) (lf 122610245001371)) (node (lf 1702428837122097210) (lf 6125012664882062114830) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8191210140627843104918) (lf 1080956277062393896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362935495) (lf 9372062976718496792620) (lf 14362935495) (lf 14362935495)) (node (lf 1826977) (lf 17248600134) (lf 1826977) (lf 1826977)) (node (lf 2105597) (lf 115458787917846) (lf 2105597) (lf 2105597))) (node (node (lf 61026049777679) (lf 1144031961552699459) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 8855364999165921312826) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 82464848576520) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211559) (lf 891803990382395428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 25840603766799) (lf 3228003) (lf 9003083062545895768114) (lf 25840603766799)) (node (lf 8120639541) (lf 9297996768450533867548) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 270348) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 11945787404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972878685320454294) (lf 783705504496336912) (lf 9076870070726705397868) (lf 972878685320454294)) (node (lf 8523341855) (lf 9372026945722454507560) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1157554856941944858) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 8560090969007209201678) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 918829986596020270) (lf 1368103) (lf 1368103)) (node (lf 12175256454401242972170) (lf 9371846805035894243374) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 15906709733) (lf 16510099574) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 9076707893861119770646) (lf 3449251) (lf 3449251))) (node (node (lf 7583703085) (lf 7379400270195359711248) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 9150503904843137646664) (lf 5436416017) (lf 5436416017)) (node (lf 62129856700463) (lf 945840589646282760) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227955) (lf 16778215460) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9346855575561) (lf 3309935) (lf 135253487173706) (lf 9346855575561)) (node (lf 67624059232283) (lf 7527046288075924013086) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 747686058359308302) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672183) (lf 1062958370958917644) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102265185861787) (lf 837753098071392280) (lf 102265185861787) (lf 102265185861787)) (node (lf 499761) (lf 9371765739143089799212) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 141303082745892) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8781695092272004923406) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128104984289447) (lf 1144014369366499382) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802504266) (lf 9372062977818008420398) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835899593) (lf 1157552661139882058) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457297) (lf 1062934181702828058) (lf 3457297) (lf 3457297))) (node (node (lf 1378133375436881971) (lf 8043618164838932889616) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 9298239990318203011150) (lf 120410953392339) (lf 120410953392339)) (node (lf 1080995317913600174) (lf 1044946171204288520) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3227975) (lf 1108013059601661988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 14295474329) (lf 3342711) (lf 135255903092846) (lf 14295474329)) (node (lf 1126004373065261234) (lf 9297996769550045495326) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 50033349713947) (lf 1157560353694859278) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955257345633878072) (lf 1126015363751493644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044242358287) (lf 783713201077731358) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 9298086849239174463532) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1157560355305472038) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711701987074490430) (lf 1098960780235407382) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1417261) (lf 981896874993221699) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 9371864823832450269238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1126027460996972648) (lf 16040943819) (lf 16040943819)) (node (lf 3375389) (lf 129752707727386) (lf 3375389) (lf 3375389))) (node (node (lf 12685058227) (lf 9372026936926361485336) (lf 12685058227) (lf 12685058227)) (node (lf 134704738771155) (lf 9372081028500401651824) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445818464107209818288) (lf 82465788182540) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3359055) (lf 9224281855247157641254) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 5033287691) (lf 3440987) (lf 8781560004074392862770) (lf 5033287691)) (node (lf 105015642742935) (lf 8043591149838238384156) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 135250735710216) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675405039931916340) (lf 1107970178647539724) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782210711) (lf 3539325) (lf 8781713139655863271498) (lf 118209782210711)) (node (lf 16980091061) (lf 9150395800859894513704) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1157562553255018518) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204713140443) (lf 9002704740385986658318) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270367) (lf 783720897659125804) (lf 270367) (lf 270367)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810593) (lf 17248632906) (lf 1810593) (lf 1810593)) (node (lf 3187075) (lf 134150485868566) (lf 3187075) (lf 3187075))) (node (node (lf 105015105872015) (lf 1144034160575987779) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 9371900854828492554298) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 129749619933192) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326247) (lf 1107976775717404708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9961448981879765196810) (lf 3178857) (lf 115462009143366) (lf 9961448981879765196810)) (node (lf 12416639157) (lf 8043708243428550230044) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 108862456250380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298276040562678857908) (lf 1062947375842476044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50029859676187) (lf 900799095143686160) (lf 9224471046013926146158) (lf 50029859676187)) (node (lf 17114325179) (lf 6862972516317008347180) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1125988427864424474) (lf 6241755165) (lf 6241755165)) (node (lf 68727732019261) (lf 127552879132686) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 161631833489447) (lf 981880382318731310) (lf 161631833489447) (lf 161631833489447)) (node (lf 129207314784459) (lf 9150512897748741242926) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 1157536168196784198) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 9076843001849941131286) (lf 3383707) (lf 3383707))) (node (node (lf 11879702701) (lf 9150287701274697891856) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 9372026963314640552008) (lf 16174948559) (lf 16174948559)) (node (lf 1648379043718479918) (lf 909824986230177800) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3391797) (lf 1126008766681628708) (lf 3391797) (lf 3391797)))) (node (node (node (lf 44533509398537) (lf 3441009) (lf 130855977467986) (lf 44533509398537)) (node (lf 3959840795) (lf 9371720695450234617886) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 17248141326) (lf 14564384921) (lf 14564384921)) (node (lf 140204310192311) (lf 1126008766681628684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119859250970779) (lf 711654507528044572) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564861) (lf 7822257251347178405932) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 141303753916452) (lf 6376087583) (lf 6376087583)) (node (lf 9445872513900345000124) (lf 9224470993237368012814) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127555161366694) (lf 954865381221621818) (lf 127555161366694) (lf 127555161366694)) (node (lf 130306960629963) (lf 9150422829054728552500) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803241) (lf 1157559258209747018) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277079) (lf 9076545766473557393434) (lf 3277079) (lf 3277079))) (node (node (lf 102816619602099) (lf 9372080975723843518480) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954121427) (lf 9372026969911710318676) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 62129856946281) (lf 675618010907656204) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424585) (lf 111061815083046) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1482909) (lf 3449251) (lf 137455463252086) (lf 1482909)) (node (lf 1126004372998078618) (lf 8043699237328807100446) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104575551798932480008470554) (lf 141297310793750) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905641238713) (lf 1108015258624950284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915343) (lf 900806791725080606) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 8043744281021662281772) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 17248436274) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388927) (lf 8560036930209727168534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7315234829) (lf 1144026463994478659) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644899552838074382) (lf 9372062982216054931510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 1108015261510713452) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490077) (lf 137449289236506) (lf 3490077) (lf 3490077))) (node (node (lf 1499191) (lf 7600770212876601507868) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 141302814277665) (lf 16443416787) (lf 16443416787)) (node (lf 16846332147) (lf 909809593067159564) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 9224471006431507546150) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p34419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2acc35385310d5a4364698478d8f4a04c4393878c8f271ccc3c950d99a4e094488d90d91941446e0c9911b02f64364616511b8606446686b816ea1b30c0c86c46a78d4e1aa429a860d19fd0f4e18183d2a22f43bc3d04cef800633bc09a51058606185c30a81db220a0f4a88ac823100d444e0158c48a21718648874b7d8606186c887472b90aa2012353cab3221617fc30286a71a4e1cac65d8d8f16c30c0c12f90fe8e572d8409b81d305ce0bd4113872a9073064c0b8472b88da2df43958839060614b25bec3030e321c5c3dc880503b22df41e9511182761e5e2968797111220d25b0c203197a097c101846d16c1443e1e9910d900a1cac8794b619b1e0c0c0e987190e2e0bd41778cdf03fa35740f787bb16be2d843978615100e0f4a885c1d30d521c5c38a82ef05ce442613a86aca20f0c0c1ea81dd220b201c41187baa207065c0a04ab38d521c5c38a860b09322acc356510182a204fa87fc20317c714b45f181dca1fb1c6438a82f505ce1984331842f04492df630c861b16f943ee3cb87230f6a077287cc14121ef43343da50f584060772879c8390a5943c63d990ef910e1e22868cd5d17c614b26aec1ef03b51d1644387449aaf14b40ed8be390722d3642a87b88e4b21c43924b25a1ae05ca58ec64916ad0cde1808025066d2c6e58e833895771c6c38b8be316352ace173813705f2069c12885270a3a14d46988ab306c22aea560c7a90fd3208c3f44abb85de0be40c2871b0e2e34bc665819315812ace09b82e705f2069c38c87150a7614dc559866303fe064c8688b2495672acc0c98b250f4a1c9c41b8b4d1576337c0a88d7495771c6455d89430a592d3666e81511ae52c960c990c702ea00946584abb8cda2aec1808d5695670bd417c813702ba2acc68f8d391a6a0c0455dc66d21b232d2559c71b0e321c5455d8ab30b6a2a72590c72500052c765f087e68d531c5c38a85330ae215e435486af163a0c0428e8515094611b409b82e705f2069c2998d5d196e35ec011819316420ce43f287e90e461cbc3cb87a9169a097c68381eb03fe0502590c1370e361c5417a82e706d60dbc6a48d5b063236042168c91045a081c59085b31649357658e830108da04dc17382f9034e357441b87270f4a1f9c012833721de064c69850ef97c605c2876cc990fc935768758b1c9ab71c6438a842b0cc12f8e38d87170b0616145aa4b1d8a3a1454251813705ce0be40d385330e321c546588d5d1ab600840c98b1d17c61984331842b03fe34fc86fc1411ac31e5c3918cd18e42000a5f1c1370e321c5417a82e71ac214b469f89471286437c321822d085a24f258ec021106e1c9c3d2817102fa3342560c17d15822c6e563857f15891aa609b82e705f2069c2bc85710a661c6438a82510d522c6c3318b1d17c635746b08193218e1e9439388370a5a437e38c87151262251c322894297c7094458e83010046437c5f150eb860214b25f1c2511af614b441b87270f4a2f8a872c1fb0c6d438e09990cb800633be3c488870e392f8e8638be2969b431c6bd4b1d99622d3418090e496370bbc173827503a6094429981ff16362c746588b4d004a357a58ec13705ea0b9c044822d163a33bc864c02102e933be0ff90d0963b1c5438c8661080a00840c98d5d1af60c0458e90cb0e5e1ea45f1c173167705f466c4b1d8326357438c87150cc210ac677847721c52c6e29982ef05ce09d40ef8251026e0be40d385270a2a2c7458d90c916760f9c874809f073e2f8a6aac52d061e32ce41a8c9991121f525a6c19319712cee0c98c98963709440ff82ef05ce09d429785330e2e1c640ef8637163a2cec09b82f516362d3411690e91aaa32cc658830321cb009486ec52d190e05d286dc8710f4935566aa830108ee436a64cccb91aba11dc6b34b1b85de0b9c13a81df03fe094409b82f9034e149c28a839f1636326465c80211abf43440ba4c999a7e07fc1288c9906de43546584c9984a243646564be18e4e2cf641b852c96371c6438b8b1b167e185c5a04b3b997643546c34b1d8a5e14cc38b87190c6e04dc17382f9034e149c28a90eb21ca0e7c59d83e717c2027c64c8b1d167a35346af836f1b0d326628a8527073e04dc17382f9034e2f8e0c9819100a631ba5f0c13705ce0be40d38c9921922c7259dc7190e2a148c28a8b3b16cf198410e843a967734fc28a8527073e04dc17382f9034e148c21c90db21ba2d9c6a68d871b1e0dbc0c9840b16752d9e09b82e705f2069c38c8717163a064c6c48d4b08162d9c5f0861717c5439629785330e2e1c6431b90eb026e0bd41738b4d045a43a487250eb826e0b9c17c81a7197632e40c98b1ca1d314cc873c42d07cd43968718d559aaa0c0c86e50e380460c0438d871721be35ec29688370e4e1e943f38173066e43862c1858517d9437e18090d8963b1c6438b8b1ca1bb43646ae50db9ace436686390d78a5a321e3d28c7d90e220da5a6c13705ce0be40d387190e2e1c54330821d0856326463e8c872192322423b8b1d969a2d3c30b8b1ca1971f64865872d0042000a86ac19321a7431c868c141219f1e8c866c8890f2d432e6568cb919620dbc18750c983263252863c021032605d269fc2ff060234fa6b8c1931ae133be38c87151a0633bc10d866299df359c0c98ceea18b050c0ae50c38a4e148c860c3110651) (ReplayFast.packedGroup 6 0x2efc2a3800b182d2dfe2bf858516252dee38d87190a4e148c5bcc32b0ac92dde30190e495e70be438a85af0e2e2f2c38d8bc705de0634579858123650c261848b75996614b25b9c49f19692d6e67982270406142256bc8330a592a863bc88970ecd218639c88608b5f1c5c38d89f10b5716bc29785aa93e30be43f0c2ef030518fe43187e08c7318fc298863893ab0be417a815c8a131c542848b770a4e0bec17c807113e22752284c509144b149c28e836893e31c5438d8b7b0e2e2e042bf850905f20bbc624802b03122b5a43ec0650eaa1cdc3b480b290bb0be4177818c8a131c5438c8b7f0e2e2e0438582f505de0b9c2be8b750a1214c429b853b0cc62ffc6ba8d730ce2185430b866f16f22d6c04181fd00fa28940f589f109820a4442e80b30ece1cd43bc889501ce1b2405c885f8d1209ea42ec7150e2e2e0438c8b7f0a1214dc5ba853b1ae618545bc861716b6148c03e89f10a4e0be417a8aa08a132dd42be87150e322dfc38d8b7b0e2e2e0438585230a3a2dcc42f85050a12114422b8b7913e2100c3098077144a0a4436588950e6a46fc42e89d5037a17a242fcb730e2e1c5438c8b7f1702148c28e885f0c2618542018b7890bf2dd42be87150e322dfc38d8b7b0e2e2e04385852705f60be442f8a2509820a448e286cb05b2225439a885d2369217e38d8b750afa1c5438c8b7f16f61c2c8e3867710fa1cdc42f91bf13aa472e0de83b90bd1472614586caa38f08f411b89f100ea2d6a8e2c291098219dc36591c390f6470644b8894a37f149c17d82f900e146d62f483b900e227523cac795027d2dce38d8717236a169c38a871916fe2e0417a82ef05ce46ec29a860f0c1645945ad86171b222dca8dec53b2377180429a476d8a7e0be417a81648e7b1cf43b651b98a4e46e25bac7150e322dfc38d8b7b0a822dd4293853f2373148c19751b79a0a09846bc4b7384ee2dca8dac5730a5e1c6c38b85270a3a0be4177818306c616ba550c32f02ca2dd40058aa09b2336441308d0aa36731240bd8cd6a363183413981eaa35f14c40f551ad9af6064c67951ab84c2441a402c3d50006201442a8728a35309cc06b51a7821203623a0c8870e8146963cb8140a1fb198c6c0479f8f3e43f418650eb84022aca3d2c42d06311c9e3d28727106e43aa8d1c177190d28562af8686851f0a3c143828314290a3e507828f146d46861e1832aa303460407551898a2a1c548c4517d8a1a45f41fa519f8a1a1bcc4508824a33304a42649198a33b0b040e081430349466e0df8188a33313bc29545fb8e360f242fd5197987230f417e519589960d8a8c9c71b0bf546463e482dc990f14b46438170a31f15dc2e9518d8bbe16fa8c5c3e107c6182c253517ba2f60b728c4c3a1074a15dc2ea457b8af614d28c3c6050cc120c639e8830a30b050c11251838e6e21f28c0c50d0ef2225c413517f8a1a0fc48bec827101b225c406482d8e7620b4286517b8f8e228645188a0a2f31dbc3adc8890eb53f567ea84771f951dc64388770a2ef332c66482fca2eb146419751738ae216b28b8c26f042e45be30681eaa2db158c343516b838e0a6c0c14ce38af20d82670cce119c60bf28b4c12b22a6148c17e51678c0a14d28b2c29b03f9458e2b891618a6e14d2089c1270225457e23083c3065d45762b88534a2b71dcc8acc8550f4d2b0619a8ac102e5455e2ba91558c1a14d205bc12b08d202da8a9c12b016d454609382bd0225453e3548802a2870a448a1514d808a1e648a5c8710e9d1bde38684e30ded452637c8668a28f15d429a51458e1a1bda8a1c70f09820b7407587c92283225c3bc513f8e26179c89ec2dd10c2218c3e6513b900644e6438888aa26f182429a48139146204a3fbc8a30fed34fe2c48cb18f422126443884897bb1e5c09e4835906a14b25ebc79b0ebf21543af4b398e361c5c38a8bdd0b6a2f5a55dc71715762ce23f3c2f905ce15dc0d346a7826e1c6c38b871505f20b9c35385750fce183435586ad08da09442e985d506d6063c0d2839d072e34fc89b8cb08fb3208c3ec51379a7e44ca658ccb1004a0ce456081748e671e7c1ea8733101144d600e819102e944ce86b90c88f2b43bc3ca513182ea44be39987aaa25b1ea4895c0030e5f1cbc396512986722b0486451278e661e7a892c79f061e43f639987da8fcf1a9c2ba81370e361c6438b87150a3a14543f386050d561ab487e85d30cc2198c236825109460dac20281ff071e44940ee91070f6a350c391c72305fe1f5418751259a06340488ec30321b143ee07b80cf008a1dbc3a6c8890e9943e621680a88fcf1a9c2ba871b0e2a1f9c2e94ab3a1f605023f3c2e70d4e15d438b871505de2acc3f34b61840643e487a4ab386d62acc353911d09320e3c5b08d3905fe15d438d8715040617540c781410f3a1cbc3ec830f0816349a5b0cd431a9e2d84656511d85ce1a9c2ba87170e2a147428a82ef223a128a891c0f50151446e181911a95671a9c2ba87170e2a0bbc1738ab31a064476305910895673434353912115660f3c28e851508da447425151218aea447e38d87150ba54476181836b071e340488dc40b21b30c3c1ea87d511122002559c6a70aea1c5c38a82ef05ce1f9e13a86b08d5321c43f346a78e2e1c5417782e70d521a9c35886ab0c1a09d238ec71d00051a9e35487170e2a)) (q (ReplayFast.packedGroup 6 0x1c6c5fa82f905ce0bbc17a805b011245a44fb823d08ae149c17d807113ba1c5c5fb81210e16148c30a876d0e6a1d9c43d80b30cee001c29f832f177d07c638a871b05f20b9c17782f500b602248b489f70a4e0bec03889dd00ba058c5f7849b03e22efc0038c1083e31c6438b85270a4614741978403010a14e431b416380ba016c04487170e2a1c6c5fb829101c21c645fa870b0a46145417d82f905ea0bbc173846d0e6e140c26d84df09b22f645488be702360e4421d84410c0e190406e83f303a647d48b489f702c608f429f86750cc621ec0ef873516da1efc30b81f087e71c6c38a873709b22f9c02d80890a46145426d8bd905ce0bec26f8a9102360e4421d83cf0e2e2fdc260805d01720cc41f9873f1036120c344846d01c20374177827687e71c5c38a871b17ee0a44260812107e51cde02e80b906621c5c38a871b17ee0a4426081210a4e147417c82ef01ce1ddc3bf873f0e76206c44e847f079e1cdc0c48b1306d21e1239bc7170e2a1c6c5fb829109821c645fa870b0a4614742be86cb0c2618542018bde87e71ddc073405d80b6022438d87150a2a0bec173811715220fcc5f780bf09be30b439b805d13ed1f260ef827880bb1c5438c871b17ea08f422b871717ee0a4426081210e16149c17d82f901ce1de439a8767104e02cc286805d23691cde38a871b05ce145402d808905f6045c54880bf0e2e2fdc14884c102421c2c293851d0e6d0fce38b87150e362fdc14884c102421c2c293851d0f920fcc4fb8737a3da039c3bf885d0e7622748f586ca87e71f2438a871b05ce145402d808905f6045c548871717ee1c645fa85230a3a02340458be70a120fcc39b8bdf07ae129421e85790cba1ab239bc23d08ae0a4426081210e321c5c38582f505ce0fa430a8cbb01ce18e40fd8779112a08a21f9c05b0e2a1c6c173851501120bec08b8a910116023438c8bf508ae1f24236871717ee0a44260812104a222645ef86151976039c31c81fb0ef6329c39b9107101e0fca3e4c7150e360b9c28a805b01120bec08b8a9105de02f45d78aa917be217c3e44aa98e2a1c6c44c807b13ed226638a871b05ce145402d808905f6045c548871717ee1c645fa870b0a46147422b823d011a2f9c1eb843d094a190434488990c26100a44cc29109821b1c8e18672912b1cd4320887b0ce51f2638b87150e362fdc14884c10e322fd4385861508a21b1c44c8737101e0fd23c2c2ef05f2060c38d871715e616ac5bf91b288970bbc173857904f5016e38b87150e362fdc260805b0e6a1c2c38c8bf5112a112c2be91c916da0a443658615010a2f7a225c05b0e6a1de422587850e2a1c6c17782f9031a05fc58947858e2a1c6c17782f9031a46cc589476d8e2a1c6c29382f905f601c44ee88950ef21c5c5fb82910982048438c8bf50e16147430a86cb0afa4784014836915e5112e38a871b0e2e2fdc082c2910982026609080ea80b71c5438d81210e322fd43b3805b13ee115c11e80ae80b70be417a82ef05ce45a438a871b0a4e0bec17c91b50e2a1c6438d8bf523ee2f9c22588270f0a1c5c5fb84c102421c2c08282cf0466142404c8a9109ca1434083805b00b2301a082c87b0e2a1c6c5548b6d0e322fd48fb8be708961db441387c90f0a1c5c5fb82910982048438582ef05ce0b748f686730c8e142404c8a9109ca0aac2868baf03be09d405c91f9020a016c603476d8e361c5416c81b9156e1c5438c871b17ea1c2c8f6876d0ced47de38a871b15522db443d87c90e2e2fdc14881210e322fd4385852705f60be404d809d1522142411982af05ba47b403e807117be277422881b90cee1db455b4aa98ece1c5438d871917ea47dc4fb8aa908a201ec5ef51f9904e1e1438b87150e362fdc26081210e322fd4385852705f60be4323850901322a44272850d020a00d402c806d13b92aa638a87190e362fd411b871717ee185c385887b0cee14fc38a87190e362fd417c82f52372059455451f7846e048422b80aea3eb1c6438a821b23e7182433151d78246475a3b4c87f0ed11f2e3e582dca3131c6c38a85272312176243ec12310f91d563b4887f0ea947c65ef808316d9058e293852305f20bd40b1832d170147be5f3808f0a1147b638b87150e362fdc38c8bf50c2a185c5ef807d16d933d60ca8cf48f83228c3e051eb8afa0da28f4c8830ed720bc3b54d719ae233c260bc545182d479e2b785d2a3cb02748a951e38446198a8f0c29101d5472630b91c8a3bf304468b831d1a55439639d81230ed602ca554c71b0e2a2aa42a090e495531c6c38a8aa9177d47763c188248eaf1da443f88288e731ce43ab478391461e0a8edc56f0ba947660c185a68e3f1c7c3c451d781662a8407551d58ca2474e3da886d911221b28e8c6ad1b091c7e38f8ad68e531ca400151cf9922341c17a82e7045236041028508a39b1c6438a866297ff35246b2840b1b012dfe38d87170e2a2dfc5ff8bf6a38f18dc042863496ef1c6438b8b76a37f14cc31a4b5b9a0e360417a82e716b546d603889dc90bb2bcc2d78d2f10ba15fc5e3485d8e361c5c38a8bf710ba2dfa872c547156d2aa62a18aa8982f002460b4cb3887619825ffc58316312f1e38b87150e362fdc29382fb05f20bbc038818d13be2c64015858318912dfe38d871516fd2e0638d87190ada1c545fa89f7156e) (ReplayFast.packedGroup 6 0x1a0208ac1270229046609381188e0f1c5438347058e2a1c12381c7150e051c0638a87008dc31c5c37046df8e2e1b7a36ec7170db91b6e38b86da80df04b4037483183ba1ee40b947d185ba143441887d0a3e317742eb48338a5a1e2441951ef82fa321a3e3c7c705b947b616e87d30fa145660ee81750f7345643dc50d982120132659c10901bd31f61ce83188e5b208c39680250602000a5e7c02506021cba428c2ff08162f3a0d6c52d18fa21420d4c1a905c606b2392c01b0e491e7e17f879e8f5b228c3d64c51880a30425e8c663044632ca5e7c47521b1201e38c87150cc607fc4034b678e321c54291851516cd2f3663b841118a12e4e38b8715179a2e4c3468bce900f14b441d8be310462f4c4034b7585fe2dd2445c6e711150bee38b871505f52b165628bd317a147ae35c8d7297a31c5c38a8bd0a3d3042458f80d8a347352c6a78d451aa6468c373805aa3c31c5c38a849f0c0a1aaa8eed14d028147660f7812ea3931c6438a86630cc207fc2028bbc8ea71f143a9475190461d428e1c71b0e32149c29182f905ea056c195856ca37310441874b678c122d9c33151b585fe0c0c6a151a39a96177c6a451698cda193a89ec49b06952d1630a8b44a2771c5c38a84990d5521ce42a8872911b21544464cf580f6028a353c49f0d4d29f653e8d8895371c6454d4ca7893e1aaa54ecd451aea102c6b14a9b9536329c54e854115312cd60c88cf494fb352c2058d6693b729f459a803713b50c2e17f830a9a2f0bfc68b51298e3e04d2892c47917552fb638d871700b62fb43468ba4a2270bfc18785bf19361f5a410c47d0de6208441788aa906f1ae42968697227220da5dec2ff17791d3e38d87150e9d326e43888508f13221c3c481309913102c6aa4be18dce1a625edc46d11171a645f0888a95371c6c38c8a9a8e5f14b4001872f10752f566448c9a967f2f6c59f85b517a9322620584111911356e10c80a8979700945e54d0f86d6063c2ec4ab58e361c6438b8ab4993735ac2068c9a99e31a6489d83d4994f150c2a28b3495372d4c54d85471665313e08480a8989710443904b9b8c8a2f8a5cbcbc30e361c545cb85b5173530760ff8be28f571eac34c87c511211f562028d548e430bfc18780030faa22243904c1785fe102c608d10d07a9201e40383d4980f2cac3468b5497ef1b9c2e04b1f80e6028258ec7190e2a2c745fb86450c862c7a5fbc7150e322c74284864716912fd60848052909f22244274bbda24a050255acbf3156a151c5de4bd38d221a3c02e4bd1958a2f4c3468bd097df09948994be7a346169a562c7170e2a2e545cd868b17312b060128ac095872b142d98ac297bf2b6c5078029139d2f66625817f1af52f16571868d16152f0e2dc85b700b52eee65c82651b192ee601c803b14c52cc65e28bc30b022bba3a7cb31177616d45dc472581ee011400187250e9d2f2e1809128978f048411c80b29783001c0da802710f91886310862f0a692d1e0e4806c964713c43844b1d96462c745a3406f879a07440374bbf854a1b825d7c3c3098a14aa2f3c7130bcd2e0631884cd0dbd2dfe38b82490c4e1a0a5b6c60907cd2c6614886c8962715bc2ed4abd875e0d6a55bc50d23ba041a548c44d011a02ba075c125005212fc07549df82420a3401380ea90f718041ff83e48eaf08f422b850d0eae02ba17dc6050d59017638b871505f6149c17c82ef00e2277c43d81830e2a1c5c5e58b190056017243dc52705f22a4438b871b0a461474177836306d215cc43d8391062a0cbc29b91d890f71c5438b852705f20bec038887a8f3f1e7c09f4a919522317a554c18306c616aa548cc110e2e1c5417d852705f201bc4ef8057187929366398c690cda31da525c797027d20f641e852c9473181c6ad487b93be149c38b87150a3a21ec5bd853706d22f1c5e54a0590ca1d66417875893ef06f41dc806093bb3514646840d1ac522662fe88958a7214d243dc05b0e2e1c54293852305f20bd40b2832d157a305c5e0485f82fa335242ec17d19411e1626091e10f0a1b2a3f0c42d0145017638d871700ba2bca3dfc123047a115c05791e90ced1e1644e877f905e1dfa3bcc5fd0a690fce1f98a4b1472032450243f387e629e405f8baa8eef32e42ef8cb48edb180c0fd81e88ecf0d2c39fc57306d11cee30090e68e6b1cd4132825f1a1d1cde0648cc08e6b33041308ca689b7150c11d8483a27a17a21f9c0c3017a2a320f8c26502e5058e6788d750406341202dc1f100b6058c627405b8e2a1c6c02d8a4d0e321c5c03f80810c71058e0b187150e36149c17c82fb00e227740f8851d05de016c52680f30a46307402b8c7307e627dc0038bbf06c60da4195857307220d2c068804c87e71c5438d805b00e629320f8c7150e36016c526871717ee1c645fa86150c2e47c20b1c7150e36149c17c82fb00e227743f08af30e361c5c38a8b130b562dfc889405b80b6217202ec5ab16fe312202dc52700b614741b1405b8e361c541f98bdf05f20b9c17782f500b602248b4871903e214c402e8b810aca059202ec71b0e2a017405c83f317be07c438c8bf505f20b9c17782f500b602248b489f7047a115c0b18bef0936127c38b8bf705221304090870b0a46145407387790e6a21ec8dc853f0cee19d430986170c822db4308843d03c247ba1f9c7150e32))) (q (q (ReplayFast.packedGroup 6 0x2d648cb8be782f620ca5acc2f905ea0bbc173917696a30bbc38d87170ae6169c17c81829537005c64345afa5da34c497685af028e345c9788a9b1a8a35c41b585730e2e1c5419d8c47002e2f9c35591c91af235d43738bf716b22d4442c868f22612f9e2b9871b0e2e14c45f34a9b8a46149c1948a9aa5e3051c67352ef998a335466c8a9b83262a6a976c71b0e2a476a975c5d10e114ba61228684a5cf070c03652e5824a143441287390ed2018c16c80b2a5c70a5c07952e18986129a96fd2d300920d1a96ec2a103114b6e2978327062e11742b252d982b2052296bc1c50bed4b560d481ab03820522969c2c702314b462308459062549f62ef927d0b15317e62e8c5f0a554b3e305849d07c9152e336854aa1a707a40f3825103fe434a966c05325970134964c1c300e148860c79220a58f144c21e52bd831e059c95e52c588160c3a927c23f0451323612f924e9917323464582fca587042c0cf8052a58307fc0a452bf83fe456295ecc1d02954aee103813ea573127493d52b786d60c3a95ac20503b94ace08b8052a5630a6c0df82fca55f45bc8034c45988a310c17e52ad8872028a0e5c1cb0bed4aae327879b90e61e6a954c0a108be10e2953c0f5012d4a9636184b30fa14a8e205830ca54317dc94fc3bf062945ee8bd86f4806703840194b47878e2d1a94ec17f00614a6e18d8405062d4a662028650a52f2d3439452958c160f941f1841909254a4e35986ad058a2c8a948c6b50d560a64371528f828615b2946c29f0dc54a2e1228682a5130e1c117c325062908ae11782e1045543d612f90f4a50f182c1928327092649ec1f2842507f614aa942c3fd07c915263368548a50711b4202927aa50318fc28644938912124c295527f8d661b8c16f8708a4fb212456b527b8c160f9a93cc57524c149de3ec830ea4eb05641098148a4e70f142fb5271877e17da937c1ed0c7149b617182f1045149ae3728650a4d3177c2a65267833a49960ab8146a4c703bc06c52618bfe225290cc4772431483e0be80250602483a92fc7510f5149763418566a4b708f43e846b18dca1abe35885330d5d49660a78130a4af06540b8525586de0c3a929c207028149463ad8096a49f080c8ac524d8f0e0b72876d0ed0671492e0c88140a4931ff4286524783de04d2922c5690aca0934921c45d0d05490623683d4a47f07bc0ec523d829e2f7291dc25103fe07aa91cc17d026948de0c88170a46b0c741865233829a0522678ccf10a5948c689587bb03b109c6120822884d709ac13882fca45f1a6c29a522d8f7a0762915c17d244548a60be9200a44f0efc0e79192a44b05fc714522382aa04c2910c1ff0295487e0ff81d5028a0534097521d829a04c290dc40522d9486619c914f15212af6590871d21b643bc0b9813504a22af290bc14d028d48560d18146a42707fc908c14b0292063c0a692109007009423b8a9104be200c88390db03fe05d40c7814aa4231e340b846cf8bfe1b3c35951f1831e47c23a3c05716421d1c018520fa25648363c887a92401482e0ec90f1a1e204d2904c2190295481e306821903d5481610c91b09633009458c520384be20c2900c13102e247fe0a691fd831e051a8fdc66d23f320d48e2c86d0c9d461641688aa91131834444518184a205d22a4c64b0a921b942ee85d2a2db0dac18c51438c1a09cc0f44cf1a22a0f425e3d10d15212f066688c9906190cd61a98334963311dc12f833903ba1ef43f5488984e646c40ff8888958318340f44abd83da07a2548c47707a928563f4833891470dc4187489782f638c2444c65107aa1b9423686b48e670c0c3994887860633c226dc1bb09b521fe090918090e30edc5e0475782461d5a3c2c1210f0921a638791c490c704848a1485588a62f1a425c30115811efe38887be9083048c548483f896e2af2417c70f1631208e38c8a148fff09048c247d38e3245b233bc7110ced19d6388867481d3048407440e78242039a379c70d0de51bd638686f48de31c3437846738e2219ca362c70f0d890c3617f830c80cb04940324061824a01822f4c7130bd102ce09180b2815f048c05740b1824602c2363c70f0d8d1b2e38786ca8d931c3c364433586020cd219cc3010671179638985e48f031f4c3c047e3905e1ffa3e2c82f0fc51e1e417878680071f1400147bd8f8a1ef23b1c7c50ec51dd641187748ec3208c3b0474990461d223fec8630ff91fce43187f28f5f218c3d7481590fe2052407c87f101d1f7e43f87de903b225c40e47ef912e1fba40dc8a310351dce42a8772907721c4425474790e21d1a415c88910811d0e44487429053221c4344827910e20fa296c83b0a591436415850c904b20a428647cf904e14323e6c8250a190b763e782dc8e631f3416e40038e62000a410c70f09ba1a2c259882087a30c0c1e843d586060f52031c12500c50c3e17f830e820f047c08351e18af24782591c71516452e0638b8b80977f1c5c5df4b47825a2d1a8fbc295233527de09289f6a3971c4c8e551a188c246828cac3c323294596123916496732f0c59c4071825a01c2035c12d00d501a6096806880db04b403640f3825203ca08dc1270235045e09381168bf31c6c2fc45f78e3617da2fac71b0be917ce38d85f28dc71c5c37146878e321a1a384c7150e111a1638c86848d071c6434146818e32) (ReplayFast.packedGroup 6 0x10448fa8d9497070b9c17780b904f6145408b85b515ce099447e8bee95cf354c17f802119c2321a530c52f22760b9c17780b904f606cc28a81170c6616c44e782f914720e440d58acb032a29841328d3c95c314bc5c18b86959716bc6368c7b18ee1b9c02d805d0bbe1ae4634853918e518ce4e78b8908da14bc5c18b8706d606cc89d85310a46145417782e70c6600d413d8acb071e46240c78ae10e6a2b9c0f48441010a0f8a570c2f905de16bc0c48527006a01b428e80f3171a2b8465b8b8b18592e3617c82ef0b5e06246488c29171705fc5ef4ae1803643ea565c2f905de16bc0c482e704f6145408b8c9519722f6407b8bbb14a918ce2978b83170e273c0d9913b0b5e148c28a82f905de0b9c13d81890c662b2c1cb838f18a6318c6368c7b184a11041328bcd02fe2b82565c2f905de16bc0c482e704f632e45ec8bbb12422b2a319c2f905de16bc0c4852f22760b9c5c18b8704f61c6c38b871515ce2e2c54d85d51af62f643194b8b8e321c54298866303fe14bc89d8b83170e2b9c2d7871b23ea2e2c2ea8cb917b234240108830971747d438c87150a62198c0ff852f22762e0c5c38ae7139e063c698839718a6316c0109158971314bc5c18348970f126c1a44b838a4e14742d78368964f497c0224ae78e361c5439a91f5153617545dd4adf8d722ba256dca6f14d2023c4f44ad98d1629e242ec5af19c2099442e8cb6959716bc6bd802119b22afe0be8b24941f2e5c59349cf8a5e273a0d9c52f0366273e2d785270a3a0da41a3463395ca2ba42bf8ada836706cc216852f085e18cc2d789cf07ae28941a449cf85de0b9c297913b04ee14c42d7871b0e321c5c17c82f507ca126c19d8735139e14e40fe818513aa2b7c5658ae515ce2b6c57486190afe35f24eac5af185d273e68b90c323be1cd417782e704ee16bc38d87190e2e1c545c38b8b171a2e245c1857f1b022e6c68341b3836614c4391c3ff07c506ce29883e70e320cec24d83e30a5e44ec2d7871b0a4e148c28a82f905de0b9c0428cf500f6020408c92df0a7a063403880a50722470c195821904f630bc39a8acb141e2b844f68ae515ce2b6c4e78ad9157e08dc22481b3076a00a4003887c8c6746040f6842d085e10141b5852f227614c42d7871b0e2a149c29182ef05ce4c6429c863306520f9424d827b235e086454d89d50baa468c9778c2f026a1c8c3c551818a5e44ec29882ef05ce07a40f3827b013e460298cc52f227616bc293851d05de0b9c29e91c3043246bc13d931789360da41a451efa3de333a98ac6130a794c4636187d09a1f009438b8715167a343c86d846d02e609445e99310a62716bc5b38bfea6231abc69e43098c860c22987c26117c547e68fa8cfaa3e71c6438a91f298df05f45874b35966a31ba8d9c20523f135e638b8715107a43cc897872b02ea35e41ea4ce18b5e0be417a82ef05ce36140be8ce0985f46cc0be817f185d2d4e5a98d4c9a1f0c04012883d0a5a44bc3f481710672343c5e18d30a61b1b9c6c3530b880a0f52984c6e70c9534be2d78d2e9a1f1c6c38a802502e2343c19c4ab586361c6438b8ab50a8a150455c4a15804a28525dec36b17794c1e8938846a5e714ec29a4ccb83fe07b40f34c3d8ade14d25f8c7190e2e2fc43468ba695530be41738149034d16be2d78aa896a30c0c59e4a9b8e361c5417c82e7034e06941cb85d285f70bbc17382fb23c209d22d7cccb16a216bc0c78c3d02f62a6a976c66d0c9544ee305913aa39b03dc0224725993e33043928c7aa303126c06c808107c92d465a885370b5e15cc69c85270a460be417381ab07220cbc18a4d398e361c541c785d299cf1f6418547ab8f5605d262fc88d0f4d2d6611481488b5f4c1c2d7853b1a692cce1b5839125e62fda2d7d3070a6e2aa42b98b330b5e2d6462f87190e2e1c546958d39147247343308d2703fe1014181883d21e6449c39583d508da1aac69e880719fe47d48808ce698bf4c1c29b8aa90ae62ccc2d792ed0e321c5c38a85270a46147428a8d311a5619b43a7839118be00740ca8b5712861b9c41e8d3d225e4604356530796a22aa2982c7bb03b94c0e0cb813ca603064c09e478d8f1a05ca50aca1502e9301e38d8717180d2cfe38b8bed0b6a2cfc59452ff80e2012a97ec071009d2d3e8e087ce967f16d45a74a15942a1ea23a7c74f0e361c6438a8b3ea34b064c8d252fb88ea30425aac5b316a9193632692f990e643ca5a2c40316892d3e3468b4ea5e31b9c69c4b27a5e22c9a97bcd0b04be32ea978c71b0e2a4bc4597474780261d1a97acd6b0dce35b2979c19518e54bc62d98b2a966714c438b871b0a662cca8e4c261002e20c28cbc66d106a20ac2a74b799ac204fa2d7cb790b5d44c60ca819318b12b0e38d8715158543960c98c869af311b412886ae9ae3439416e4b538cda353a3a7cbc30e361c6438a8b530b662d5a2d7cd710a46149c19492ed0a2a16bc1cf91df0e9d35c69768d30966f1ab46c64aa98e361c5c293851d05f20bbc55445afa5da2de42d78d3105de0be40c1871b0e2a2cdc5ac817b15872bd45618ac8966f0be417a82ef05ce465a57acbc30e361c5457a85b515f12cce4f885a68e9f1c6c38a874f17862ccc2d98b369537345c54d4c47802e05c25bcc71b0e32149c291853716f116be68b85af029a0be417a82ef05ce)) (q (ReplayFast.packedGroup 6 0x18cc62886608c67101c1e981b30c664bc439ac05b0afe0172319c6330dce017435c87350a7234d239ac05b0bbe34aa319cd6b060618ca353c05b00ba177c8f5463395ae49f44248d750b1a14e435c8d8e880f1c5438b85310a5e101c3558d3c880f18cc39a840708da0f4c0d985310a5e1c5c38a851d0a2a129435686a71a4e094439b830321e62b5c59e872b21de436c3b8802107aa43240b9840f031e05f463f920919891dc66528ca102fa04c48ff816e8e6f0c0c65e8021157e337a39ac1b30a6214bc38b87150a3a145417782e70c6644242524633944a34f2203c46d036614c438c87150cc210142038d6d0a130c0c60844078e321c54298866303fe1984202846d036614bc38b85230a2a0b9c35686a7144a0944203843b022e0bec8fa8a9b194a32042048c590722014a204c0f70036033c8bc8096880f14c4297877705f50f4e298852f0b5e1c6438b87150e6a32442848d850d561a9c67991e30b5e06cc2848d85144a1cd464887150e2e14c429786ab0d5a09442d78d651b02361465b86a719e611b4181851505ce43cc39583d5080a2ffc18c83d30722192408c8be31ab6341a1e9c05d00b611b418185af18021c2c59e90f30ee21cac1ea83d3080a101c20484b906320cec1c88af318da0ec400d87cf019a470441745098b5e06cc6b285090c6632da284c5af0366359418185310a12341c39b864b100e3602325c5af06061c6438b86e7106a20f4879805d10da1ef4395864b07aa0f4430a8bd307d235f493781da8e6f16bc6b283030a621c6438a82f905ea10143308d8117fe1b9c41a8b5b062e0c64427836b0b82063c0a3855b02c914262d78735192206cc6b28689060614c43bb8d810dce1cdc202931306320e44565850903fe086467989cf8f2e440a284c5af0e321c5417c82ef0a12191c0c28c2f162d1cde2d785310e6a324439b87778e321c5410e86628e6f16bc0d98d65060614c46c086e70e6e07ac0ff92f90ca11cde28a8523036616bc6b283030e6a32443448d810dce1cdc21c852f04a2221c236834b106a0dac1c8884f0b82065456547378b5e36042d882f905ce20d4436865103fe313c0d58acb032a2c7239ac5af0366359418185310e321c54291851501121ddc39a8cb7139e10f46c087371a0e28946c286e700ba2fac41a90f310da1cac32883d103fe18540f381fb1af92896298852f0e2e1c5465347378b5e360404485310a5e1c5c38a81d30e6e473c12886e723a1273e2d78735196e14c40d98d650eee0c0c38c87150cc647840ff8d85139e201c68349cf860616c42d791f519e620d486691ad0281217637388868e6f14c439b8be28eef16bc38c8715080a103c3308d808e6f16bc38c871503fe081487e4735817216bc0d98d65060614c429787170e2a0bbc17386331b0a1aac35686a708da09d467991f51b021c962078c108c67008405c83030e2a147428a82ef05ce1a2423c8265094a09ec5d58bed0b6a43720d9c52f0b5e1c5428a82ef05ce44ec0d989cf0c661c946488d8515c2045c13d8cb704ca1cd451c83911b022b2c37380f714f11cd62d7872515c232dc010852f227636141328633139e0dac6a482ff0a6216bc38c87150e6e11b44458d810e6a198239bc53107ce1cd620287208e4b14bc2d785270a3a4c5c31987250bbe16bc297913b0e2e0be417782e704f61cd439b877710ba16d40c28a25196a328429c817d15be32ea512cd1722652176297913b0e4a1cd417382ef04f616bc38a82f900ba20862c087d5830a2baa3bbc2e705de09ec2d7871505f2330457385b5030a338457547378e6a14bc89d82e705de09ec31985b1139e0be451c839103562b2c0ca801d02ea24cc86b47358a5e44ec17382ef0eee18cc2d889cf036616bc38b871505f21cd451c839103562b2c0ca818510ba2b24563868d193e03dc66047358a6214bc89d82e705de09ec39a81e903da18cc3bb8737198203145738a25032647e239bc265195a0bfc56b885d194243bc09a47258eee18cc4e7836b0a5e44ec298871b0e321c5c38a82ef05ce016c570827b0e6e0cec410872514b61b9c132868d195a32f44d187d50cc1296e57089cf0a5e44ec31987350e4a0dac29887190e2a354c66080c5144a19848fa840519f6064c8894a258a5e44ec0d98c9f1aa6273c1b58c4b1b291c96297913b05ce0bbc13d805b0c6616c44e7836b03661c6c17c8a39072206ac5658195180e250439248218b5e1c6c38b82f905de2eb45c88585030a2b9239bcae100b60adc410852f22760b9c1778ae104f6016c31985b1139e1c6c17c8a39072206ac5658195180e2cac39b8b4a904314c41f283e70a5e44ec17382ef04f606cc1e783310a461454220864110421cd404281e89043016c38d8717175a20845d24777836614bc2d7851505ce296c52f8777144a14bc89d8ae10e361c5c54782ef05ce09ec660868d14e51dde52d86330b6214bc89d85af0e2e0be41778a6115c233043bb85391976061465086b902fa2972530c1b30a5e16bc28a82e7144b045c5128b8694bf16bc02d805d0afe28945794a5b836616bc38a851505f20bbc17380b9022e296c02d805d0b02061452f4a5b8a5e44ec17382ef017209ec0d98515022e18cc4e7836b0b5e1c6c38b82f914c22e0c5478a730e6a1a346a98c9f14ca059c0c28a5a94cb1c6c53291131536) (q (ReplayFast.packedGroup 6 0x34f417782e71a0e09dc1308b970fae275600b8c488faf16bc3998d3d1a0e098417782e704ee1c6438a817521b61f5c3318d810dce25ac59e47d79a7a098495f47378b5e1ccc6bd8d3d14ba0bbc17387371a0e09dc13087d713aa063c0ca8c6d072235240a581ff1675275652e81b30a6a0d042d787331a7a09841b587170e2a28e465b80df13aa007463680490fcf1f9c59649d58e6616bc69e82610e321c544ea8174947316bc3998d3d04c21c6438a8021219227568ac87a303fe213c3318bf71b011f9e597868b16511f5e2d78d7b14ba06cc38b871505f20b9c0d391ad165e2cb4345853506822cfa39bca5d036614d42d787331af634f438b82f905de061439b805d0dce36048fa87e7235a275456347378e6629740d985350b5e335c17782f9030a0d044ea8d3d0e2a1f5c41990d70e6d20ce38a8bd30d1a2c323ebc92f0d1624a239bc16f02e61cdc000814d10651cce39981b30a6a29742bb8d308e6706cc29a8d3d0e662f4c3eb868b00b6160452e8735067a16bc38a82f905de06144978af522311f5e69e873317a616c452e871705f20b9c3eb8a39034e101c4a2833d157605dc88c4a398fae34f43998bd3147234f43998bd303661c6c38c87170e2a0bbc173866323ea07fc13b8b2d175a25a40a185df0ace2f8c6824a399a7a017437385af0e2e0be41778185109205bc49690d68faf34f402e86e70e662f4c23685b114ba1c6c38b85230a2a0bbc173818f032616d40ca8bc31672268c5d682770fae47d463b83911a9e052c10c844117ca0f9c5ea47d794ba1c6438a8cf7160619841c884051aaa33aa203cb39080d1cce2d882f905ce28e43eb91f5034e1c6438a866303fe19842028d3d036614d458485af05de06145498ac302fa33140c98141080e1ae4346873314c11f5e69e8a39036614d458486e70b5e0be4177818510922a4c3eb86b916ee363a3ebc7170fae2bda584ca5d0b5e1c5417c82ef00b6017439a81850b022d2a51ccd3d14720bbc1738277106e098467f48378d721c5c4b4883694730bbc17382771a7a06cc38c87170e2a28e43308b090c6e07b45aa8d0d04c22d446ab4b558dce016c02e87350b0229740d985af0e2a0be41778535067e06145864b4b867e2c3251cc2ef05ce09dc0d987190e2e28e4584863703da34f467f826116962d4638a92f112d52d2e69e888b107a34345a0c7bd03b52c2617782e704ee34f438a8d8f1b221b9c4b5888a9473101469e87190e2a198c0ff8b091b22342c8d58d691472353459dc2ff17c52cde603805a94c306cc29a82ef05f216bc0c287190e2e2a4c59b8b3b141e077c31b8a6119b92cee52e857716752cde52e81b30a6a15dc38c87171586359c6c386350c6e0f5c0ef8ae29527297419e834115252cd61c8834a96630d2c18c846d26152cae0bf8c46963b13ac15b919e96170adc37a4b0983661c6438b91c6947b28f453f80bd171d2bce24e80d894b327e452c80c314a92bbe2ef8d668e6b1cd45794a938e361c5c5498aef161615fc5844a9382ee1c6c38b90e115252c5e0a9813c8d530c0459e852d0d52445419c836b26160c62588c26502e92c160d9871b0e322c12583c20103b12c162b2831b061521262d78848960744c459a4b01a25e05ca578d0cb24b12bb6302914695cf05f49084ae18cda177c4d04adf8c0614d256acba9017a2922565c01b23992b261309158957f007486e4a938e361c5c5984a8f95a6160c5b54a7d843202820d9c1b314bb347c69782f505de0be4173917702fa297253cc71f0265299638c8717179216045784a618b5e05f46be4a5f875e0c8252ec3011a1d296e9788d3c93e3008c19c4807a30620923ebc71b0e2e01742d98b10835b06b45fb47378b5e063c0a391ac8c674be498443d3a1e608ee5a681d883770c0429641b393e214bc0d98d3907a634c20d9c633036614bc38d871507a6352c2ea85d3072e318c00e818f0b5e352418191ee83670f4c297871b0e2a06cc2ea8d30836718cc0d985310a5e16bc54d8a5d037608ec5ff840b0e6d08ee0dd871b0a5e18cc1818715106a326452d92b70ba506ee28a8523036614c42978a9b14ba10e40c78a5f0c660c0c1e987170e2a06ec53e8b07167a436c0b782510d1a2cda0ddc5150a4606cc298852f1536297421c818f14be18cc38d87150ba60e5c0dd840b18ee00740b890db16a218ca0ddc7150a5e1c6c2e9836b072e2a6c0c7863306060f4c298871716022c1c0dd857f15da0cec3558aff0d16201c63d41bb8e322c0c38a8b070e362c040c785af180231b46c0801d0c8a0c3c56a87d70286452c86d8a93008601140b6823b0a8606ec1dc82b7050e44fa52fc3d3036614bc38d871513aa298452f85d494c31c5c17782e714c22d9c17d8d0904ee36341308ae894c31c5c2918515087229f45824a5f8e2e1c6c4ea8719162a0174319830307a606cc298852f0e2a148c28a818f1536297421c8b0514fa190c2e98397100e31da52ec7190e2a148c28a8bd090bf16bc42f8d6e94b70f4c2d78bd8944b007402148498e6e3602403c01d190d0f4e4ea83d28e6f05f466f440780ba1c6c38b8b5516810f4e1e98a5f0366101c69346338366349a2c6c0f5031e014a203c633080e0f4c39b88070d16163441d8b50900f14c438a87190cc21dc620285088e6f14bc1a6834908da0c0c29887150e32) (ReplayFast.packedGroup 6 0x29741068d390c1210e438d87150baa2a6c0c7911f06d60074022830b061e03d455a8bd5028602a2203c2550c12183c52e820d0a66447c1b58d391a8a2a74187425b9a7a08cc52e82550a66083488f836b1a7216bc6a4826105fe341c30793131aa908ce11982550a661c6c38a820d0baa063c52e911f072e096c59e90db02de05d40be801d18a9096e17782f90b5e061412a853314ba083469c82e705fe46d4667860f02fa09dc490423384aa14cc38d8715041a17540c78a5d223e0e5c69c85af1a9231b417f8abe841b095469e85af0e2a0be417782e7041a016c02e82330c0609dc12d8d7b1a1216043bb425b841a017402d8d3d14ba16bc38a82f905de101c12d87350b02136c0c28af9067620ca26dc5af04aa08cc301820d00ba016c12d858105de0b9c13b871505f21f5212dc255046617f426d83030b5e360441e87bd04b5101e5e18255046617f426d83030b5e2cf441e90db0f7a101c12d8d80880f09541198603041a017402d8d3d0b0205bc62382611869096e17782e704aa08cc3018277041a136c69e85af0e321c5468382610c9607743238bb28467083402e84db060634f42d782550a66297417782e704b608cc128827703c6182420386b91b02147444581ad08da0dac1a5451d8b5e063c0a591ac880f297417382ef0466095413b860904a234f4106805d04b6136c18185af0a6606cc38d87191afa363c353856511162cf441a831b08da326c64c834b06d62ccc1858d4c846734f4106805d04b6016c26d83030b5e06cc38d8719046635f42c086a70ace053441e879302623372119cd3d041a017412d823317a6136c1e783030b5e095417c82e70d72098468386091b02101c28e81a70b0e35bc33681ad0c660dac20283192625161e0d985af0e361c642b3814d0286335c0f2852783da29e228ec20d00ba136c1e787190e2a148c28e8b4516ad101e106805d1a7a1ae42d782550c12360426d83cf0e2a148c28a818f235a052c0f08219087a32442078b7d16d1096e2d787371af508ce106805d00b616bc38a82f905de08cc4108d7c84671c6438a820d1766017426d83cf060634f435c86150c2e096c5cf8b6301062f6c06e420d89b634f42d782550e321c5c17782e70a4e17f43048277041a341c6be82610e6616bc1068d3d04aa149c3048d0704c2136c2fe8d7d05de0b9c13b871905ea1a2c8828b7d03fa2d7a106c4db0606443426d82550a4e18242fe8d3d041a1ae4685868b0d1a0c0c38c871507aa101460e8666841b08cc202820d1a7a2f4c28484da8467297412a85270c1208343a784db060614cc11991b70bbe2cf441d8c9b0b0e16241a6834706d6059c8c642338e3206cc38d82f905ea159c0ad87190e3606cc2b385270e2a199c12a85fd0c1208346c88d3d17a61d3c17782e704ee136c18185af14ba1c5c17c82f5028606140fe8407167e0cec55d870b0b6a442c5f9420d9a7a1d3c37686eb05de0b9c12a85270c1209dc26d83cf14ba06cc38d87190e2e0be45d685b50b66177c5968b99034e06ac09b80350722012453b820d0cba050c1118ba30ace2772106c7170e322ec432087150a4614543338b71087608cc044820d020e1e1c3e1474f85de0b9c12a85270c1209dc2fe84db1a7a16bc38c87171af6361c68486b904c21cce5d883030e321c545f1883d03fe1ef433381db080a1864678452794b634c226dc2551a7a16bc3a784db0c02181c39985271af61b9c6c04733a61a363a293c74f04aa136c3038d3d0c1e149c13086b90e65149e2938d088e670bbc173825509b6183c13b874f0c0e34f42d7871705f20614574817d10921b9c66c44db8e9e34f42d7825514ba1c6c38b82f905de0b9c6b28d6709b617f43048d6904ee340c35c826112d220dc5d6852d08da16d42d987330fb22b145968d6303560e445828d428e9f017402d8d3d0b5e095438a82f905de0b9c3a78d650b021ae46b4860304ee340c3bbc2610fa91d3e02e82551a7a16bc38c871505ea0bbc17386010c1e09dc3a78d071afa09845d981fd0c2e2d8a3a7c2ef05ce095430782770c02017402d8d3d0b5e1c5417c85810d7236443ea47378d72361a399c5af15de3592385c71b0e2e2a3c5b245278dce343226dd2f51acd112e56a8a8a875702fc51b4013802644aa12aca5d036609542bb853484b716bc65b8d3d0e2a147428a8d65094a449212ac5af0e6635ec29382f90e6e09540c7819525fa31b212ac7d70e6e16bc3998d7b1a7a300438a870b05f20b9c225825117a6096c12a826503d632dc0ff8777034e33cc3a78b37080e1a344a38b430756136c888477783fe16bc6bd8d3d14ba1c54291851523ea08646c086e70eee0c64202843d0ca2126c439899f21e51dde02d85af1922360460087190e2a1c2c29185151a9211042088b9317d62d241d5814309b62aba225c7d70e6e16bc3998d7b1a7a27540ba87a30f42433443690ef0eee47d46c086e70f5611b42258c911a7a1ccc2d791f51b021b9c50781ff0ca2101420883191a91283e2d7873303ce05240f6814d0266335a225c1b314ba14d417c82e7043207ac0a5844b23d206aa3bbc1b314ba14d42d78d7b0e361c6417c82e7034e33cc507874f089628e4648877717ea360463686e72606016c0a685430ace35ba51cc5af028207fc10391f31b0127562d789d48faf1cdc2d787331af6))))) (q (q (q (ReplayFast.packedGroup 6 0x1325c4cb891a812e36096812717170e440264b89893632aa5c1cb710042005c17982ed05ee0b94622849b18552e0619d804c96fb43c40ed47e1824e04ac3f04b7b804a00846574b778cf218da5b9c6070cd12dc6012801718810bf605787690f950b3616682cf05fa02625b5c60303cd2da694b81dc96cf00746114b6587d2021a5b1c2f305ee056a5afc14302b52d6e30682690d59011e1e0804696af091c11f814896ab11e41ea4b5382c6099c114418b833e09d20c3c18705d6062a3aac1bd0772179a221c23d08ae02c43aa8062887f110c288843e96a300dc159810696970ecc25b8824969309040e090c4968b08f43394b4389fe046a59fc301207910a63078b4303d6454415e811908522cfa5a1c60f0586283c08c8b3f89e60f9a59cc533029605240f381eb0576070412381f902c52cde2308459062d2cce212831896630b1427b865f0e112cbe14f8b80965b0e441a34b1b8632175c2ec85750c952c3e2fd929f23252c3618a831908b60cba584c1c5106629f418a4b058aee0e5c1a34b0388ba1a0257cc21f02952bde20683d095eb0f1496b45f3877e17ca577c24302912ba61978316959f0b2c27f8118958f131c3704ac5878645d41b440478386011c0364ac38592297255fc6af0d6a17fc3714abb903611fa55ac4fb155f0b143824aa9862a0c64119c4ed04652a861e38070953b1b4c3554a9b969e1b1a549c7450e952a3e22c844094fb0f242fc4a658346052a1b3c43701490d961b3851b06c9298627d870694bb13ec9754a5b84960282508c4751421293621383e69473126493d484590e62112119c45b0465284619c914f07a9194e12292e90d0e194c9794a0f8586027c27c811a93bb0dac02a804e93ab071c14a816293a3049c0958a7c936f0074001485f881a4472424c27701ad20de30783e290670efc2e681c50bf120861e485f28faf13e408a47d5812e0c3c3b187da8fa711643c3c4f503651dde37c86608e9f17542ed9227028d1cde15e84f301aa045a39ac30116351cce30681e68e3715e41a44719848a4a2c343865322c51c5e32c928a8e2b1174342470b88b20f5c21e46ed885e181c1f146a7849a1f4a32ec44d015d03a626091c122821b2413280e8846f08dc30b8672836f06dc2f2464b89ee0b1432f87048c670a8c2d186e08b5f16bc014802d13a116be508802b136d161e0e880708a57054c2a79307027d148e22d8469014914762ad85348a2b16442e385f689b7464c2fb84938dc215d4203d2610dc50bf655080ae85f711ac34342f989320d2217ac5eb0bad0bbe26284cb07c90b9e3a6875b008a486c04b427f82b208540a4405b80b64ac213ec05b250d09ae02d929484b7016c249425580b609aa119c05b175d083602d91988367016c295416380b60bf202ec27d05be09fa02dc7190e3606cc02e82330bfe096c1818d2f02c633740be8ad700b643bc12a8d7280b7017411985ff080e058c6c38d2f04b60c0c52e857924fa0d341a4825b0606083452e805d0af20bec697852d222a08cc2ff840702c6361c2ef805b1a16363c236849f07aa4bdc3248be282c734bc20385af0e361c6417c82ef030a14540b1866d05ce33642ef8c2f161d0b9e173851502c619b417a820d00ba08cc2ff82ef03fa0be42d781851a5e1c640be81ef15a10b9e28a81630cda0bbc17c85af030a34bc203820d0e361c646848cc70bbe31ba0b1c25b060608346978ad721de06cc38d871902c6331c682817d04ab48742b3416384b60c0c52e805d1a5e2b5c87781b30e361c6438b871502c6159c0a6825505ce2f8c128825f0d5e127c65042e79a5e096c1818ad721de1c6438d81b30ace053412a8565063614542969115106a32640ff8203198a0b9c9518cce82c7096c1818a5d00ba15e410682fb1a5e2b5c87790f3169a101c66a84db10be357412a81ff02c60534554921e8a2b0bd4106805d046617fc17781fd05f216bc0c2825b060629742bc82fb1a5e2b5c877840703661c6c38c8d891a1a212466f91d903de053456785670bbe35d226dc25b0606297402e820d0e2e1c546828be304a2097c5b986ae85cf101c12d8a5d00ba15e417c82e7029606ac1c88b30880f0174890836b14ba0e5c2bc8d3904b60c0c10682fb106a32642038c63258a31da203c20d04b60c0c52e805d0af20bec59e90db0e361c542ea818f22420dac69c8717003a05d412886af08da101c680911b1a19101e52e805d0e2e1c542bc871b0baa063c106825b06060bec59e90db02ea0944357849f1a72097c6bc8cbd081632b212dca5d00ba15e489d8d2684ab05f48ec4233841a297402e85790e2e1c5417782e70d561ab424f8274841b297402e85790366455202eca5d04aa14cc106805d036634e45bd405d846634f41308a5d04aa14cc106911f06d634e402e8d051a020bfc41a8c9906160c74606405d84aa14cc52e820d1a72183c8da86090c06447c1b5805d1a9a35a46448d8e80bb09542998a5d041a34e430791b50c12180c12d8d3d04662f4c128871b0e2a17540c7911f072e1c6438b86b900ba20d459e8c9921b6101c26d8c6316a600745f98bf102e2160c19d817714c9136e12a853314ba083469c860f236a34f412d88351932101c3a686b90a2a148c30484390c06447c1cb87190e2e136c5268c7718ce102c5f444db8a2a095430785230a66) (ReplayFast.packedGroup 6 0x21e444288a123da06d40d881bd1426286c52281cb0b9616c437883f2846f190402f8d830e1e04a409689bd0a4a049c08e85290a3e0bdc8c98d77148a177c0de85430b0247b45058a13115a2214378867308a208dc1f986131482287c8b2840304af18240f5865f16d90246143870f0d6e049c0948a01055604b44de888100be1494179811d0a520bdc04886af07e6360c12b91930d0a1a1c6bb8a450c82184c2ef81bd0de2229445691c123da1b1c11a84b9143e18b4520425780be04a409689bd1842001c0028a3b0ac6282a105c0051841024635b85250a2e0bcc17280910e121c1434185750bfe1aca048c2870e1e049c0948a01055604b44de888100be047429482f70256190432b86551446029c0458231193a1be42fb8a45037a097c3e387c10415017e28b82e50d120c2438282570cae195402f8265024e04ac053851f05da1a24370812d023a04a429482f714e2275c5d48a3113e62e845b7870f09820a44048844d09ca08c41578c8f0d72325c33c9193174a06f41dc87d080bf1a2428b82e50e0a1904383851f05da1b84093811d025611bc23c847304ba0b4c1d5870f00be02fc3f38adb14de1134058c825102a105202fc70f024e04ac053812d023a04a44fd89b5144228bc0458231055e113420a8c8f1032204c35f873d0f8e1f3402f80b084bb049c09486ba84af0c2428f82ed0d121b84093812904ae097435dc0c901861a3c501425d8d12145c17287050c821c1c096812913ce097435d87e7017e26d41dc83ad1466172451546bb85a6115c11e851f05da1a2437083ab0e1e11cc237812d023a04a429482f7100e20b429f8883232619cc35d87d113c602fc4da81bd1465278e0968127138606f4539425d8a3e0bb434486e107560b4c28b82e50e0e16c4382864113c609724f3c127025229d405f8a348757049c09483aa93c704b409487e7017e0acc4da8a170772172c51947e7825a049c4e183b9075a29cc2e48a6c85a7049c094812b13c602fc4f4425d85a20b3c169847308de049c08e81290a520bdc22b8807105a14fc4418865232619cc35c85e514e602fc51942578d12145c17283090e0e16c438286410a3e0bb4370812d024e047429482f702561f9c8c989e704ae29c44eb8ba913e62e9c5d2870f052208f422b81bd07722f1439e91ed01f202ba12bc12d024e047412b825d110202f45448a8b138e30bc54349e7825a0474094812b1462292452389bd13ce291412b825d185f1c3c11e8457037a0ee48f68bc5910a219c33986b90bc91f9e344851705ca0c2438286410e0e147c17686e10a7e09943f34a77948e02f454449eb817a13045454881824e04a409589eb017a279a403c711047a115c40386748fcf16c40968127023a04a40958a7113ae2ea451889f3174e1c3c260823d08ae19d4440888310c21d545d285c9172a13a41d6882c8613147c17686890dc204b409381290a520bdc09583f30e1a30b453b8a7113ae2ea451889f309d613046178309036a06f40dc81b1178a2e9455187e70396464c2af85610b9a2e9c5c28b9508ae001c1db803925c90c260948a310a3e0bb434486e117521304148812714e213ac15b812b13e604b44eb870d023a14a417b8c4905ba47b44568885228a19046258ba5232614fc1848ba70aba2e141db84550fa10c260948a310a3e0bb434486e1175213040938a7109d604ac4f9812d13ae258c386811d0c86115c5d0882d0cee0edc1d686b9170a0c245ca83111a8d312e08e91ed10ce04ac4f9812d13ae149417983b90eaa1f4429f84570d0a2e9a624c12714e213ac15b812b13e604b44eb870d0a4a0bcc08e8239046208f411a8aa316de2e9c5ae8c35174a0ee4624868517d6190432c8b9d228a2e842239184989314fc2b185e7170a219422a882c986b14a417b855f232530be28f82ed0d121b84093812907e630b453b8a3117520a4453884eb056e04b44eb870d0a520bdc2d885f7174a16d40de83b90fce04ac4f9812d13ae049c538811d05ee0b940d381ab006a041c5b781431546001411c806380c61ce43984107811608c49268106985b049c09486910d1a112a53bc12702521a2c1d5c3ab14ed18ae31486868ab3086c30481e70c12086c2ba86f90cc609240a485590c5614d22acc21b0c121be4331914908ba1a1c2ba85590a6930a630481ea984f064c6464c25847e08b260ecb3703651b3e26286ce9823099c0f44c0d865e0f241e185aa980f0c0c6e44c0182f604c25ffc30320b52ba65ed8ae897e7007491b4bf1832a16fa228c4510c2a19ca5f7c4c901e52fb638292790e11027e04f84f9022d2fae124862d0d0d07260e4807096fb05f45be4be98042000a5f2c22314c92f7e011921897b70c5c1de831897b305cc88b813497ab17f49794bd3854606fc0c14bd18c0a15c435a4b27964e05d25e6c34907760d2a5e4c35d170d2f0e2b885ff0d9a1aca5ddc82b0f152ece27f8704976344f424d853307cd2ebe0f4823f03d52eb62bc92908fa70eec30582ef0c1649ec3e983e4975710ac18c4ba387f210741f04b9f8aee0d2a5ccc303221d2d9e5b38b70970706040984b6788da2e0c5cc8b67002e0dac88e8405081a049c09580a3184d2e6e207885c96cf2e6c5cc833b06822cb45b34b9b802e30fa5cccb9116cd2e5e20280a296cf005c5b34b9383fa021a5c8c12d024e)) (q (ReplayFast.packedGroup 6 0xabc1f9844316522dbc11b800516922a8a080c101077206f43e882dd01ca1d643b589f701ee02ba080c1bd02010b3e0de8457047a0a441678101820203ec17e42cf852213041dc81bd08ae08f43e880f90ead02460598063025627cc0948a31025a275c0938a7100be1494179811d05da147c1848091047208c411a8aa316de2d7461a855b174a0fcc1dc84eb059e1b8c34186a715aa19045c284c108aa2c72167c12b13e604a4518812714e20474309862d0c4e2e7456a84bb08a62a6a059c063024e29c402f812905da14a428f82f70e261c343878c05174a0fcc56a869d080e464a048c063082a0c24048812b13e604a4518812d13ae049c538805f0a4a0bcc08e82ed0a3e0bdc16e91910ed60ab48e08b85059e2a8c0028855173a02cc371868715aa1574260882f174a1604228c18d15c50b3e03184150612024409689d700be30d416783b9174910560938a7102520adc15783f30ab62dba184c12900c628c40938a7105da147c144829116ba195c56a42cf825627cc0948a31025a275c0938a710a4a047416e91910ed647041568b850d4e02cc5ce84bb08a60c243e842ad8ed6115420a40b38c26189456a84c10d8d024609689d7037206f45518c351749018e02f812d024e04740948881012202f414289c700c6140c285850508a6113422a845715062a1453d8a8901660aa41f9825d055647b40dc81bd14a6114454342ab8a4a049c11c823514a6299c31686a684bb14941798127115a227c37986410d06184c312825c8553149428b82f305ca1954153c68517da1a0a059c12702520a9c1568a6b0ab60fca031c127012202f409689c7050a220409480b314a600140dc823905560fcc0318a87077221f4093812905da0bdc0138472850708e41414063825a049c4e3811d0a520bdc2fb85c907ea2a040288a63075a2ee41548bfb00c50aae4408239025a049c05e89c7050a047438682ad050502ce0938091017a04b44e3888100be047409482ed0a3e0aac05982cf046208f411a8a6b1512299c61a8a870772156c1f986310c82196454284e30de622ac41689eb0caf189c3714631824e04a405e855b07e604b44e383b9050a1494179811d16fe1a1494589eb15161abc29f86131b261b1c44d889d10c220b437787548ab7149428b82f305ca195c3428bed251502ce12c80b28a2b145c17982e50e0a089c30686b289cf0bdc17281a689b7050c17982ed0a3e0bdc37086e3046e05721fac52905ee172c2fb40b3812202f4155812d024e271c02f811d02520bb4294851f05ee02cc0da81b1037a29645318a870a2a17dc22885b10b9a172c53d8a8107e62afc1db84e70dc21bd44f5918484bb1b1c54540b3812202f409380b314ce220409689c7023a0aac14287cb0ed2105453d8451150e47b4408889f05da147c26d86e30c2618c454184bb07e902ce08e8091017a0aac14287cb0ed2220412e80b289b7024405e805f024e04a417682f713d62a2c417858108e7061452c44518a520bdc2b09192882b001c05942ab824e1c4c3888a87186a2a2212ec127012202f417685290a3e0bdc12e87130e1e2a1c26d8a8a84bb024409380bd110204b44e3800714f607b4142805f0a4a047409485290a3e0b743bf80eb147a09745418d3b065e0d842ad85790a6a4984305840284bb04a40958b64812304a4176851f0256024452486e304ba0a1e3138625010d0a0e00281b91ae1097628f82ed0252024452486e3024e280406282ab110214a417b8a47047a115c1419193148a0a1c12e8129025a26f41dc81bd08ae08f438886130a2e047417291ed0f8e0b7444288670f061eb43ac8677168a15042a1864114761c242d885e5082a04a40938a010a4a14a427484e5147e43045214415825223b441e851705ca190438485b1025204b44de81bd024e2804893912f082a286c0b88a5d02fe28fc01c89f6882b2d4401b92bb03310a1e094812d137a0bdc294809114922204523823d08ae0a0c8c98a45037a1c4428f82ed0dc21b8c2ff8613024e280406282ab00be047435a83f30af213ac12991ed115a221437a86770bbe16cc39a8d58850704a452387110a3e0bb437086e30c26049c50082ab025a26f408e852905ee14fc93c86770bee221452281bd23da09761418185142508de28b82e50d3a22645f64091824e04a450082ab025a26f444085290d6e0a1c0488a47047a115c11b86af04ba14fc20a81b5036206f45098a1b148a172c0e544158d6e1abc22b823d0e1e04a428b82f3023a0bb417291ed110a19d433b86410c26185c3848a1f0aea1acc30681fc84bb1adc11e8457046e1abc3878129025a26f428b811d0a520bdc1729193148a06f41dc91ed110a097433a913f0c8216c4384425d913e04a429486b700be049c28f825d0d8a1b2433684bd1afe28f43028ce30d65097609482f70a52464c52281270afe097451e430981f602ba12ec5290a3e0da211bc70f025204b44de81271402017c28b811d0a520bdc1728d83046e1c141f984eb04ba14fc8c98a45037a177c8bd425d824e04a450084eb0e1e04b44de811d04ba29140de83b923da1f4444286c10ced09760938129140213ac387812d137a047429482f70bee16c437a88a7115622b48c191ed0cee06c43608a1b105a17341d68a3e846f1c3c094812d137a017c093811d0a52190411b853f0cea) (ReplayFast.packedGroup 6 0x208c2ce837d171e115c1d98029013221fc3bd80fb0ed202ba144c0bb0756130409689d7024e29c402f857d0a2e14a40718ba50b3a2e3c1d9802905121ce43f9806106b200d401b803906622ca45ca85cd07450a2609689d700be02ec1d580e3174a16745c780650efa03aa071c4c10e1e019409689d7025627cc0938a710186017c2be852505e6047409482cf07720df434384150a7e472c432886710c21d648f6847304622a8c1b086a70ab62e141f9845509d6143205dc065025a275c02f859b0b462e945c78029097e02ec3be8098817704b44eb83b9037a017c2be85170a521ce43f9886113ee0d642f2803506e60cc42d883a317290196061812714e202ec09689d7025627cc02f82f305da147c17b82d505ae0a34071828905222b8c5ae8ba90b36164c5d28065000a001c2498aa3170a184c8b286df02ca183428e4065825a275c1dc812b13e6017c2be852500ca21f43ac845308ae21945ce837d0bd214fc5f5449395c6017c2c98b5d025a275c09589f312c60bcc17b8005000e2a8c5c2912b0f220594097851d0c46336a241c1bd0772120a228c51705ca1c1c38285fd1879112e0938129148a02f4543400b824e04a4061851705ca1c141f9852505e61a14440805f025a17ac2af855d08a2112c002800b13b111460938129141602f45294407880e1142239c0050472019407191ec88a314941798685025a275c09589f300be17ac2af8aa3000a112e6108c1f0dce3062203c52905ee17f433c8c3d0bf10fd62b78bd486fb030c1be8ba68757030c093812908950df6093812914ed0d86061812702522dbc53480bf14410cb6093812b01450c262b8859f245d0bf659e90db17e50b4e0c7805085a30dac39a42a78c0e10ac1f3428f8ade4582145c397173d0a1e0de85e4846f086c0f5420b88ae496a09dc6e70ca1036e8968c46819714e433c85648193213c2de405f80be030e093812901b632a2031c0630d1e1a34546406395b229c202fc06300be02ce06480c3019604a409388df0e5d017e03181270252017c4fd80c1012323f4397405f80c604a4176851f02560244371805f050e279a02fc51f05da024437080b3157e15e40948063017e14a4105812900c602fc09d8a3309be049c05983f30e1a04b44da83b905a6115c47280c700be047441688ab107a0c2489785b502e9082e258836114510246105812d0252018c05f89b5027628cc1dc81bd024e02cc1f9870d0122137c169805f023a0eac35784b31b06362c2ef8d77046e279c11e84570fa220b436188830ced08de0968129136a30840038005144e158c504420b825a04a403180bf136a04ec51983b9037a049c05983f30e1a024426f82d300be1494179811d05da147c2d886f5115222ac43085e70a7e08dc37083ab096620b422b89e704161a1a11bc2ed0a3e15d455f420b8c2622948e088ab023a04a425986c7105a0a2c2298a1d0c5a28b209dc127025202cc1f9870d012204b403180bf136a137c169805f0a520bdc2fb91930b6214fc17e86f507561abc45388ab115a12cc6c191830276279c61a820b141104ee0968129136a047411e84570cee20b436183ad23da28ac0d885cd142d02ce048812d0252018c05f89b509be017c29282f3024e047429482f7016628cc2fb919307ea17242e182fd142e28ac028813b075606c401b83ad18d631e438786f924f231d43418c7113ce19bc3389310816702440948063017e0b4c02f85250a2e0bcc09382e5025602cc11b828f13ce156c1548a21014e022c64e86f9054d0a3e2d8812d025202fc4da8a17006e0ee40de871311ca031c26f82d3023a115c147882d0f9a1ec443287830332179c5a8854301162de2147c12905da147c2598a3705a21b8211bc063017e04a4048851705ca08da059c09100c602fc28b812905ca02cc11bc7090e0e190411b89e7051e12cc51b82d18d3a04ea147c06305a6115c11e812d025202fc4da83b9037a1c4c04884df023a0bb428f82f70fa220b444186730c261b8c0c2828e846f145c1728709025a04a405f89b5077206f438984df05a60bcc093811d05da147c17b812b0ab60aa451080a7145e022c1188c8f089a324c2ef8c8b0cf21b8c64b92a5075502ce0968129017e26d41dc871309be0b4c08e85b10b9e17445158039027602cc4f3855b05522884517808b089a2ada059c457016504ee09482ed0a3e12cc2578a37145a188437140b3825a04a44da83b9037a1c4c292811d0a5220b43e688650fee179c1be853f0a820c141968a26812304b40948063017e26d447280c705a6017c09382d1056e03f407c82b3055e0fcc50b8a2107ea156c51989e70772110c002912b14121e7426d81430276139c67c85cf0df21452031c1270252018c5388237174a024415b82b307e60fd459440918252018c518812714e214a417b8237174a17dc8c982fd15aa0a4426085b1025627cc0488ba708ae08f4059812d13ae017c08e840707e613ac37a88ab115a20b48f683ad03622e542e68b28880f14a417b85f7025a275c0938a71023a0fd42e48b29172a06c427483ad0fa10c262758b0a85fb0bb428f8492846f04ac03189f301222e9c22b823d016604a4518812d13ae049c538811d05da147c17b81bd07720b3c56a86e10dc608dc080828d08a108de09589f3025a275c0938a7102520adc07e80f90566))) (q (q (ReplayFast.packedGroup 6 0x309a092c125169506f600b929c80c306f403042cd85fe000a15bc2350cb90ab617f91b882c3183c1f3415f82c20bc40af42ab8ae62f22154c56f05e90a26276870a850f15e417c42838c0a452212ec6050eed0966260882e84730b043ff409f8586027a118c2cb176506e61658b42836b0bfc59f41b1849e0bea0ccc45d0e2d04761e68586820f134431941018c1e07aa07ec60f03d103a626a8bbe81c711b420283e6818f0f0403640c58546030e26686e080c30ee40308a05050d0306255850f095102ee208830c8167065c88185c119361e62048c22302950196304821d03cd018e301863a80bf131c36f400b8186002c059800b0186017c05f80c1024e024202fc00b0186049c09489fb11ca031c397400b8252002c51880c3024e280406288ed225604a400588ed0a59002e061806500c6017c12c800a815f050c0d3405f825a049c0618065017a271c02f87130e1e112c545859914fe00a45fc4063825a049c0618065017a271c02f851702520b940da81b1037a2964531844b0b22166c03185cb0e0e1c2430286b280c704b409380c300ca02f44e381bd0896017c09481b514b2167453f859b13d60eac142857d00c620bc44e877f01d5002e09380c300ca02f41428881023a04a4176851f0016140c282844d08a6115c22a8a8515060df453d82a905560fcc8f6825d0d1230b431286de8017049c0618065017a220402f857d025202bc118823d046a29ac1be8a670ab60fcc05d83ab13d61abc616882f113a224c45080e309c62a1432c800b0c62112a071c12d024e030c03280bd138e047441683b90de6112c320800a8177017c29282ed0a3e2dfc3138bd10dbd02be09681270186019405e89c7050a220402f857d0a4a047409485290e6247b48c882dd0fe6218444f9141055a29ec05782830176038c3e889eb097e28f42cc844b065e14fc24140e38186019405e812714a629ec09689c7050a017c2be852905ee140407185e5089615842fc80e907561b2403185c90b962ee454040e9825a049c0618065017a271c02f81290b36277c52c40e38a0200d409380c300ca02f409689c700be15f428b81290a520b942d8837515020e8c1d283310ae60c4454284e307e61c1c38486050d660c2453f802906b102ee08e8065050a464405791ed113e1cc44308739025a049c06180bd138e017c2be851702520b9407e80610a02009c0148a59147a168c2ce83ab08961b24143868900c616c438340af825a049c0618065017a271c142805f0afa04a41d983b9147a112c2cc859d0756296401380e880cb030c02f82f3025a049c08e81290a520bdc172812b14e227cc4eb8065015e038c0dc837d0e22115c05d853b178611441f982b709d604045d282390a7e17e42d8856f05122e544198b2917aa14d40d880370c061cc408387af06c2066409b822685130474061812714e204b44eb812b13e606e41be871108ae038c032812900be02ec29d8bc308a20fcc15b8101174a13ac057857d075a00e407e81b515c6166c1d584c1105a227436540fd8e621f4439c80e500c102ee09589f303720df422b871101c6019409689d7024e29c4061805f023a04a4176851f01762e9416781bd077204045d482b701fa03e415982af0dbe0fcc2218b2906c215c434d8005000e2a8c5c2851d169102ee0938a710186017c28b81290a520bdc17280bb056e0acc1f98b290b9617e438387090c0a458a05dc12b13e606e41be845701c602bc032812d13ae017c08e852905ee08e429f85f901760a245718027189902ee09589f303720df422b8711015e019409689d7024e29c4061805f0afa047409481b503622b8c59480bb0b3a172c1d58b8f07e6130436583b309d62d3a11cc7110afa21a433b8ba9110a166c8f681b515c506e607180af00ca04b44eb812b13e6030c02f857d0a4a0bcc08e84150372300c343853f09062e944118aa3000a306a0dcc0c3082a038c0578065025a275c09589f3024e29c402f857d023a04a429d8bc308a20fcc38681b9174a06f408091ed0a0a114c44f8b9d0d9618945d441b9824e04a4061805f0a762f0c228840707e5038e0578065025a275c09589f3024e29c4061805f0afa047409482db046208f411a836106fa2d742ad83f309d6038c313862d07562e7426084530d961e1444e8027005220b45718a3d077216745d240e3825627cc11e837d04620d8411c8aa305b2017c29282f305da147c4118719174a1b7c07183aa815f04ac4f9805f0a4a0bb428f8613059a2ea436f80af046208f41b0871906f902be09689d703722b8c0da8065025627cc061811d015e142c282845713be0df43bf841505b902be02f82ed0a3e184c1668ba90dbe15c409689d703722b8c01381b5025627cc292852910e22e140578507097621f45ce800515460cbc201860b0a3902be09689d7025627cc0dc8ae310e22e1401381b50c2601940938a710186149408e89df23ae1dec3bf80050ed22a8c05786a701f20df438882dc859b04b44eb81b915c6009c0da812b13e6049c53880c309820b541be8457047a218c07c82cc85ab184c09689d703722b8c0da80e3174a1c3c032812b13e6030c29282f3023a1a1c20a88230aba2a8c5c28239055a0b720dcc61300ca04b44eb812b13e6049c53880c300be149417980bb07561c3c260828905b206e40de8aa3174a) (ReplayFast.packedGroup 6 0x7aa3b5c04b0ed6013a592c60f03cd2c7626a80f29633134c0794b1184320512585c60107c92c1e233868094e714dc53942a38b52169415184cd0dbd2b8e22c850a95b7130c22c84ed03652b6629c8ade95ab101495349fb877a27ea55bc30110791f1e00f87c695530bfc8954805860620121acc57906b129de29c8a76936b14e44da4aa38c0e120a54dc6e10c712a3666890cd24951b1610286c49517073c5874a898bfe15c49794a878d9a1aaa542c38f06292a0e1b5834295030da41a248018eb620041ea4a7f8af2498253dc391063129de2fe8b7694eb1b348b94a738bd6159243cc57910f11c662bc871894e3080441a872f17c643340b581408d8b1b1495a4a6f8c7a18d40f6866b03b229b68e9864e94d708840cf814a94d30f1452e4a6789ee12ca531c14d0ad129862b58a5d839e17da3bcc5770ef12176205885c8553068c15449b58bfa19e431a41db969a22344da81da94b705340a249b5936a1a5a0f8c02103e129662b985770bed294e206847506de4472524c40b06de2f7a428c36f10a11a4e3738692948f07340364a4589ee1c02515c5731455290e0ca86e70f5529061e5832e947f17ac2b44a3da2da2fda51dc26116c128de1658708946b358488149e38d9a278c5e1486384be080c43142e781ee0b9a519c4a3001528c607b80ce945f092c8a94a2d832a05d2515c381071a06cc1af848f06910b4623a802505a128a60a78a4a905f08044174a27804a09845b4482f84c220ba511c47504c2285217ac6b70b590b4616892fa84f30b9428f82ed04f20bd2510d2e90c75287e38486aa943b00845884a1b89ee1c1a4f4c1ff13d126f62ba89bc895712ac41e4a17803603dc5028728942705f40109202941707fc053467d864e19f42b24865803603dc4328728904b209433040cb8cf2032c2b581cf24e128261ce921510ce275c2b0831488e720d48668472940b1d7c04b4a03a1e621cc09d4a018af20d2a4fdc51b0a260f0c2528344913707fc44d49f38bfa27ca4fbc57922cd27ce33c863a84672e341c88233165927c619285f693d715e48aa49e9880a04ea4f3cb5700b5208e332866110460c624f1c6ab13bf0afc38449d989a20da24ebc39d03462c6c532437d8aee0df24dac6b71369271e2bc89bd8c1614d24dac1ed0c7923b612f820121a922b610090de915310dc63e48a58a6210dc33248a385921744530480384be11dc401840506320dac58c922117952286095851f05da04a4179852508062e4a44fc36b0b7d226e12881dc9133065416a48939962162a442c17d02e1220e5dd926890231e04408488187360e240d947598eb207723cbc7972495101e203847710121fac548840506320dac4f8487d87320c6243cc49f069121c600a8dea90b3005c70b47538ea62162434c26103b9219e1ce81a3242a1b1e363804e90cb1dcc06747ff971a1ffa431c1911565218686b825f0d824af48644855a4920dda417c193156520b60be86c081e303c404348258cca208e1628a60900f081409d47ff965a0e4418a823306311f9e80e853720351f4612286868f970af408b47c786e243b44514333881a0bfc397852d0fb24454313833307a914363f9850c8f831f7c3f847b982fa1ec612f86c10f7235723d7d0550a72413a3d6c26102e91b0601086c08b870bfc2e1479580421cc23c3c017004238423c2c17f02e51e0e00b817b19dd1dee29d8e4a8eef005c397476b89fa045a3b4c147031e2caa063c1cd018d1afe17f852c85f70bec87b86be8eb3033c3ba87ba8eaf0bfc41e4755832243aa39cc8270a9d1cc617f872e8e33127c1a54717829e1c4e3ca81328e1705f490646f58f5205ca379c01d22551bc60be85c28ddf3dfc12f90128d97063c92946bf82a21afa364c14b0482051a363c1cd0ced1b1692887b48d872dd431346c184be05ca35fc201027d1aee23691068d3b08540a5469b83da04ca346cc99254519de0a3814b0482059233ac20523a919ce11181488cbf098c868465d881a0bfc5e346578a1e146c1cf46339f1648ac6db4631a19648aa316c0211b65189e206830e8c4b0b1c08b430d881a0c32311c20f029517a628785190875179e27792e08bcb10b418b406180c215322e7c29b0309172635c869685a3101416883188b87008412f8b248b37008412f817d242207fc418459385c60bc40ab8b588b23148422045878572058a2adc38d166509c60a58271028d141615c8504876714c41d9451d8cda46ca28ac14b03820592285c34b179a1e1a109c21314b60522282c2bb0295140e27981148a0314bc2f7819d0bad139e163811a89bf0eec18a44db88320c9c18b423b826608ec3c744b385921c1a1d0c3a109de13d40b044ab8f261ef425544b18f221eec255c133029a4b040ec44a9a46604ca249c21903cd120e10d81e688e7064c92943b387f20eca22bc265218d114e12880fc88a30ae413d42d988160b62225c32708420c5a221c4c309960d2220ac15107e5101e011800287e7081c09f879b22d10eae29783aa876710641f143ab864e154c0d984f10ba50df61c7837586962aa41a34373861e0d861b5924106950d6624c82870fa60d2a184c4c303650bee0f78b0685f309845be42f5894a002a119c23306950b76968840285b7064c869420b8246082a16cc30319e10b5e15c8b5285ab007459342cf8042)) (q (ReplayFast.packedGroup 6 0x7fc5b88329001609441d0818f02b6357c605415b85ee0b941d081a7031e04ac09381e3034a028c2028b710652002c128815b02ea1e8c64c8b9115e60dac1878ce882b70bdc17283a1034e0bcc0ad81270256078c0d280a103fe028c2028183065204a406c8b9115e61f941b58ccd02f6053c1c743a1824e1efc0d2438f80160944096812702522a545278a07139200a405f884b195d06960c182f705ca16bc4e881a518ba04b46728c0f19920644450437186e2064489a8a0b0f45078e194800b0b5e049c09580a103c607fc051840513a60bdc17283a113a20694292851702520bb4294851f01b209ec2bc83490696128c1c7843916a221ec5b1836923420a3c5e8868719ca04b409386c10f3e272c54c8a51006e3182360c14f02a6334a251c32900160b941768127025216bc06c827b0af20d2409580a103c6274c28b85290a3e1c2435585350b3e0da21d0c329001604b4093812905da0bdc172804b009a0e5c0d389d101b2062a194c12d024e0bdc17285af13a20e841948c5d094616bc3e389d107420f3c3f084990c1e126c17282ed04f607ac0ff86c10c1e126c17282ed093209ec0f581ff16ce0bfc54647c78f8e16bc25189d107420f3c3f084990c1e126c17282ed04f607ac0ff86c116ce315c6518cf904ca0bfc424912d1439212609681271092270c01e8720909300ec39047c7824e04ac5cb46c1971231846a882650d81128e093812b172e16bc4e887c71092128c60948498b5e0bdc17289d1034a2122450c05702f62732424c127025602840ff82f3025a0bb417b82e509463194622819100ae050445b80130f391f1e5b3846d100a33b2251cb6708da20121d0c5af0a2e049c094851f0742128c8d484a08743346c3f087c7187e1f1c1d087e116ce11b40968127009601340c7836b06721fac897817102f633323e3c7c7024e04ac1d080a103fe028c20287e5825a049c0258a1900991f1e2d789d1186216bc4e883a116ce11b43e38b91031e0dac19c87eb225e05c40bd8cc28f8f049c3dfc12d00950e863f081270b5e060c4e8846d0a520bdc172812b0742069462e87bf19d22e5c3e347bf8fc211b40c887bf0fca0cdc4d98c3e8fcb1f943f590cd225e492c89a81ff04a204023dfcb6708da0dc419c8a0b0fc91b0667486bb977a44d22d7c15d19f909e617682e50932002c424827482bb09e40ae87e1024e04ac05081ff03a62124655825f03ba1edc86d8ccd0d8205ec61f43d185fe2f02194c04d178e012a13cc15d04f2049c09580a1065a0f5c0ff8b6705fe04a404381ed246109e60e982ed05ca002c13a818d824e04a406c415d91420574691812702560284051840503fe1aea0aec3d1060a2a14294852507a20c145ef83290c260224179812705ee04ac05080a30446196413c853b02ba464c5e8812d025604a417685290a3e0bdc61c8369031a16bc5db89f5176a2a942a187be84f3074c13c89f703a6276a5efc1d304f214e44fb89da950b149428b812702564ab235dc1270252035c06c82510d750f464508d2303a6149409381290a5204ac68980a101462fac0ff840517f20fa41e888090f7a077412880d717be09e453f85790bfe0cbc3108a8525252fe60e9812702520bb4172812b010e07b40ec87bb222a0f54236800b01b209d2450c1d3114109e628b827897bf145c09381290a3e002c06b84a293ff0c0468d49d3824e04ac5ef49b983222f724d9c12d024e26e44e989b3005a270401e89cc936704b40938129136600f44d849d3824e04a40158039005227e24dcc9b9005227fa4dcc12d0252274c01689b897d7049c095843701452f465e88d1297bf08740504bd19a520c746074bcb97e62ef6867924a9433063c5de4a0b824e04ac64c90cd061e05042028a0a93ff049c0948a19006e27fa519c51705da147c1728a32979308148e44af3825a049c1ce804c93b7145c176851f05ca276a424c12702520bb41728af3109128ce13d84a700150c2e1b8830a93b709d4519418385da0bdc0c146878a4a0bcc343812d024e302460a8c1f183619b44ed4bc7872e069a5b2c0ab16c92c9e30782bd164d2f160b08b5108b213d42204bbf84362eca38ac6dd0dc612242668b508d0b1a1438a8bbb88c60f8a5dcc80f07e12ece0a481c102952ea60cd8146974f06740a381cf16352e9636e8ac716c21b825cfc3ff00c52e762ea83990e092c8e3848b2309ee05825a5c20f16952e5622f846507c52e4e15d8af8890718242414b8f839a01c25c2c459099a06ca5bfc2c3014a04525bec29f0dbd2de60ef924e903b09a456044818f9e20742404b7783861762150c2a103052dd626a86e2844b051c1124b6f83be2d4404180dc96c30fec585424384862d822c3c23f0b0d2db6181912a90a72fdc3738852842308440f981e68343068457c4893912605c25b4c60303d12d8622f91e489e3130c27881b29463006c5184b5d96ba2d8423b847920b12d86832847b20992d767bf8f7308ea3dc25accb591eb63d5423a8f5296b33f5423d84791f812d4e60e83a496a3183c1f24ae388862b8a5a7c3bf0b9a4b5a03ec21d0cd10196376842f043a019403e80a690a71a644468852969707cc592459d8b3a072a5a4c609043619a25a2c101184a03f25a1c84f17ed20064008096967f10fc21e8b3388b60c52594c10103d618340604b278586) (q (ReplayFast.packedGroup 6 0x98482549d187220d124e6c42d07c1272e27981188f3f1e7c706817f1ead11ae29791be849f093c235915282370af408d49c989fe045a4e2c4cb078606ca0e4c3c70391270e235824f0d05270632a9242937f26fc9128fba937f05f40bd8e569377181c52649b385260aec0b148439636052a41dc5df24d2162c41d8842936317ac8f349afa512136c0d9842510f926b6297924491070554441922a91430f045c74881979a10b41768391071a0f84221832c8ceb19d495a48658a6e28fa42fc467077a06ca425cf351de207bc78348499e1e3be40f78f4c900b0f5c31e435b8fe60d6a3f5c32503651f961c381b282bb053c0ae40db82f6036a3edcb7f02311f4e24683488f7f071c2d347b184be3dc23d5c7ab1c82097c71047ab84ca0984708479f82f605f470d4747817e3dda38dc44d0f9d1b0624e91b116de450a343c223085e1bb403d80a48c5713bc18c4627a4a603dc8a645e78212028a2e8c0d9052e09da2c3c4f309f20582294c2010a3f05045eb80968a17088c21b8319062e052c0a4850b15d2158c19488a30ccd142e28884670652199c2e884b28193177c064883489e309943d542378c0e08da251c3e30bce0f9a23ac60b22c50eae23a8734871f15e43ff437d83d6079c282829302c5000e00189e686eb000c5c2435980062b8a1a8c0030a150d3e00184f08673000c56d43378006161a196c00316a50c3e0018a2a8613000c1ba42f78006220217ac00306b10bce00183aa85db000c1be42d780060b5a172c00316710b4e00187d284fb000c4ea405b8006016a13cc00304f909ae001826a84b7000c12d4255800609520d9c0030365058e001816284a7000c26181b309e213bc3348661062609142ab862a843b000c18c84ef17b60f8c1d98308841707fc0c1c40522d1056e8d8860d04e607fc096d26b0d6904ae10e8c288253043496641278ae2459a018cac30d55002e2bb91368007000c01082531951000e095846d024e04a406c80310a52147c1b1800306d604ac236800b05da0b94500827a800700c40ad812d024e14a428f8c3906c6000c18186871a462e341968c5d195203dc0c188b28007147c294803106c6000c3ed812b08da002c0ad82ed05ca094c1058b8d1a261c8431384051a46058413a42538f6204aa105cc5d1642452c61c815b195203dc020818380ae303a095cc390256348c28f852900620d8c1968ca902b6060c6898b8d18ba03dc10582f304a21b0424c800a841704ac691832d024e0bb4172890909321b0413d88fc8307060c0958d230a3e14a40188363065a32a400a83690ae6126451c840509460d2a0c1c51f0a5200c41b182ff0256348c1968ca9002a44ac3d481830d820bdc17941838256348c1968ca9006204b409382ed05ca33f413a8279071e002c69d82f306760b4c50e41798c1e0ffc0fd863c8257147c294803106c6056c0938129025603645b3833b100a101420683191a2504ae0188c3906060d346548015025631746078cc902f61d1a095c51f0a5200c41b1815b171a1f1c68940f986061cba018c18305ea00c443c8ca902b61e7c07b8c5d171a2e4438d82871a260dac236885f1a4500c60188849061e11b4096812905ea219462e81831872056c654879f01f203ec68d802313fe2ff409387bf17d244ac1288253017a1fac3d48b2902560cdc19c808d06a60d3c1a8836b1a5a01443f2818f02e205e4015820b137606644df430f9872346c4248ca9004627fc0058251061d04ae09681290256212c4f0802b135921964248ca902b603dc0c1879f8f3e30e2424c2f50062049c09491a88063303c68d8c390306332400c8cfd13fe44ac38e87910e8a21246968353030204c442580050061212617a87e51a6607bc3c1479f90921e7a425c12902562794096812b13de009c4d74849825a049c094884913fa009c4e24849825a049c094802d005626c23f2c53b14e91f863c9869a8f8f103440242f585ea30e23dfc12d024e000c86e87eb031e0ce41b580508a2f11d4207880485eb0bd44ff85168f3f04b4093812914ae27e401489c085eb1e7c17a815b024e0bb417282f718ba145c1818d23065a09ec65480f711f9145e3cf8017061f2c8486d817302f6332217bc01702b62e346898517025a049c17b82e5009a012c1b58397031e1c1c0d381750f463264156830f1a6e10145a447b1824e04a423680d88f3f0944093812901ae1b0665482651a751a1e17f8d128b5f03dc292c6e71221128e1b5872085eb0bb41728277024e04a406b8c3919fa0bd46998ca919920e860bd87b085eb0bb41728277024e04a406b8c3905da0b9413b8cfd19520e3c519800b16ce11b42518d3b030614941d086970ae60bd2292c88f11221dd489780cd02e600b44ad912a89470bb417b853b03120e860ad800b16ce049c0958d2d02fe20c452a808b13d90e3e12f8261197d0dc60bd8170866b14ec61e432d824e04a4196415b82b6320a196c49b01b10ca6302866485e7056c6548c5d10ca320a0f1c1ef0475069600c8334831b18041f1415d85fe358409e415b82ba056c61981a503c6049c19489d102b6002c128812b065a028420281ff031906960f1812702520ca406c8b7b02b604ac3f080a3080a31046158c4308ee20120c6cc3f186231041b887e51845056e194800b05da0b940c6827513a2049c09581e30142) (ReplayFast.packedGroup 6 0x1cca3bdc77b1c9d09a616f82eb04d23154357857516451c5638a829f103931a61399143093e01fc06e4c67a26a48ec9254b5588161afc88a8b54956b192c55a4b9d8a5e058c5d3819d028e27fc5ce4ab5956a0c62632c1f71821002e50c800a8d77080c13086ba98c7103404b42f983de0be2630c42b043931760ff91228d0b08641be46598c1e0f8c5928639048a19643424c399872079a105c37d0416087213ac2bb13de09d23b3c4cb0ece465256dc3c718110c1e270830708922b6a5afc3cb00e12c861208b5e807f00d405c801b007e452c59088b325a622da62dc3c700d51dae171876a98b314c4297929098af086c1be464d8cda19321becbb30a620df45ab81e685cf065451682e70f451cce40e8733041e058a62ac60d03d61acc0f4829f047e058a58acbcd06920d7c0d94afd872a06ca57dc26516852b4e13281f118be1a52568c021002e3852566c39303651dae0e6876a8c2f2b3430b8afb0c362c5230bc6190c2e2bf2566cad315a218545664aef84962bba629c14b0d9219dc171822896eb0a945ba4c51904217cc18a4c4d881e081404b4c4b84ca0b52624c30110c1311642785be9887432c6174bdf82fe2f7a203c303080d30b61008c2c9427284c7b747ad804a1eb2534c56b14d21592530ca610ac930966208c251d5531060c881951fcd30fe24381b28c6f18dc31e846325d130e65c481ea986b11841a74121824212ec3e64b5f83822d7a619c19b04422d22054c223015130be0aa8132926300d449840db802e036a129c53104a5189e00d862693eb119c4fa44f1804213c2094c5130251278e2b889e2819714e4065437789c20dda03ec60900f90dc600c8370981714e46174247848e302a618c3c300e1282e3058a0a96f3007492b4ac385722de233ec5390cf909f6120827c946f0e7418a46a585321a924f9c4c51585271623089c489ff13fc51b49e38bfe278a179c32505e519e633c85fd0a7218d414f89f2985f056433f8566943f0f2c52349f98c1a27e450f4c2d840a3faa21dc43b067117a633486630bd210ec27c845d036530ae1e392c8985312dc940832081430b1c16080a097d72fac0bd817d1bdd309e27a84f70ba530960c98ec29847116c1e581b29843107c0d94c1f8caa1c2260ec3970e31069e17581a6983705f47154c19902a104a60ac0b50145304e01080f8981f096c93d49df89ee277a605c1c702c929be1028a6e9813131427681b28e4b0c0c3924c059782372c0a88dba980713bc246838103652ff62158312972343c46ae4aa39546086c5c84b6989160ff41f040798432042410980a116d201e413681631532066c0e6804a80f301e40f24b6981da099c06b4221844208540b141f583ea07e40b140d383f62da439183ff10f6021c06984c925c5189e0cb862697f715e424c8342919324fc4648bf9878e4b9a5f5cde302fe3a92173c01b05cd2fa6215838d10be0c5a2cec3c50b392d0e516819516861e8a5efc30106a649f25ebc60707cd02be0e082c1015d2f4e24d8b87068a14cc1c6838107ca0f9c08d8459099e06ca5e8d301219e29f2442c01d110918960268625009d2f1e3038c3c902712dc5e3476590261d92158c64905610dde18383a906ed2f1e1d78356978336e47d681531f292efe17f8fa68def3a840a78da485630ac437b4bbd896e1432352c6a5158d2eee6e38dc9050e374a5dbc60f04322e440f3465388b61174539443b8a26148421d43f582a21c4a141c25d07ea30f43298282976b01b402381cd028d2a1e2ff8571150d2ebe3038b28972f2c945c8cb8902011cfe24885130a1e44f439f834495031244289850f140e05842b984f51501194e29b85310a5e06645dd865297130a4c2828bb317112e360fb881c81a70f5c069808697132d5c0b14b85893221ea402c6010d4a20125bfc52f0a6618ea5bdc3bd079601325bbc385068d2dc62028bb095272a4c0174b6f89360f823f2c3990fc92dae0fd8b6a96cf079c0f4825103fe1aea5b1d169012e2d4e3b18876969329ac5d981629673067c57c485989360f9a279c02500422162241c4f325a5084630482110906086c5df81eb1366052a594c42b15e70f9c571c3e30e370c645ed84ef09862cdc0d9412382461c6a19bc293066d2b6e3e6881308252b0e27783bb03652a96233868293e315ac4f885669533066c0a24a2d803a28b254ac60707ca0f8c243841b03652a160f7817b241529f60c98c46844f08fc11382df03f907860ef81e1252501a60e68068914f20544534a75862e028c05a832e94af012c45080528237036408d80dc94ab17b41c385d70b52174a528c08101b906ee1b78ce70375293e12a86b2943314c424d8a1907cd2936216821c947f122c9424a3394663cdc2169086946710ac2178f2494570ffc9674a198a6214bc24d835907c90876298821d07cd282e24c83e4940f05841ac8b5080b707a45d7805a9393176c18c86e525310b2e16589c893ff073c12081628f930a4c15c87c893fb1be42ba85d48fa715e43e949f984de1ad416281ea93eb148422e8317074927be16f82eb035527b68cd81bf05be06aa498c03d007224c497388ba93cf13bc1d145a985921c122d2c5a517a616a24f2c45b036509f615c827c8e47180439149e1839e158453e444f889e45f24edc1d116ed1de638387790e0927560a1856893a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b446d898f130e022c1bf83a90c9e1fec3fb88750fbe04843a48323000e00ba1bdc2ff1c863dbc68a8d110602411c29d86350b321b645f7889d0a820ed44c7898711e20dec3fb8120913b23bc4c2898d01ca0ea48be488785fe243447f866d0a82411c485853b0b3218d2349c2ff1ede3c4c181903f000203d404f811714ca2c9c7ee90030d0a081c3ac44b985fe412c181903f0836412420e8f131a2a344422f845908b611142888405208a2914373898b132225d446e83a90972244404f811712ae2c9c102900289730c0417f84e901160de409d87f710de1f3489c84b90d25149617f81b5060640fc1d287e10932412c41f8f6f0836412420e8f130a063ae407b8887208a29142924887836a0e943f0883f05fe0c0c81f841d0a063dbc7898eb901ee117448683dd0836412432990410cda0cd482343a585fe20fc7b78303207e106c824841d1e2606d422c845d08b61114288857d06020e94443889d0ca60e5c82085031d7203dc4828901121a23fc25b88130cda1fc440783ee913b0bfc0da8303207e1164143904b0836412422d84450602411452286e712fe26444ba8813096e2ee43f848878a2206d441f83a5108f15cc1a4483f85fe0c0c81f841b2092107478981b50ae6116422e845b080a4b3c50c8b870936412c5038b0b2006411c102883f0c962114820866d22d226a44cd88770d221ef495a484585fe15ac0a681e31f4d20fe17f895312a219b430a904112aa16642b243a585fe0c0c81f841d08360cec5e283a5072e0bfc8228303207e106c8248459107e182c8258a450d0a0174373896a907f0bfc18183e5207d0e9617f8f6f060640fc20e8f130836412422e85211d720e9408a80f70ca62434820866d208e1fce30083348fc315cc1a547cba5962fd23cdcb2d098a2cd23c7c51b072210b421983c316f60e3c1a2810909491df6132877c803f0c0400f8a8c882b2f6c20a83168f1744bc633477f82fa182455e452b980a2f0429581551fc51df623c88868cb7196c557416997ba2b5c0b487888ef71584545475583d60a4c0f34153962e47c40a946f3892230fa377c35f06ba06ca342c6ef0c3f09941308f608c3b09843aa454f840e153c92945a1840e4aec2a7c79b0ca115360d9836909da0d0a2a4c86d10561522295c14f1781054e0a9854c89ab053c099447182fe05f47134415864e06ca1f6c17b002e1e4c897920087d747fc60042e5a32e4a6c8fd41f58a72180c1729267041e085c0b181f503d20a6431e435b81ee064428f431f88d20cba17dc3030602413212cc44308c206ca105c5870f9506c61ff8c54825f05f4097418382fa1e32064c6e7019105ae231883681330264713415f83da187a082d2850365026604c82fb02d638dc62b81051c8e0c0c0af830318ae38b40a8817783fe292a0afc1b11c5904160c18c61013305ac71b82fb04161dec30e830305f6394404c8dfb081e10543798e2c81330bec3c58e510cda366430e81770a7614fc0c1868502be38b41ad810506360c5c581842101310416298852b0a9e07fc42387e103cd02663c583ed07d6060c61d8c370a760bec2988315154e0c7c04c8a0d020a07b430d81e915720a5c26a86df22862c72082c07f153d026604c877d0efe45043f9889d0f9e20fc555859f13e62ae4558847104b10266082809915720a342d08a9686b719b429f878f160610845568403095a146c26584cf099a0cbc5558a0d15722a9c08283af06b61df23c7c31715d22c1c59b8aac8c3b05dc72344df886618aa0bbc2fb02ee082e0aa8d9882ef0bec3c781771ca214c41f284050416121c26f8183149a07fc1be88451c59082e728820b0c3a38b40c18a4d108b081c6fd461d84161e3c17d8e51080a1dec8b48877224e04fc716420b83061e3c212841903660bec728840506fa07fc105838109bf1dec8fd83011c89082e0c182fb1ca20c5418d877b0cda082c422854e85130eec1b141778f1e10140c18a4d02ee39443bd82fb082a37ea0bbce510f1e060c526828907d2109420c877b05f61e2c0c185310cda38b4105886b21de209c414861d0d6e36640aa9223250a152c2a781770366177418d84df0b551e3e10e81828f170bec29f93150ef51d5e0a889b881e307dc1fe80f08d971b2c4e444a98daa2d6a0c1c2fb03061d5c254878b043639423c5c37d09511d5e721875703060bfc3bd8e470952102c37947578a4e060c3bd84a90d0a37ec72585371c86392472882ff08221bce1be81ff23f5149e0c18aa3095305ac71b41839c5a390c17d81832202449c3ab418383060bee72585371c91060e71681ff030506c629881e703da054453c418382a205ac2988e371c86079c17f852682d7392c29b8e491c4e1dec0b5923f0f6a1ef443687571c8606c41818e4718c208740c18e5083631dec713816b247e1ef43dd87571c8622943798de882d7389c3bd81ef1c9614dc724853b03fe12a4716815105f6080c0998dfb1ca21e2c3c8878f036243345a68e431aba0bfc09e816b225512a60ff877b1c4e2adc72182ff0e3e07bc2544ab783fe389c3bd81ef029212c40a681330f2622946f486f30606391c6308a4d1ca208146fd48a58a5e1ffc55b8e4486cf097c5b6930483630d9c0d888a498d710941fd81b298ab14c41f2853b0a7207a43528658964707b411d471382a2081c389481d83ea) (ReplayFast.packedGroup 6 0x270c3f889a90fbe19bc19042ab880a022c18082fb085a3c542159057020608e482a866d07de0102126c2fb060215c43058475209e19b402081ff040e08147ef900506fa14d211cca8905f614ec0818301011610ac82b842d1e2a101411c82fb0c0214ec180808b0856415c2168f15080a40141bd83fb0dae29ba11ccb6b03f607fc020866b173d040e180808b05f610ac82b842d1e2a101411c81030a7618041fd86d714de18f40fd9004820708e425680950602022c17d842b20ae15f417f8103209e14dc23a9059033214d461e89ad20a629142c786e712fe25d41d7845506ae1f0419041998602416482a809501160bec2159057085a3c54212860f200a0814242819924860b84126870510ca0aaa242c30101160bec2168f150856415c3079005040a0f6482c8095080a29cc8298a450dce201c4d4899110ee186491641038602415411c84ad012a022c17d842b20ae10b478a802f0606101429f866d0d0225cc22a8485095e28dc75d85070c1e0f641ee9005131e266c1028b6307e203dc0818abb1015141e1808095011628dc75d82fb0856415c336897308aa08e4256842d1e2a346468e857d080a0bbc1f7897b16c60ebc08184bb8a1a0d5a242c23905f60f0630583b789124a1211cc0950602022c17d842b20ae10b478a8425005e10140d983b720aa121482786810cda25cc25c831505ee0efc1e083ef1d7626844668b6312a603dc2a280371ee224644a186c1047112e6180808b05f610ac04a8485209e1094257856f14a912be180905920aa022c17d842b20ae00bc82984a5948a1b9c23f44858a6e17c4922447f8a7e19b434089a8876f0bec0558a8901a60dee1809059200a0dec17d802f011610940d983010856415c1b582f7070e3aec829826116850dee045809506290aae82986e712ad0256180808b05f610ac82b842d1e2a1094017840506220fbc155837b05f6180429d8041012a19ac1db81b307f61b5c31a43b78ec221d432886e506020f248f3905302762a2482c437b86023914155808b05f610b478a842b20ae0fbc05580d31512401482c91c902f63ea2155c3011b8e0c0404582fb085a3c54215905707de101415580058602415418d9057064a0f2c8278b070cda45a402088cd10d6001439c42ab8602391404582fb085a3c54215905707de0c440178405065e14dc23a837b05560eda1f7c2fb060207fc10382051fbe2e5c80243b786020bec045847506220edc02b804d1d750ede180905901160bec21590571176192c4d883a591a21b9c829437b80e22e3c08e82f124b90aae180905920ae03d41188097136200ae3b0905310ea04ea013c02b004e00a4492402b91ce00ac47042858856277a045c30305fe022c81f412189da13d41a1408b85fe06d42b9808b06ba2ddc0908eb884af256c45e802911c904860da82ff01160aac7b7835d0ae60484789825704a2099412f904b2006182c24c8bfb0d6a45bc1c18b3084af06d417f842f2092022c2b98bcd05fe06d404582ab1ede11b424c904b04ae0dac1c18afb2089095e2b982ff1c86095c3d3888d0d321b9437390450bda174a12bc2ff03e205ec7d34121806a06d417f808b05563dbc1ae85130ae600bc04480f70fae1104303812111fa059c3f08bfb08da01745188aa30ede1dcc7ee90cd0f4e319a0b3c2ff06d60e0c16a81952089048630382ff04a2099412f904b2006126412b86b4811706d42b9802f0de6022c1af835081f7097c36240e796a2282c02e868511f9022e0da802f0de6211a020c09516a6193a017c459088a0c04181802f0832108420f9063209a0bb482f808b008203ec05c849f20ca2914373899112221cdc068896b11e60a1425d83f11022039a07dc04101160c0c017841908420c048268573083e418c22c845d0a22146425280fb0ffe1f5a07dc30315124184180904d0ae62414486866d0c2a416c48785370d4214d2020c08b060600bc20c842106024134176905f0ae6107c83185110fc22cd41b5804106063af4180904d05da3c5c00084e7141e052c7f08c25040e4772020c303060241341a48ebd06d600041bd804111661d345a380470f4623d447b81671459022e181802f08320c0482682ed20be15cc22d80fb0fc22cd475e837b011622fc02381951269022e017841906060c04826857308420bb407d8f17166a3af407b85110fc20dec1da810306d6417c6908d25083e418c22c845d088a0bfc045868913c641840908485074a207c4c787df0cda0c821dac303060241341a48b351d7a417c0ca88c8874b12bc240437b86060c8e72381b780ae301a090c3030602413459a8ebd00020ed41db819517e21d4c021408b8606417c6908d2520c6117c22c8445060210148328a450dce26444cf88dd095e022c23f813b103621bc3e68c9b076a16ea07dc303005e10642108301209a0bb482f8f171a42349420f906308b2116c222857d01f60e4419d8ebd01ee040c7b9849f20ca2914373897f132225d41d78bbd102503ee599802f88be116422e845b088a14442be830106060bfc20281b5207e15cc20e841b1e26412441f8f6f074a1f8423683dd0932149401a8347097216c432990410d26221c07d802f12e625bc4b6866d06fe411c3fc87f70a7618d4406885b0b32168c1f789711246141c0db402f85fe3dbc07d834d1c863454180800106f6)) (q (ReplayFast.packedGroup 6 0x10483083031d7a417c96a81951276250c30a8944849b13443e9419986060bfc81f830105fe060617a903c82430004050c17d17b1010618082ff014240f402080a1024213dc3728301080a10b421581810a7226f45f68b31033106060508301209e04840508041085610b427b86e506021014126870920ae3c540c0886707de3aec32888750ec2025c07b8a2b1ee1093609080a1008210ac21686e50602101416286fd03330b240a590571e2a3f7c82981930a9d06061808fa920ae3c547ef81510b4105e617682848243010409081790d4621ea0bcc0a10242010443d83010a5e06d42159057085a3c542ff840507ae29bc0bc900482430c040508041036a10ac82b842d1e2a17fc2029261209e21ec1eb81210d5a09447d481810cb218e4802866b040a29b495a41818602415c78a81ed15862e243898fde82430104050802f060241440da887b0832096c24e9261209e0d9472286d117de048482985df0d6e0c04930904f0d120c0c7d481810b1221343c99223177504861b283011c8a06d482883870bb6174c7d4919b079a060401388b481f700040bf8d3f02e502865c2804186060bfc02082fb05da40fa020c04101370bfc181903e812b189403892c905c64aca02cc20706b50106017830305f615e482e905f1c8e498482d85df18a23eac0c08187125500be020802f15120162045c6ef068d00be0208095005e13dc3778287005e022c04a81990ae613dc3778b2d159e01041768b310606417c7b98ebd032a026c21b86fb1e2e4b5407b88f6813700bc0458095008213dc377830305da417c2b98b2d1d7a06540cc8f7316621c244ef82c922de24cc12f900680b30104017808b012a066417685730606101402c86ef06ba30241c684f9084a10cc04d8b3520be3dcc75e8f1701ee03ec4888903200e16cc4f5859712150166020802f011602540cc857306062cb40908059050e045450792d302323dcc75e843702960af48318fe122de218c8034059812a15cc090808b165a00bc02082ed00020c0c12682870142417c7238ebd074e0db402c81950366010c24686d30e9a1abc3d182511459093604a857302420104045824d17f6182c24c838106ea1aaa126c02f01160254020824d0ae60484596819905da0c0c82f8f731d7a100c0ca848d0da6133c1a186af13f20dac128827505aa24fc05f88e2849b15cc21586050806123454e40a1812a15cc0458b2d005e01040cc82ed06060a1c82f8f731c8e418475e8195014210dc4fb8f171f5603dc1d088f7200e315c0d440a186060a1c176905f0ae62cb475e819520c2391c2be90630142416c29b89eb200e0e847d540a18d120bb418083030a7e19b423f868112f624344c784eb128612dc584835713421fb42d9881b130e11f4601899a808300bc04580950332010421280a0847303dc62540a18dde15cc58a80a1068d06660cc823880830c0c832808b012a0bb482f824d0dce190452280410a7615cc7b9826512d62b7c02e424d8606022c04a82ed20be15cc017809b20c61bbc21b8b2d1e2e3af40ca82391ee6099407b820905aa11b454142398ae60c3c1a3420984ca28748ad8a3080830c0c830906501160254176905f008200bc32084a4833315cc1af835d18120d42020c0950ae601041048bd5033108261048303012a022c2b9905b0ffe3af4176905f032a00040208ad9200e4194130915903fe190437386bb148a25ac4a38fe10a0a4b52104c0410a7602542b991ba8083010410480950ae6022c017842516290826017808b012a010421286ef0ae62e1c596820905da000423683dd22c241a48368ebf1eea099452140a187021bca020c209008202ac045809505da190452285730606417c832905b049a1b9c29b87ff0a6a08e430892090432028496a4209811602541768573005e0c0c04d86ef165a0664215905f20ca416c8308ebd0a6e44dc803830304c228b43d38b4d1aba3eaa0ccc0950ae6022c017809b0dde2cb4181906320d63b1c2168b871e421f5c8b08f7d07b20f7407b80e68137022c1818431084a418a020c08b012a0bb42b9802f0606190452280410332417c832905b20c209343738537086623741bd86ef0a6a027404d866f0ce225fc30889571222074c1578239026e48240a482090f861f1425789750ac21692257c2ff14bd08e618185730ffe3af4176905f1fc2065c0d4894683330104045809505da19045228573005e10b42128c851e323c8c78f8f1d0dde1b9c5968b8706f61f5c8b0866f03310106045809505da19045228573005e1014044824d084a1bbc5968b870fae0aac11c804103fe081c102837b090a183c59281eb22c22e247f14485a0261b9c806437b91ba270c4d4423981120934388866f04710aae7bd907520fa16bc762424d811602541768641148a15cc017830320be419421e86e7071a13e409089110ffe262c62d8ebd0072234211cc089011602541768641148a15cc01784250dde2cb45c387d703324584834906d1d7e16bc7ba4199812a15cc017808b084a1bbc5c382ff0c1e0f641ee83430622039c342805d023e25644af896b12b60ebc2758c28820701744994095811600bc2be830105fe101417d842d084a10ac78a9057012a040c11c9055049a416425c81b3095a0aac8278537033214d461e89ad20a629142c786e712fe25d446e83af06ae) (ReplayFast.packedGroup 6 0x6d6269811a827f06640158a450112053401782ff080a10fc82190450dce16844d28fdd0bbe41040ab80ad977e0bfc821800102fa1e34497825104c2173c07e900280570224002819905fe1014176843f00561b9432584f70e0a0afc080900304c219d2015c2ff005e00141769043011210fc2bb814d080a463c27a83970706110475c851900563f742ea814300d307f47d3402b8aee0bb495d82070f3a1d8404b80f7262e3dba002c14d033200bc1808001080a0bec03481b520b210b4212842b1e2a415c00283d700560c443bd83ef015a275c16e8fdf0dca04fc2ec8799031e436c28f8175143a03d412880df1ee102b60da830105f610ac82b842d1e2a00ac1f7802f0ef60c440cc9059029a101452290530dce16844c58957134a3f7c2db8143128d00ae002830105f606d4215905700d2109420c819920b200bc8288a3705922914829838905ee1b9c1ba8a5d099626944d5857f12fd001618082fb036a10ac82b819920b200bc82880ad00d2053418182ff000a12b428d802b146e29148298a5d0dce23744ba8991134a11542ef85e106421f7440683f08057053417d8069015a00140da842b085a10940cc802f080a0c443bd830120ae3c541f7851b20b22e3c12583e5009a14cc07a82310ba600ac04b424b8a36122c04a4005860206d42159057085a3c5421284190332101417b81b305920f2c6e383ef000a21ec06984a7200a01340688fa91646021a115c22b120902b6125845f05f606d4216915280d30bec0da8419085a28bc0348a4705f606d4212841900d206cc180842b20ae10b478a8e45005e0d9475d819920b20b6c18883ef05c21ba46e384ad0602346468e830300ae22bc46088bf015a0ebc3e783fd101a0fc446242e186020bec0da842b20ae39140179051029a1014328886b21de2e0c7d442db86020bec0da842b1c8a3aec17082db00ae371a170c06905921014017819905f606d4212842b060210b478a82dd0dca415c75d877b07de1764273919d11f624c44a742dd836a0c0482b814d0b423f7c18a877b07de210c2d4814312ad01a618082fb036a10ac82b842d1e2a391401783651d76066482c90511a3234741d38dc700d2015c45788c1015a0d5416d85b1070e230c16e86e909d2234411888b285bb0c0417f885485b70c0482b819920b229141d242c9862a06d20fec00115cd06660cb804105f5019e0bf8bd08083065c0cc8041080a106421684250856019c1e081fd036509be11f89a112e6151448c423f847e24542a08916847f151c2a1897083fb0e1c180831520ae3c541f781fc80cf182c1db80668457243430a890e831703dc48188b3007623da033c0670332106421281b3085610b40cb83011e2a0c040cb90570332010420283ef031607f60028dc68317065c0cc8041005e0c541df89ad16060b72033c199084a10ac02080671662277c384916f05be0b840fe819900ce2cc4212842b0e120b240a5802f0082182c126869f07ae127421681970602062c29f85350f5e414c1158f7083170664033842508561c2402082e113820b8c1ae4067805e01043058199084a10ac12683d7093a11b420c81b3085a065c202836d0d5a1cdc30586ad04a20c0482990551ee2415c78a826f00ce0bc4174823f04561ccc36483ef0316102475d422b86023c5482b860b1fbe081c1bd82db045508fe1808249047e0f72033c3011e2a415c82a860b0d5a1a0c0338ac307bb2e247ef820712a6255430a895084df0c041378505200a0b3c7ef406786023c5430586ad04a20f745928b5b03fe08b40b184091d760bdc0cd806700a10f761808f1520ae4014114820506f725544a8861b12910db60178041033210ac216819706024a34371871505be0ba4114905520ae3c5480282051f5207bc4a4435d805e065c2fa82dd8602413c829905520ae2b84828424d85ba4a420cbc199008200bc2bc82ed049a065c3058425085612645d682dd93be49fa157c4311841065e126819906060bb42bc8041005e417c83081970e323dcc1ae9063086e27dc3ff82dd1e2e1f5c75e80f7055e24344818655122216cc2dc890b11ee07142a885f486bb06642bc87ff06ba190418181970e323dcc1268579005e3af41b68f170fae03dc486845d258e15321b6c35d0c82065c1818199049a10cc21081b31c8e0c540cc80410606308c1928dc91606015c466435d8606065c38c8f73008241841268579033219b482d87ff05ba3af41578f17086610841adc7eb06290abe017808901ee1f5c48286190c2a23e4946890e832f0c0c020906103320bb482f802f049a10141b584f507020e44188832d03663af422e845f0842107c78b9063055e29840cb830f1fc2081c31380b31ee61b9424f8c58861f0bb4187856d25ae051a187c3031b923af4830815700da0c3c02b8e46861f231430c861511724a34467419786063af482f897311b6065c2b6814d061e3f840ab8dc900da001c466430fa606081c95541978606417c2aa92d7028e250c0cb8fe0855f0c0c82f905d0be62b8482d424d83320c0c020802f049a182c30681b7836e401a142c2510d6106de1818e470af21e6c75e906105da417c82e81b706d61c647b987b91f5506de181905d02fe2de43d1874d032a06dc512424d8af212341ac85790332123412686ab06060bb4359850f057e307c0bc8b310f36))) (q (q (ReplayFast.packedGroup 6 0x5247ee800b227a175c7b7818f15a613c435c846d10f6411a19fc2ff060640fc00086ff057e4124080900304c220c410282031e2606847ee42df85fe0c0c81f8199209613dc3258029208a286c2598a45057e10bc08081451e26400c4178fdc831313dc0cc864b05e200a4017830305da052450d84b3148a0b7c171842b20be3f840c48193123d04e61788199005e04e41768a1b05be0b8c9398189125504e617881c9069a162c426912f09ee0664325802900020bfc19f81390aee4114259814510723f7219fc4f703320724178802f069a134436d86e1067e0b7c3bc413983320bfc825864b03920bc40148355208e1ae4496891b134625542ce85cb128a051409c8fdc86ab0bfc181903f03320724178834d0c0214d419fc2ff060640fc825858b109a44bc50c81f11edd0c3e300889484670bc4497802f030d07261788199005e0c0c17f907320864174176842b20de291483886e7125e041c2ce89ab134a072419e833f1316267c073868f23ee25aa0e4c2f1060600bc17f904305da066482e842b148a41cc83790710dce24bc014891d1c9637340e488d100ae0024760823312e90bc601784711c9605ec7d741fd8a660f920c1c9ab0b6626220bfc68b0b66260a073c5b301cd04f62bf892a818f02bc738817b1f9d02be0bf8c1a805706642d985b7125e299c48f4029800a0664181802900560bb403480ad027a031c78b8437148a418c37381831d7a06544a380af035207f47d54183805200ac002830305da01a405680c71e2e10dc83186e7033229142198421027a00bc1c881830f1e0c520c1c39106060bb452e81b3134a1e6c2ef905b062a158c0c1897f068a15fc26389aa83070c0c26889c508d626ac35c9060818f00a4015813d015a0014176806903321064212842b085a291479080c70dce26942ef8f1903060e443ff83150a660c9411cc6f303660bbc1a241839d1e06544a380af035207f4776413d805e0c0c82e842d1e3502b60cc830320ca10b479140698606417c2168f1c80cf3e9c000818280570bfc0148f1300560c0c81f8199209600bc8218001176e400c1308067061e20c2033c2ff005600bc82181ff00d100ae17f80291e2600bc8218005029a3f740158067047204f2033c2ff060640fc20e818f03223ae4582828b072e2b6c027402b85fe3f74181903f00523c4c21790490332412c0a6802f148a41143738193128e07040564029800a05340cc802f05fe00ac01490432096019c1788fdd00164114980819304731e6486d8b2b1c85002e17f835520060dac181903f072e002c75c8f6f032208e21aac2ff0c3a20bc75c839720890bc6015802905e1019e17f802900ce3f7401582f1833200bc17f904305e20c3e0be8fa685e30bfc8258237029a0004178423785fe0c0c81f825104c208dc801406785fe00a40179043029a390c187806720890c3e0a6800500520bfc01790430332412c181903f1c8615dc89e8f6f00020bfc0bf826505e31e347d3413f9592401a014c02f000a0c0c014802b0862107c0d9842b20ba05340cc813f1fc20c0c72382ed20be0bc475e83910f3629ac2998707062a2e3c586804f0ac602bc33142f182fe05341818b790f4243bc5c18faa827f0c0c72382ed20be019c82e4029800a0e0418182ed005610ac82f802f20ba0534723817f062a0c6c3bd8325079600a482d402b800a00bc17f802b20920bb483b813f070241c417f9049029a39440bf831506361dec19283cb20d600a62ef883b119624ac01481c725ba23ba125c3c3062904fe002802b005e41c417f904905da41dc09f8e51029a2cac3d090ef17063ed209fc18f032a0bc4763402b800a066401782ff0056412c83982ed20f204fc125818f032a3b24178c391171e013a125c199029a00bc8398e5316561e848778b831f6d04fe17f904b07020c5417f904b05da41e418d832520da374c4418fb680570224002802b039e031c09f84410a1e144c2768a5906a104fe044802b018e10fc0e78005005e0bfc290845b08ba29648c985550a6a180430790472006081442240c7839e001401782ed13c24a82015c089000a05340cc802f060610140158a45027e031c82e905f0dce16844d28fe10bbe416c12587ff059210f428c852108b6117422c867d061e26a2164c50f0a26144427a854c84970c0c017905d134a177c82d8fab25b610f40fe84f50286262c073c5b7128d031e09f8199005629140448005084a031c073849b0682121c12540e78a661094044800501ce0f94164833d05bb0e445e942c9868a0aae4e2831481cf109404480050332039c28d83810497092c0dac62518460c52073c4250832022400281b301ce0e445c7862481cf02243eb8199005e2d841f282ab06ea133c07386e71222267c4d588f30d721d1a063c02b027e109420c8199148a022400287ff05ba0e040d986f3018e06d416482f0836b06d45c342f1800a1bcc0d98b6103322914044802f0fae0aac07386e7122223444a3803717d6061c49740e781121f5c017906f1ef23b0c35c80f701ce0dd448742e18692281c268868500ba25ac4b4868b12c50b7600287ff0112066489e824b8fae0b241258a1f06290b260e080af035606a428281010d0a25ac4a682050909092e12582c90dce0b6e4d285b713150b267bc818b1d85092e49c88b7128e23dc37380391d85) (ReplayFast.packedGroup 6 0x2c05982ff01962ec47b78eb917f200241e191a106560f84234848300ee22cc07b80a31e2501de005802b17f2032c17f8eb901662ec400491a107c2120c03b8f6f1472412c41b900304c60f0c1958469030605fc17f81ff011e029c789400997f20bfc0658dc50056002c0598a3920962ec47b78d151a220c0c072851109220584035805d12ba258c4b08959117a0eb42378009000e0c1c48988d7011228ba072cbf901960bfc75c8dc5001600ac0598bb125a601dc72180e500ae112445f418391a600e446c40e5801600ac06582ff1d7201dc6e280b31472412c5d88f6f1a2a34440c783010606390c02b88bf118622cc1d484e101ee104c183881708de03943fe88c911620ddc5f785b113dd05fe0c7800122b1041e37981b3020b132c1f040f38fbe1fea070c68500ba2592065c02b00160c62059c3030056002c17f8319207d02b62d980391221020e46188cb0b66234203bc8c7130200e4483406b80d6097c132901880d73d8c1308f86807f14cc1a5402b807e13f427d839309ae00ac19d800b05fe411417f8303207e2f5c824806b14721b9c825406b85fe0c0c81f83e1133e265c488806b11e6036405f8f6e80d70c0c17f808300ee252c46e8235011a11344208765082500fe015833b00160c0c17f903f00d600fc377406b80560bfc8218303207e0cec1dd800b14722f5c1f383e12096412430084cb208e1b6c0d986b908c626544d386470c86255432d89aa80d3181c5f48824807f0fe41f0402b867600ac005838d062e27141f0402b871a002c18b802b17fe0c0c176905f07223af40ca831b07760dac0008ae9180e27d4723806b00ae22dc02188cd10661d2c46587410a860042015c30305da0e34005905f067a0e4475e819500561a2419d83bb082a301c2688e4700d6015c1da88b7119e12cc34588d080570cec005802b007e2cdc1f0403f80560e4418182ed20be419475e803f032a146403486e507220c0c75e82ed20be0dac00580010b82215c3a8804501ea02b47b98acb182a3c5a056c36b00020e441818ebd05da417c03486e50b82215c3a8804501ea0cec05680de80d303841c883031d7a0bb482f833b06d60d3403480ad1c8e065400080df01ea301c02b8a93008902b6000830304a2065451687a30e9a0c8c021406986764b8c35782a501e500fe034833b06060e4475e82ed20be0dac01f80dd01b2094407a8898807f002c015830307223af47b98acf007e03dc78b831708d2028a01fc33b007e2422034c00b005601a4233831680d302cc005833b060641948c3806920c600fc05680bf01b23dca01fc03f11bd02ce005833b005614641819065071a03d418b885f230e01a4831803f015b23ac479864311e101a64cf89930606266c8c3864320c500fe1c883031d7a349469082ed20be00ac222838d07760dac0058301000212d418b8195064e01145ff8c070ea2215c2e085bf09ba178c723806b0902015c01f402b8606002c19d833d071a0eec0d984d309960f841c88ebd20ca134425686ef005601a404481b9015a046c7b940ad86020c0c07b8909120e241426c844708fa0fc4407881e80d31b941c883031d7a0bb482f838d067a0eec1b5800b1e2e0c5c034906313ee142c7f080b303fe0ca40528557063d01a618182ed0c821c2415f82c522de1b3c0db402b86061aac30685ff036d002e181819900160414176818900560e3419d833d07220d6403480ad20ca3b24044842b0832281c83f81b3090a1344269820516c2046c83e8f7f022a03dc115928b11f501a60e4810506060bb40c4802b071a0cec1c880690622002c178802f0dce041c831841f055e08cc268817f0d161ae44cc90610bbe032c82d417f925a268c4ce85b50d2225148fb8968820f10ac20c842d1d8e06cc79084d109a62d8408d907b020e3df2034c199060601a483c905f1d86022420c81b309a2134c5b0811b20ea3de4083c1150d7203dc487402b83120c0c08282ed00160bc40cc802b00d241e482f8425085610640d99077181239342658b5117921212015c18906060414176800b0dca0bc40cc824b0bba00ac16f90650dce418c20f8107181205fc0c142df8016092c2d985b512720bc408282ed0bba00ac0c48199005e109420c81b3181247dc26984cb12ba2d4406e868484970414176800b05e2092c2dc89270b3a2612125c2f103920d340008892831304141dd824a820b002c38686e503920bc40cc830305fe3444825903f0312411437386eb2092109c303841b046604141d383bb078600ac08382df0d721af40bf904707ae26d482085df12e2113c4c6402b925600ac493417f8d1605fc4cc42df8306268a082c2ff060640fc604810484670f142ce8c09036624a4268868b1259062617f81c905e200a41a68001031208cc2ee83c50b16224c604884d031e0a2c8978eb917e609be0a38fdc846715dc00586e504660e0c2e9423385fe0624604828b1d7215dc181903f0332412c00586e50ba61754613836b031e06cc50384d305c2400c06c826101ea0b520c4c02905fe116c22e81890bba04e20c4c2f105fe0c0c81f841d083615dc0cc904b00161b940e4834d0002162c449884d031e44bc2ed817306762f141309002827309bc2b69040801708cc0c482df0aee0bfc181903f0332412c09c85dd09ee192c0e482f100520cfc382842f1e26)) (q (ReplayFast.packedGroup 6 0x2ac2b9857900ce29ec2158029028e064c7f04067800a063c17f90432096064c7ee8237028e053403340ab800e00142d8800906060bfc5968347069240fc2778035170e064c8258f6f1fba09945358707154601b602e896a806f00244bf82ff0d4a410c2bf89aa800f00140c78301000e00a401b4007860200140c78007006f051c01b400786020014003803783263f7a003c3010606413417f903d00ae40145798301031e052c0ff814d06064134300905503c63ea2002c18f06020c0c17f8007207a413482980371d7606447ef8147029600140ff8319062e0e6402b900500161ed4415821d137a029c32d806c814f0c0417f903d06062bcc826406d829a0c04181904d0a66181c30085d520ae41542ee85610a96413a005c3010606413443481dd0016416202bc60f15e500de18082ff207a0c0c8268001073a31f45d587a5080a00bc0cc802920ae3c548289059028e0fbc02980f5012e1d743ad90db0f6a21a48028b27168a09440b9802b82fa3ea2003c30305fe001c822905f00561244243849b00763b0c62082ff000e4114181905f00561244243849b007600f41c086f308323b0c7bc849920f211b40c78001028e052c18b81ff143e0034132900d00ba1d6401b88bc807b001c0c78c25028e00a418c403b872229ec3d281b480570bfc0039045001200ac4e88ec28057001c004830320be063c620814700520584806802b04c2097c83c88791ef100ae181905f028e00a40b0900d029607fc0a681dd0f6643bc7d88c011c990036230845b106d001e17682ff00122c1475c818f007603cc006800703223f72003c2ff06060bb481f8161092200242bb8b87160a10a46e28f6f1d72356c78980f70056062c459838304b21bcc47f8465000e234a015c57705da0024582806f0bae17541c18c35069e01b423181cd00790036079803b06060bb417f8dc5001215dc81f8b871ede00d45828eb9031e00048018685020a3f74015814715f205340a581ff03ba1ed43dd87430eea015c23689cb019e028c01b80ab0019015e18182ed05fe37140048577207e2e1c7b7803520962c1475c834300ba390c4508057014d00ae17f830305da400c0048577207e2e1c7b78035160a3ae478980f700560d0c02e8393022a23f2015c2ff1d723dbc78980f7060640fc000846d07b6140c0158759120e41240ff808f0cca093c469410585da0bfc0048b0503223ae2079c0090aee00ec1a38383069213bc18182ed05fe40fc01a8b87106e1a147b7904b160a3ae402e81911fba2ed4053803711fa04640d085028077002417f82ed160a3ae40c78029032209ba01ac009050d00ae00080f7040a1d62005d2b90f610026004802b0016002401d83bb006a0d8a059c2ff062e40f201dc00905f500d6262810480170024005802b805e0d92005c30100120bfc18c903c8013002c01580b3006a058441b803b0012013c1e383f90de502960e68aa0807b0bfc09c403b801600ac17f80a5020e00d4005802b01662ec42148161092220dc4e2860f06060bfc01d8981120625b4272811f056600dc22488c3078e2d1c3798927172a118c0d788d9130e0234388823d082620648f68281051a2c64474403b820e00d4005802b01662ec42148161092220dc4e2803b007a0f1c48388ff0de6118c48680f300de242a079c3a908920c0417f85b70a820ddc0798320820f00d4005802b01662ec42148161092220dc4e2860f001228e418182ff127224f447b893509ca11241d480cb007222dc1e386f3172a118c46a8943011a104c40b863f06421504037894081970bfc75c8ec905da2ff476187011d8e01de3738946806b0024015800b016628e45d8803500ee1a1402e80ca807700f401d88b281cb16e42db89a481970bfc47e893312ba00f4052c3191d7101de01a80090056002c0598a39176201dc02e868501122b3c17f896b1266257405285b9129a0b0c4e587a507ce411429985da814b0c0c17f896b126625744b085b90c92138415888a7082d01de01a800b005602cc5d8800914720454089915100ee144c17186851266257401d806d117900d6004802b009e002401583c700a600d4004802b001602cc51c8bb100ee0224088810f020e111402e830106060bfc342893312ba25842708413102e1ff41bf85b10b721c1c4b5407786020bfc165805d0d0a24cc4b5895d12c20ad42dc84e106fe1f8c455914505621904321894d12ce0b0c1228228801330ac00482ff01963714015800b016628e48258bb11ede01dc07280a502c220dc23691a102fe09944ac800711ad05fe0c7800104a228743d48775019e03d402640a585fe400c7b7904b04c605fc0ff805d12c2235c04780a51e25039603b8009006a00ac00580b314720bfc065904b17623dbc68a8d11031e0c04000818320060394131895d12c213841d683790fee013407a8a1d0f521dd4067846d08de0f843e691a1089225620c1c07b106d039651c8bb100b901de015800b016628e417f80cb20962ec47b780a700ba02cc065800b00562ec417f8f6f1472412c05380770c1e05845ca84910de61bbc1e290430d4a47dc46588cf0b0222d2053c265117901de0158009001601340598a39176201dc044820b00b901de01580cb0016231c457844d118613840598a3917620c0c17f8f130826029440c87c90e7a0adc45c40098056) (q (ReplayFast.packedGroup 6 0x251c4a080ab0d1601bc764818b1efd00ee18c800e8073002400289370afe41cc7bb906f01ce09940328932806f003c0178318800f003c003802f0632001c2b9802f006a003c1c0838d04b20c5a003c007169e00dc00782ed00cd00de007838106d641cc004800f1d820bb4837803d1eee00d457d8b3720e21bcc15340078012003c01e82ed03520c643d28029029207fc16089ed0356071400390731eee41bc78d8ec104ca0b9a01ac009001e00f41768287006a11b42488487007600dc2b983410f4a02c4061803903520c6418a8029083205240d982c1079206ac0df80068073003c1768009007a0a1c01a8487092200ec01b8573018611b41a087a5016204540028937127223dc4a285850afe247c4a081cb079a0f2445b80390195030e00286a5158e27bc14f893301fa1a1201bc009006e0d1a033c0050012001c4f68066816300148398f771e3608247604037801200d4007803d050e0e043798419106e1a1401b40ab9e3a3c8c3738f2080bb002418182ff132e26444bf89a911ba23442728711011a30640924047860612dc8bf403780120a1c01a8491001e0bb424383810de610640348701007a00ec20c8837088a0014004830300ba257c499895b12c225ac25b92d309c61c3447e84db13ea0c5c08f883312ce11a4070864311ae0ec404680b0806b00240fe8348801f002401b800f093607f45c3400f806e003c01a800505fe011c82590431ede287413287a7111a02ac297853307ca11b434b85c90d6e411c31e81ed02423e9a055c009068d01b63038a9509220f92023c06d06d600dc01a800500120bfc8258f6f143a1e8c3a6884f008e3c4c5658eb9160a0e548228bf7152a4122023c03505fe412c0028f6f143a1e9c44687a3109e0994007904300da0dac01b86ed20922fdc8228577008e11b437985c9083a0634823404785fe00d48258f6f04ca00dc0078b5100ba011a036c36b006e00d417f8383070a412c7b790451d72099457d8167209203dc3768f1280d70aec0d3827a80cb0afc3834037806a002417f904b006e0194128826104ca400c7b781010936037c06e83e7068a283c26784590059019617f800f208600d48258005000205d43d3888d00ca11b42e483ff208d0196000800505fe05d43d1884f001e410c01a904b00120194036806b0d72411c1fd83f701564114061836b0689030e00280090b7e17042bf868b12ed02ae2bb834307062b32035c005128a0bfc007904300d617748fb800680db0a64061406b85fe01aa032c001000a05d43d1884f05fe410c8258963008e15dc82280650b7a1a2c035c0fb1c850196004895b0b0615fc49080c512d1011e4b1800512660bfc82580090686228c0238e4312d6095c34580e912d100de17f80352096001400480010a660f64303860f07b62e1c824861f00ba400c035834312c24564451864912d5003e01a800500120bfc2b98b8720963dbc50e82650f46213c055806d00ca24cc007853107b600dc1a185dd0b9a0dac07940cd8c8602341d780b0801f0bfc01a904b001215cc5c38f6f04ca01944ad802f12c200140558a1d0f4e22343d487750f461d0c68a8d110afa0c0400083f907ce1bcc23683a709e2033434b84e309820a441ab87f50fde1e0409187cf1b8a03ac224800e80cb0bfc0369047006a00242b98b8701560fa482580051ede28743d088290f521dd43d190cd04ca00bc000805d0c1e058423684f1019e03d41fc86f316ee3ae41048f131ab601947ee904924962d9c322815e81e716fc82240ab85fe412c0028f6f143a1e9c132802f106e400c05586010a760f7c072c46d03b502ae17f904b04ca001450e87a7169a20dc80190471aba3e9a035c00505fe0174035893280db00bc39140078012001c03685810b0a25e2036c00912fa160c4d14067926e25142bf8940806f15cc151402d870a2bf2003c009125a04f44924005800a16c40c782ff000e00b4033803703263f740a3814b039e07fc036857314b249c41e6804e80db073c4f082ff060640fc0048b770bee17e429b855f0a6a183c3009003108a411a033c02d000e00142d8818f0012019c6128b2d072229ec2978573062a013c014882103a215744f84067805a00142d8818f028e00a44f08316807b126c5c3834521d20b72016c007000a16c40c78009005a16d42dc8985007a0e446128067028e00a402b821d138e038424d8b8721d22f4a01ec005005a16d4003818f06060bfc81f80350326412c7ee86e7209208dc5518607028e2594014885900b900b600380050b62002418182ff005a14cc01e903f006e00d4303860f170e1a1402e834712d60e54380403d8a66001c00285b1031e0024596803d184a019c1c6814b0c16183c5c3865b0d0a01b2016c0050b62063c0168c25006e051c0148af300cf001418181951d7900de00282ff032a3ae2016c007000a16c4004800106060bfc03380ab165a2ddc1a383491a2a40fc379839508da126c01a84450e023dbc825897f134a09941d8869912d6223c44880370eea44bc01780cf019a07c44cb84e5097e0a34016887e8157019c00380050b62063c18182ff0ae615e4055903f2086064c7ee8147029600a407282c50e0503962bc8573000a0024072897f134a262c2c1857f068224bc4d580c507bd02ae00285b1072229ec52282da80cf001c002818f0606) (ReplayFast.packedGroup 6 0x315c89b40bf8002051c0a4818f03fe06b490d8a02817b000441e40b3840e000452540b1800228a2057c001029e02bc0f6817703cd02be000871f09a902b600084aa8157000453840a780024692051c00107a5026e0008a34811f0004987408d8c022b8c39d4083806e0c5203ec60f00ef10b457190e680eb000453c406f80024392034c0010e5d019e2448b6080cb000487940278df20974231802680bb2e240f3405ba0663d1485e8ffb240a3e3a02ac349179a2762023c0250d5101160b181570459010e10182011e6d010627689e48077174406f4039804a284201bc41905ed00d60bd91c8805f00941d5402ba4ee1afa014c17d02f638fa007c7db0145002e30383e506b22f5a003c00704c2097c7c84007a06a09947b240058f2e0006003830100160004017802b20a100060078301000e000480282ff00ae40f2000c00706020bfc81e800f000a000401a915902ea07fc3d187a7109e2d3401b8fdf029200a418c8bdb062e0dac01d90530b821b9401c8b7320ad00e60038301001e00e43738f1520b2148c607403b8602001c17f903d006e3f7c0028001006a45640ff814900520c641b581750f4e2d340078a651d76029c30382d520ae03d401c90f91e2900de0028001000e0c0401a91590406010a01ac0070602003c12f82611ee2416402092b880170c04003803b1fbe010c000800502e21e9c5a68301000e00d4828802f001607fc17f903d001e00e41018f150632401452690f90c1e0584080803701aa128a01dc001000a05c43d38b4d0602001c01a9051005e002c0ff92111f51002e180800705fe40f4007800b00ae401201bc00f0c16457201ac001000a05c43d3888d0f46213c01a80370602001c01d9057001e0bfc81e8bdb06320114135883707c60f8482c90050c0211b413085c920a901161b58301000e0bfc81e800f000a1184607905917ee414c1fe87e48087415c01dc00f0c0e0c0400382ff165240f201cc301000e0bfc81e800f00ae0fbc0059004806f000400281710f4e2d343d090ef0f4621b4866875b0602001c17f903d001e10140cc8029085610b482c90571e2a0fbc92988690276025c7ef900520a6051c0a4860f041e085c0d1819d1d76058c07b8f71182207b409a8fa8806b15f4000800502e21e8487787a30602001c17f903d001e3ea4098814d006a10142159057006e10b478a403790da4334180800705fe40f400292531fbe0c540a383ef169e193c335823f0ada413a01ac301000e02ca013c6610fa219a2007c00705f500261528b1c800f001c04d8009001e29ec0cc830305da0e441a284ed006e013c2598b8b058e2cb418a8533000e00d44fd83c920be419472380d501a2020c013825700b609848034035801e0e440048a7b165a0c5422d834509da11b4299852f033200bc0038339006a06ca01bc009001e29ec1c8834509da11b459683150a6614bc0cc802f000e0f2c6118339006b123c26380050606419482e8f731c8e2cac13287a7111a1724830863d03b607ec803400f800e0c0c007906505da00d40148039086e00dc7f0800706063af4017905d1e2e419430e9007007607fc3048b6703d607b412881211f5500ee0038303015e2f2a01bc037029100e601484050606419475e905f000a291483186e7128e06a40a481ff141e0b0409d81ab10de07140e18c9b134a23440568bf6806b001c181800f20ca3af4176905f000a000418c836b07020e3401a83170072418c38086e717ee2d0c57d885704a23dcc3a88043008a015407a80df01ae123c38d820d10be1114234805c80730c5c1819065006e052c0a488a30cd2199c2fe89f50d4d00de0028001060607fc10d813e806b001c181800f06320e3475e82ed1fc206a401a830320ca417c00290630e0201da01ac317000a24f4003830320ca0c641c6836b05da000401a8f170c3a401c3048b671046092405b88d5011a023c8ee4035860641940028035200e098416a8c5d156500d6095806500f9003e0cb8319071a0dac007800910f2065c18182ed000e001482f8ebd1ee600d401b80f502320b5415e82c304be4aba01bc3031ee63af46928d2120be00140048001006e03fc01c825102ea1e8c3a6884f008616fc1dc803b127624f42238047126d00ee0d48d5b04e900e61818ebd1ee600dc07f80891a4a0014004800105fe00e44af896112b605d422387a308261d3440a8125008500e61818f73000a097c05e90071ab6028c56081a900ea238a01bc3031d7a001447b82d50352094412f9207200d00d61818f731d7a3494690800500120c0400081151e2e03dc5658901120e24143a68751096e111c3d1885702e216fc2e083b10b06138c25d400f85da00242bc834708860e041c6832c800f00240078035006e0a1c003403794f60e441eb8344800f00d400782ed000e133401b89ef0dc21b7c2b98620806f00d45978009001e00f401d80fd164a0a6422840078012003c01e800700760014003800f06060bb4004803d006a251401b8381071a00e449e8937097a1c3c0b08429090e0d0437988f700d20964222846308ca047c2728701126a250c46a80cd128d00ee0028685020500e6002842b085a0f5c3eb8701127e0cb447b8947099e1a2c47180bf1efd00de0028007128a00d4004800f007a0bb449c8037007610ac212842d07ae1f5c3808039127e))))) (q (q (q (ReplayFast.packedGroup 6 0x3de7f68c2d01ed0d2602b8b97080a07fc0ab43418fca174a0bcc2ed02f103fe30580fe867f0c14293424197b629d2013c605004d0116120804486770f0c3b341c183821daa19cc8810f49094e19c8252864f0c9c3404335a2e21cca194c4ed0c550c461eb843a8507181c14142678c020c84579822b883208aa0facb690365050e5cb84db175e015c30781f5064e050a123c47b03d3099409241c7906e05841898461092a122c3f5414382860c440e385cd251d071e1888147038e15542e28534838f26b42ea4143862a050c2a985610a6a171c0a341439636174c0a1852f0acd06fe10b8329065e146c1e183c9037e07a45be8c0d0006091c0a341bf841e099c16b86df0b56071c0df8146865314f42bd43238366122c19143278d064a2c96c432381de046a190c48b16c10c7e2a48110861f0b44067430b893a0b2c9674307815e3662181c58d012d0b960db8e3685bf101c06742cb8102469a115c425045509e60a781af1b31068608487ca82cf07b48a1415180ce09e404140e78d56277c35940cd98fa28cc79688a9213500ce05e8793006501be0f78b90806744bc073401f8026007c09c8bcf00663b2c1658dea806737ac00b817b00de3b3c93c82df1da1007e0b3801f00663adc0a881b71bcd00ce00f8167035a06440d08dc2803f059c06680130066033c8d881ff228607b41fa801f004a02f43c9912f05c9007e0098033019e46c40ff801e85e739ec3938370819b059c00980cd1d6a06b480d40cd802600cc06791b103fe450c0f683f5019a375a002c207000906ae5e189df150d059e5e780131d76059c0098033019e06ac29f824d0fcd06ae8d881ff0009059e0098167200a455c151801d058e06aa0b3c0130066033c17985b1003a059a179d1b103fe062a170c36f0e690b4e43d872303621db40fd88048593097c08241c985e62ff20b3c1671b7d06ae170909e8067004c019806882cf072480f40338046006c438401385ea004c0198faa8027059c24f871910f20b4c0098c1d0066391c173905e82cf0bd416880331ee5004e01981670e3221e424f82d31d7a00cc0b3849f0e3221e41698e470066059c009849f0e3221e41698c69200d05b617682c882cf0b4401982f51d36059c70c414f829e000403440a78402029a019c033024306bc7134033827e05b438c8879183a127c1b5834d035600cc72682d51b3100ce0bd8017060604848d3874500650c0e0bd8017021e1c843d4840d14fa3c72180c40d0fa906ae0b6813f0e320e44721813f02da1c641c88c1d02f6005c0d5806f1ba903368a180cd236105b616881af1c2504fe0d783008027005c0bd801303221e743d4814102da075409f4301827237a200ac01500d10bfe35f82fda22a1f64205837285f7044405e90cd0f150bc6236850885cf064c06d42e581ce37b2170c19111090b7e0f7813e85bb05f416dc7890231059e0bd816685ab064c0d0409b8036026a0bcca3902f2109420c86ee85a300840344179941628e430584990af205e20e4c14f03924c0a164c9c71472109424c82a7141615e44fc86210e2a0dd42cf838117f509360be816682f30b24153824d099a1acc0bc86aa859705440db41bb83de04f2073c17b02e604d412881ed1581018607381728023044c3ec8119104e43bc3a08155063a48ac00881bb036e0c2c03042c7821e1ea20c1c0250326060a143c36f050d0b160bd81228523098414842bf840a041215ec1ff18710aee7748ee3032e3b9a15bc60b00ed0ad60cd9264856707bc08784b0856328dc4eb877b24290abe1f680bc854718348b14291851a023a124c261004a0922146d22103110a1e39092830e690a060f780ac84eb15544fe41fd83fa49520f2c14b0292063c0a681e480bb183410c805d240d09be0c78c5284d729940ff808e827304e405e425d83fe041212dc0250e15095e3f28ba6836307ec0d8424b8fb20ab20f2c0bd03121e4c128813303da07920ebc1ef04c2092c0ff81d70f661edc87790db026647fc3d6424b8292052c0a6818f0266445c3d64249849207fc07b42498296063c0c4423fa56a08f608787ba83eb4a2418784db00ae31ac0fa4237a38a044211ac405046707fc0bf422b83660c94041421d86de0eaa10dc17d020d08361f1862904b908263c980bc83fb326408840cd83fe03320f1c17d03b72c0405e41d186de1b0a0e5d12f01790726087879c838b10ac02b416982fa048a000c00102d1070e00082e4837300043bf41b780022f9a0d7c0010eed06b600087568357000457840c9800203220d4c00121c5069e000864c8343000491e419d8002310a0ccc0010a39065e00091fa831b000432f418b8002273a06dc00101b5062600090dc802700040094183800222b20bfc001140505de000886082eb0004239416780020bf20afc0010de1055e0008a16827f0004677413d80021e0a09dc0010c6104e600089b6825700040d641258002222a091c00115790486000871c823f0004394411980022b5a08ac0011679044e000852c8223000441a410f800244aa083c001225104160008be28207000487f40ff8a5e16541df825b0d5503ee00082d081ef000451340f38c060cd2075c00121a10236216808c81cf07b4229408381060c5a070c203014d02ce0a880b2819f2f3c7b840cd83da1c5a065c37d22a903168b8881c8187) (ReplayFast.packedGroup 6 0x5644f8413b806e050c2d88179027642747eb826f05e504ee2d881791f6a04ec544828120f504ee82b80251f6a41c409d8dd0828716c4079c0bd057e1d8c128820502f2033c95c849d15aa037a059c3c1045500de0798037016605dc7838f0f048e3c4208dc28d020903ce05c800507221ffc53d8533084a06d42439284816702cc0bb9010816700dc12980b2816f0d947d240b38b6202e43428fa1202640142428e3708f605ec34c8c5f03e102be10292b5050a194201bc60b017200141e08af3006e020c2128c230c49026e1fe89cc80ef1b9c33a405995de454a00dd2b9093a06aa007cbaf2155001600781c5000a04e4763400582723a84002813900b2006c03b82ed01360b4474e409b822a436c17384571bc1006e00d81391d91016600780050272006c03b8ec905da183c0578eaf00ae10642128059172e083c0ff82ed176e015c2028381004e0c5404d8ed6815f183c057812508da0584202817f03fe079c0f58b8906f902be307825103d607fc14f8056813702dc069825680ef003c002860f055501660d986f32509009e1c0822e803f126c503401b800a05b40074005801e2f3c00f801b1d46026c01380591f3201f40028ef080b3183c551805718723f24202842503fe2abc0a180f31f86065c7e3402780fa3bc403b80271f3201f477886c1019e183c7e48059080a2bca03bc6c10692033a00dcbcf1d762f3c00f800f00ee02bc059811b0316055c307828f019e006c3078191054e05a4852418b8c1e0a3c5e7818a82372ebc7fa81ad213902ce0578bcf001e007c03e860f01660a3c0c580050235062e7f8801d02d1055e3078a3f02ae20dc1ac81c682af106421283408237093479840b3815e2f3c007807d1e2a3f7c059904e815f2f3c007801f00fa183c5518057187210140ff80af02363cda057cbcf001e007c03b860f1872015c325814301e607fc202807d015e046e0ab8323019d02be79781971e6901de13c80771fbd009e0e4802680ef183c5518c3922e2083c03b80af135e499c147848902c61c5413440af80ee0d748ab4077a2ae0ecc30781f91871007e007807d001e183c5e7801f00ee3a8c05782fb1f3102be5e786c11f963f143078aa300ae30e411a8fc880ef01dc5e7800f0c1e04e475680af1b4d01de007801f0d82183c5e78aa300ae30e420281ff02723b3c769817f1da9007e0078bcf019e007c7e28ea300ee026e5d78fc880ef3bc41a48f99040e026a00fc0cf179e007c5d79056803f007c5e780771d223ab4103833c80ef007c5e790531e2a062c7ef401f801e2f3c1828aa300ae007c76983491465007e00780570c1e30e40ff8405179e007c767817f1daa00841698ed1032e02f47658793225e11d49148ecc803f003c02b860f187207fc2028bcf003e055c799819502fe3ce423a8f310396221200fc057080a183c61c81ff02ae3ccc797817f032e3ce41698f34801f2f3c00782ed200a003c1768bcf0272046c113801f1daa01dc1768bcf1d5a0bb45e78e910402023a113cbcf001e0bb409c8ea3044e02341b64227979e003c1768139175e3b4c08d8e91040a089c0478ed4844f0bb45e78ea314563b445428dea8237003c176830e80ef10b443e8baf011a0c5c3d28b690fca10542918b3708d22e8c120822701a2021a007cbcf00ee04e475a811b001e3a3208dcbcf1d6a022408d82d11d3101de5e7807702723b3c12c800f1d2509665d7807702722f3c76782f51db608140478edc8237126c01e82ab0a660c245e6838d023501de5e7813900ee3a8c12c800f1d1109665d78ea7040a2f3c75182f5011e3aa203bc13904b201dc19c8baf06ea080c058800f1b450dd60078e9486730ce40078e8a867302f400783ed1bbd01de5e780771d210966055833902722ebc12c8eb1175e02f41f68df084b308141ba817f0146041420281ef04c60c5c18c8af317b60e34299860104b22dbc74f437585ea0dd4759433982722ebc5e78ed3040a0ce4756833d8162369a19ccbcf055e37aa03bc42d17b61e941d189e70679003e216807717b617943d28533071a0ce424d800f0de50cf64e684fd19e90cb605e83ed1bfd046e08d84d3065a06cc20c83e08557286401e849b15e614d41f28425067a0aaa1bfc6070a690df674b8de502f602f489781f086f72a942b34379855e37e21bbc2af1c210dd61578df286e705ec90881ff2391062e103818a86db0a047684365855e38ea1b1c1af1cd50d0e0d78e6c82f312642bc860b0a6a318451c8a0b084a039c310837502f20e041a1401f9d5a007c751435b82ee033a164c25102090a9e132818884a70814164420d84c6040a013c9bd0c1610ac1068026839326f421582a7039220dc1c383f904a50d063f2835a853f10140bf41c9854e181c21583e3098607220f0c20f042e0cd40b1829f03c1095e0cb8ed902fe3b7a0fcc0c500ce095a079c0f3175e183c61c805708324ba41078217156a0d8c17581f9161e03f414c86370c7214bc1fd834086c72ebc5d28163173a18d45d383fb0fc90d7629e91570c1e30e4107821700ae10645c683c102c61f9428043238c1e30e4107821700ae109420c807d18ca058c5d3838706450d661fc87e486af0ffc39184190c1e06c45b581fb1441003e234800e86ab052c0a381ff029a070a1a7cef707da381a1a6c17b1cf9009e303802707c5)) (q (ReplayFast.packedGroup 6 0x3e04b8005004e10b463e806b001e3e9480f82d51b7d003e5d78097011a025404d8fc9214e0634007409b813608347e5409b8406040c05882631bb101ae04b806b016e3f6a035c08d012e02540358ff71f3206347f9406b812a025c010829100d5025e04d80270896009c3d2836b000a025c17b409b8662009c216800506320c5c574839b0a322cdc23485e72315025e012873508da026a04ac2b7004d02360468027975e009a035cfcb21520e8473640439c02365c6fb922b1c05009e0218005004e183c579822b084a136c1e08095073a03c4035404380863ed4013860f012e415c01282c51ca1015e502811e8087010c0538005004e183c579822b084a015c07b80270c1e03cc5794043804e00143078043014d03ce09b806a814f015c013860f000a0d5c0538c7d080a04dc29580f3036e0c1a053c057026e009c30780a70a1e146428d83c1147e4a1404a86f300d6128a053c027000a041c0b0883706520fe417b81b3062629ec08d80a7094d046e0428b7b01aa03f2083c405004e0d5c02b81370a5609e4079cfad1dda0fcc7d94057804e183c002805715e6109411580f301ef0e7404ac51b0c1e001451f809481e703dc02b80f3004e00143078af3045601ae28d80270c1e001451f83fd250a1324083875503d6082c035827b00960b8c03841078486027c04381f3045a0b8c16092fe81ef015c01380050c1e2bcc11584db01e330e402c821701e202ca079c027000a183c02140b39872083c0228ba902c5015e01380970166015c041cbcf1fbd015e013860f000a30e402b841910ce03cc16880cf037e28fc04140f386ae009a070c19b019b07040a340b3804e029e360830e812f00142ad839100ae05e4586851b0369019e00b82c480c305fc665813c807b05ec00b80bd020e44bc0304037878e0da2013c067006e00f4013809680cf00dc78280a700ce001463e8405073a081c05e8763224e0c0c9294067807a00dc03380a7090a404c806819324a6153c3cc8405193628f2053c0a7006f00dc0668f20806f00f40708037019a080c0798005016631f2070c03701c2033413c8ef881c300dc01e80270406033407080f71e663ce40c98a3a81ef03dc0c98f1c81ef03dc08a90db017d03de0128ac881c3001407080b3257103860138bcf1e660b3c7b840cd815600de01b8efd007a009c01b80f700cf182c002804381662bca01ec0431e0a010c01e82ed00ce025e5e7902280cf00f402180371fb200141038c7d080a0e740338065017a15bc3af8873224e025c328925301ea1b940c780510bb2276c5874067840e019405e8873224e1b2a021c03d05da001451b839d079e0c14033804301c2046c0668f4f004a09840c4818f00a6013c11889db162617ec2ec411b840603ce0478f2281c302ac021c0670086001401e8c7d084a10642028a37073a00dc77e80e11ffa40040798ffb14820cbc02785ed0b52479a079c2f91f3d03861028237011e3fe43368ffe8087019c002803d18fa109420282ed146e0e7401b80e101e60c84611804f009a063c07a8529017a449c89781410086080c3d68f4e81e700dc01e806701c202ac0328b4d1e42080c87a88691dd5038617680f71df9019e01e803700ce038407980af04a202ac0818f2081e703842ba800518fa101451b831b073a02ac05e811101e6449c4158f3f02a636ba079c2030206097c15d40e1800a15d463e8405146e0c6c1ce80e11fd63fa40cc8fe281c33c0c77f831f1e01019e01e800518fa109451b839d00ce308c5158624807b00f4782803d201a00f407081752021038601e80a7806e3f6201ec03d1e3a00f479080e1014d02be24e8a51259d029e01e80371df900f601b803d01563f9a01ec037007a029c0558feb02ea0814002808f015e06447fc8fff07222dc40cc40af8c164ae424e8405040a02f4082806501e61ef412888730ae203745ba80ae814f00f401b80a70236054408d8ffd20023d7c13180eb1f3d029e0538feb025a094c067412d800a0e4424c8a00807b00dc0968a2b007a06447f5882f030642aa0c8c17501ed00f61908005093600f4041915f161503de07b8fde82a323b44178f92825b046c7f588ed04f23d6208dc17504a63d72079c205057e019412888730259039e00b8372806f00140798037073a0aa41584037806e40340798027006e0544799811b017206440738f491e96075c77a411b804e046a0a8c0f3004e00dc0a880b901ce055e829824920f10546013905320ee3de4012825f047d03ce00280f3072229ec0bc815081e700144338037201a0014433803720ee00dc00288671e3a00dc1ad800510ce03cc102813b811e41e2079c00510ce02e4079411b9e66312477240bf9e723bec1b88e0a804f136c0138004806f02fc09d80371dc23c14791817904c23c54012811a817f055c09d901320223e8405f814d05c9064613380048317009400b8e6a82af04ec0ab817903162f3c82b418b840a05e4089808f0e5a41620bcc0050ffe14cc155416d8ae61ffa0abc157006e001426d80cf004f0e443ff80270ab614cc11c4157806e0014067839114f6054618a8419084a2904312413b827616c40bc8bcf065a3bc209dc13b0b6205e40a1cbcf200904ee2d880370276039e0bc860b000a11d426d8593019e4ae424e92cf02a208ac19384cf099a037407382550a5e) (q (ReplayFast.packedGroup 6 0x14e40888c99022a326c12880dd01da058c0ac8c0b0cfe17742b582670b7a0c6c1b78691061a3ce2095c29103520a32049c03b033e025a039c037024216c40398a6b012611b424b870702f203d40688183173202b409583e903da17f404385e90486093c3304183832e0a045cc80bd015a2ecc1f481ed03fe021c1008243049e060c33041798b6229ac38380970336065c5cc8113015a04ac1f4911503da17f41ea840502f1065e1408b99022602f405683e9222a07b41ea8405081a05e40c1c5fd069d05e633486610442093c076808682570a0405e83ed1cb5024e0398a6b006e04842d8803b021a1c1c01f81ff012608540748281025626fc0c1808f212d04ae08c810521de094409880dd029a03b4619814681d30a0405e80ad020a07b412880dd01de03b40408c3304160dac01686c3069e060c33d8a9a812729ac15a827f02c603b416480dc807f052c2f48049007d01fe12c806504a6103c1028a0480e701cc08580f5006e0484138819b009201fc23680d1012603a472e80e7213103a639280bd07da37f2049c281173202b403283e903da1cac04383d5049e1034205812b16fe3d3203fc5b106960d1429785330ae649cc049808100fe03a40a2863d0502019405e875f20f6065c12c9097081e05e20cbc793081631340cb817f0481024e06e825104ee0ba414c809305ae26fc0a4814d05b5024e14080ad00ca02f40f6875f0e5604140cb8f21081a2bdc5b28092832f14cc297820505b20fa431e834e828b03bc076836902c60f0c0ac85688257092c2058234823b07e401d8bcd033e0512039c0370242025c0cf803b08da01cc08e82590e4a094a08ec065017a1cac1ea840d081609a2039c2b5012e067c01d8037024204ac03980d704ee0a4c14a829905d20b5c0a4814d032e0b6c4df85730a6e04720cbc46d050201945cc872b07d20f54043840d0816093c31c8f4c823b169c2d6811d170101ce15a8097033e063c076808100fe0a840b18159029207fc12281dd00e61ed40cb884f0a6e15ac2b38b5f0bba227c026412b856a025c0cf818f04a2037c06b846d01da020403f82a102c605640a481ff048a01cc0cb85370ad62d7c026836b0256397401a909882571c940958f2a832f2b1c4df86170c7202d684b80e71cb501ce03985370ad6159c5af85dd009a0dac133407388da2b1c03280a30c721cac1ea840d0816212201bc109006e02d4048803702122ce410980970336058c07680d701b2094403940b5821216c415a92751672058c07680d701b2094403980a9086a128428d8657034101ce0d5825d189d00de084819708da123c01b807301230244339821303360592039c19708da04240fa817503fe087c05a827701ae01cc3b885e6816b042407682c901ad00de08481f5056a49d459c816301da035c12880370ee2313a01bc10903fe441c20285e7016a022c01681b3006e014c86c8b7b079a14bc4ea429f84923ee212bca6b056a09fc33c8162845740a4115902683b7005c0ed41d79b5237e412b8f0881c3075c0704297872207cc0dfc391062a06fc53d41a983fe05240a68025031207540d44291840a062c0c4428d81b637fa142c26110d245643da868d031509ee1f68df484df18cc7c4400f802e003a0edc17b03b509a61f68e0884cf31140884263822a436c0be82dd029a051c0c78c470f5605ba12ccf271bfa36b412bc155036d094e0d78e5c849b03d4631424b881a0194361872b06c109067a38f41245636c211fc1af1d0908e61bd8568846f06bc7024235835e3822117ce4d01ce41e2116c39703460294582422b91063702113cddd110642c2112c3ed1c79083618e8882841729ac34e814b0d8e089201bd0d9006e0d1a103d04f1e2a39146e3840d002e03c2101cf23011e3c12100c40d1001029602780a5028d051602588a100e249b40a241f980a60134615834483eb144c1ca92cc83e70c640948b3e83cf08440708fcb1f92033c5ac82650dce13c45cd818f24123bc2070c2110ffe29ec1c88533062a30e422d8219013e10f40708b8b09da30c41a241d784221ffc53d83910a660c5461c845b043204a421e41cb95de058a0e4cbcf1f81071e18a89fb1619071627784a0837f04240cb8b7b091e01020dac4630cc106b62118c4e835713b425085190871066627a812882e715e417f40f79f563edc0b98fb501ee3d4203bc41100ed02765b58723013a034a0cbc1091966469c14b827705722c7a0caccb3234e0a5c5c98276832729a41a2416196a22a3c0b0419189360f941f38459088213d439f415187ca0f9c04083f902a1007600e8068831b126c16591a717460f841f280ef0a660d420c1c57317a9007600e80171bc505e6130807682eb04249548c4e82e73eac2058fb482a7092c35f41518622110427c80d88283181c39a80e30e4104b61308017058e005c3c2411f95521bd208dc0bd04c22d02083c2c703e1040e00b8aa881ef1b9c3be40f3831e0534588408b8ae600b404540f1863a0f42058c05915de088c28a8672804f05ec013409b9966042426f809a814f008c5b6409b8942132406b409794ae051a04ac1cb02e10236087870a80fb02f416e912f029a1da2035c2af1cc1009e9098a84801f05ec0b94005804e01f4013842d000a29ec0358097001e3dc2035c027085a00142f38319062e2f6c1cd846903e9) (ReplayFast.packedGroup 6 0x27c7d58f730042024a01cc015000640fc3ca8f72805f0abc735402384c2003a00ac0030082084400a8a0901c2033c0118b5d0072101c82b90531c8a099405f40238006010400a80e105be010400a80e11412000c0f38fc4802b01041088003002a030409080cf005e068c5329215043210fc5ae80d500ae40f48248f130046103c05340578422086401080e900ae2d5472840e98f8e3c5206ad04b20b2197479140a784ca11e4508877d17420dac372827d162626fc57f402f8422029c017903d208a091c824402f89e600ba053d04b20b241e4524907e8137091c72c402f842200bc02b8b55043a3a12017c26516aa076c735401580820844001822d002a00bc05384790042099404d90451c86412405fc00f18be2f8204dc09b1c9a217472840a784223de47b78e131efa005c205823303c900567bf80151ca501ce131907280af099400780a70f51010600181210d0a304c0ed8e12805f000c1168fa701ee3ec2001c0570006084403c804103e60dac070802e80732f3c054402f80f201cc01782110072103c0d78e50807306bc01c8e44805f00bc78a40418082015e0d78e468083015c090800300f208440208e432092412c789903d002e145a020c003042201e403980bf242a068c04b810d0462010433b81cf0bb20dac36180d19e2a36ac0088f18817f02fc0d78e4514a6393205fcf151e3a21447904073979e416202bc121000601e402b818f00e602fc0d78e42817f08b410880db1c9a39446fd840b049605fc29982bc80e7036c729405780f208440a5809703fe03d403980bf1c8641247898017081e015a05fc09701ea052c0ff8147029a1b241168079017e19dc0e6804f06d606dc1808dfa817f085c0ff807904220ad402282d701da037423682011e3a3c84205817e80e7412c79180731ca5010653282170346188c90a807904220ad402282d703ee03b407480dc8007000c02081c901a2401a020c0bf1412000c3ff816d072229ec14b81bf0a5e0c54961841f14360c6c02c80b5091e01041928b7b079203547d580fb045640aa07dc187018e03ec13080e715ca2b7457585b31ce503ee8598227215d034606880e7179e398205fc003024202fc11280bc817f000c05f812081a306bc73b40bfa07e4194723801704c2026e0bd811e8127031c90840038006024c04d901301f6401204dc093017e026c1308bcf03b6391205fcfa904923eda049c093000628243ff816d072229ec14b852f062a101420f805905e202d6961834506762b140528af5056a09fc0a280871366037204dc1af1ca5024e0018a090a1604240ca8097037e11b426f818f01361284128851b03420dac04980b5142a407c4299022816b285481240939412024c5e780a9016a04940738e66816b039c73540a9855e39b2049c09314463f144298fc8812728547e54073881a005c02b4003800606bc71b40359f460abc71c4003800600d4049846d017e02a403981a314ca485404b81ff029a03d406880e903da07643d990ef016a04cc7d340b5840208ec05a40e9845a128428c84c300b2021a05acefb1bee005c11e886881530424109822317ca02a40488b49080a03b41ea80d71012094414982990f7a29dc0908d5d1d06039c85f409380fe00d4001809300fe04ec11b8205047d024e05f817503fe04ea03fc1a3007f024c0848096806b000c0ca810b14d600ec0868035007e03a403f81a314ca485436481ff029a08ec0f681ef016a17f4094867704160bac1c5827701ba03bc0d984010cf618e431d853b0dc104a653582b514ee058c14c82a501b901fe03f908481d30a7c7df403f806a06540858a6b007603d40018121007e055c0d18a65242a082c0ff836b060205340ff81b7011e382a01fca6b007603d40ca82b504fe058c07680dd04a20a4c14c8a7702ae299490a81ff029a077411d87b50f761d6c631810f004a212a01ac195021629ac01d810d00060a2c383803f03fe03a47de9095006a3962074c21503fe29ac01d8195024203a4145812103fe03d415a822101da037412883370532077453b87b50eb604a4905823b02fa05340a38049069615cc1a64129824207bc6318f48821706540018093034601ca03fc249212901ce1178120806f046408290ef03fe296c098400380fe01cc01b8121025216c4085846d14d602fc25087070a32146c07784c5098e130c02c808703da2d5c095820b0336000c2fc81650b5605240ff8197137e482a095c5b114d602fc383846d056a065c0c14129824200dc039807f14d600ec09481790b6204343838065169a06a410a85e90bfa04aa0d4c19b186605940768149113603720bcc27f186603b406e8293053229dc095c28100d2009482a412994d600ec07a814b03fe04a415a820b06d6060c18082028253051c0a6814b03fe1a7433b816301da037412882930532077453b87b321de2cec09981ef0169042e32b81c480ff01fc0398037024202fc250851901de130c02c808703da02b205fc4ef0251024e0a582710586025a03fc121006e01cc0858c530126063c07a807f0256045408880ad03aa436c3ad8c63011e02fa085c2b5012603d40858179030740f4124904a82f309c40c78281022a044405e80ad21b61d6c095825103aa037407681630306056433f853902f215ac100831b050a02fa0c1cc63069d04ae095810482f3)))) (q (q (ReplayFast.packedGroup 6 0x299410b81a3242a00e405886e50ab2024c0ff804500660044844908f034e4232008c003008a156453281ff242a024c1168217034602c4372807100b6426c85680111bb5016e001804500ba29940ff92150126085c0d180b10dca021c2b886770bde016c2eb40879e76069c79e40719fa63f340d38fd080ab0154019806a80ab002401c80030ae2015202dc36b02a50156108860d013d00e601c8033045a01aa01cc00900660484001803921160154019808680ab05f43068c691f02008409140398066002409080a700a900ce01c8003001200cc02d91710346299490a80b10dca024c0228211209229940ff805d00e23ca40d38f2680b7000c01c8009042200cc02d90490aea068c3a786e500ba08b405c8a6503fe01c6207808880b700cc90a800900b6000a019c0090072048403880030ae2084406080bf015a0314843802500663972062c40f0226044488a886d07aa11b40ad80cf09e611dc0198e54815b3c9401280ac818331a456880331c8502b60198dfc80e300e400482110242000c03881130182445406784f3006602fc05c80c5015a420a062ca91081e3972060c003007200248a181ed0242046487789bf026902e65e78f24814f029c00140718072002409080710005027e61c809f03c101c62bc80b90c1a31a40388021006605a472b40719f0a3e0c08c817d21de488c6da40398012000c01c9215029a08b40908119022643bc09981ed228601c2058c5750baa12a44ff404580ba15d490a8a65042245c415a85eb0a6e011419a86d50536169a044c65110e6019202dca6500ba08448b88b8d008900e600481210006016c04482110ae202e4058805d0316044c01987d9007239ec91a8da08163102c2b8811300ca445443980f9111213ca044c003011231a407c8211002e008470f40898ae20bfa02dc0090242000c04480c100b502b60be80bd03c61e4c897825102e22b040c781ed242e04ba02dc211015a016c05840c18226102c03880bd0f26044c88a91712362450c139820f03da04cc0a681470336058c14e924101b902fe05e87930c1a481c902849304a213cc0f6818901e604ca053d1710c1a0ad461c820f171a058a044c2110c1a15e40b980a700b7183424981ed011208440e98689026e086c02d8021006639fa05cc2110c1a0ad40f08c38816342dc85181d11e8902b605e879302fa1834091813502ce13ca053c0a704963d12053c17d0496048c00b8e08813f31a40cd805d0199024e2ba80c50a761b342f787be812347f40b8406b979e4132017c17d248d00260178121001201aa043cbcf210101ae5e7806a80e313cc5b6402f805e00240a1405794d60ad413f816304aa015a017c009005e2f3c7dc82af1ca900be5e7802e80b302f4075912f001e39a2017c02f024200240018a89006f0a0482a402f8012000c01781a3242a15d401b86f9004e1d3a01bc07f019e29940ff8058805f00240908003005e00dc1ad4043804a2aa412d4037806e01c404380bd06661e4c1f68042810f081c038c109012100de53582b504fe09540b18037004a03b406b80dd021211b417087c7046d00de15a8a6b04fe058c07680d701ba03d4084846d022600dc55480171cc900de0898281015a00dc5cc810f03aa0fa400b820104ae381a017c009061e2f3c017800902420d8c03881ff040a03440ba8199189d01c6043818f007d00be004835b0012048401f819f005e07fc15a80030292056412a814d012611b45e78070805f2f3c0174093856a037406f80ef09fe03b43578163157e2dd45ab852f0a6619fc040863a805f0024090803f031e00bc043cc17020a019423682510ebe32cc06f824d051901c660b82dd214501662798366804f15d413a916680130024013900680af03b406e40278012048400180271512015c83081ef041204d40bd8e6f185e367202bca7f0412015c09a817b1c8d015e0f782af1ce9009e00180c7004d015682e905f1b92083482d4027a0ba057c05e80270f2629fc02c826e804f0b7405e814d0f2644bc0a38135031e07bc5958e748013048400180092006390c00b80551512009c82340559c86005c0bd9043242207fc02c8a1280130154004812101721e1c71b8aa901b61e441f5405582ee0022018c59b20dd00260908009000600c41bb8579093e1c6443c8bcd072a0d7c0d9805504960de202ac093044606b2018cf610af2127c38c887900622f3402a83690c0a1acc07780d9234e01243648255056a015a02cc57900b1002600180090241016624f871910f22f341b48519088603bc06c91a7009201640a3814b010e05340ff8b22801315e40049167015a092c08c80bd03da43bc038857d07da0262038c5790c0a027c24f807100aa0ad413f8a4e813f1e7c098814d0ce609ea038c579093e21e45e683690a32110c07780b1010d0026140857900122a240388f7b0127127c01f81091966066c109825480e3092c08982fd1e99002611680091ef600c62bc849f0e3221e401f8bcd0092498c1b44009823243bc05681ed0af217fc29a80310f3e04c40a681470292067c0cd81ff020a094494980090da218bc0e58086806315e424f8719007e015401840578496075a020c261006f05f405e912f02de063c01b403988161034704401584c2076a001c003061e00e400a800302da0e4453d8315038e27ec15a80711716) (ReplayFast.packedGroup 6 0xbd47f7400f801e3f9a03ecbcf002a02ac7ef401b83a6002200ac1d3002a002477e8dab029e048200ac005179e3c941e7801b05ea3cac00a8dfc80f73f7c03bc2f51fd9004e002801280e7010c7ec407180a201be2c3811680db48540d181c10ced017e10b81ea80b70f242fb4045808a000a023c1b90067005c7164029965e017c5a84019805200147cb4013808e3f72005c013001601b47ec801300160062009c279002600ca005c13700da000c00480050016400a00cce2d1f2a2a240dd80628017002c00c806f02da016a037c00b01060066002800280173f7400581810005002e037801900e240fc005904705663e9a038c3cf000501be2be809900da049c003406d80861b04001914303da3e5409e8e2c809b2a84026406b892a043406f4063835e38ca02ec17d112d016e09c81af1bc90166921816b0d05015e20880f080ab0bd400140498c1e0a3a023c2791f4d00c605e80311c4901060128040808b0ffc0fd81b101a602741278062803f15cc00f404384f20482020c0171ca900fe01080171c2500ee5958353034a063c4ee81bc8073009402a4031802e0b32017c00502c100b60028bc48053000c7cd4009801204fa003c007027d000e001813e804f15dc00f402383ee058a00dcef3000a3bba008c025001d002e29d87f30015003e0fe80e305c1002e093801a8013000c0038011004a0024007800b050e4032008c0030012002c17a80b680132f3c0058009242a08b40a68fa5036e38ea004c00b200a002c0908007000629ac004804514d60024303849b143226ec5eb83e5083628fc03d8081005200b40d980dd068a02d41e28251014a063c0b787a121de04c453180308017002c00182f506b6000c00592b9080a1274003812105ea28ac02b80af04a2008c00881af004a010c73c80f11b3d008e2be8127035e0cfa008d051035e05f40378e68801f068c90a857515da27f437c80270e9e2c4c141841b01fd002e007826b0015003e00180070242002c11681af0686010c740833f178d002e003800b00060094198814106de055a005c047000e000c535800b0013181c004400b8242002c02080e71c95002e090800b002e394a005c08d20e500262b9800b090e124404587070a42106c0da806c800f2f3c0038009016e001c004800f0242004401180ce8023000c008800e8047097c54480588023182c002806a801f001c00480b7000e0024001800f14ca1fcc0ff8fa9014602f40f7912f0021003e0908281001d004685480231cd1003e0038009024200e400880030c02001c00480050242003c23683e507ce0fdc22084f909ea0d6c961803a8023001c0048121001e11b40ca835a801f02a415782611cce0494735400980060bd409080030012004480980bd225e0ddc132800f1c6d00460908281000600bc008900e805f04840018009002202f40bb83ed1c3900462b991bc801315cc0c6849b227a0474024803e800f00240038121002202f40f78793005e04f4732400780060bd4116800300b6048408a81130222017486d87d910da40d48198071000e003c71f4071a05e1b9c0029015031a126c50c8f0b082202ec15692ed26120c6c1b5902d0cd6064a02ec22d00b6048405e8793022a436c0be82dd026a05340f6805d00e601c47b5407385ba05340be8021012101c689c8f6d1ece1ae437386850d2901760018613000a063424d81470292067c0cd822900760ba4122810d00921b740c28bb1151e185a02dc28102410026004805b2142017481080030c1600147e3815f019e01ae24e830b02a101767e39021008242a202dc003000a048417a805b212e424c020901680b7000c17a822d0242016c81d9031206e40e408a82dd02fa436c0a681f11ed206347868149082208ca02dc22d00060bd402d90bb216a42e413080771e8606341688f8c80b7000c05e82f500820fb4743400982420174004805b20090176004805b022a436c0019051105a28ac067405b970a000a004c009242a0534116805b00ba0b7480e405d801208b403f835a80b700241168a6503fe3e940478fca808b02f41f682631c7d0026090800900060114828905320b2415c82780c90222063c436872313d2052a022c1210012000c30085390af500de0c681908063402c6de922b20110026004907f202201048384009800621ec236849b0d0a01cc092900d00623de2001c00300122824022857100b600dc06182a3019607fc0f0819b028e053402e90630386416a02ec003008a2a24830805b800601142b88009151228241c7803701860a8c06581e10336016c0a3814d00ba101c05e80cf0f261a6c8a1405d9f5a3ecc1aa8fb4807302f41f68e68806f2f3c0048003071e401401c800900060114544838f006d01160048003071e01ac0048003071e01145e781af1cc9011602d920f0089016e0048003071e011e0d78e44808b3ebc02d800300120e3c022821114123ec47d088031c4e033c5ef8fad00ae11b4023405b8012000c1c78fa8808b2f3c01c800300120e3c02280bd07da3992022c00300120e3c01c805b008a0b7403e81551cc5016e1c7807d1b35011600180450c1a01748b88b8d016501160018009071e00e4008800300120e3c01c859b019e00fc0c7804500ab005c722404582fa025201cc00300120e3c019cbcf1f51004680e807d1c750026001800900aa)) (q (ReplayFast.packedGroup 5 0x345308565077e0f346328070801b0014006832b077a0f2c02740198472016c2b54017801a0caa008c13f003a004400290030022002c002860f0032424472c801702d2048200cc0110016001400c90412086412c72182f517be40f200cc0190022007c008800b000a044c05e87490fd244bc821903d0076390a00fcaa30c1e001401b8a81003e11b482481e91edd007e5518bb7005d007600a80190d0e074c00340198026004609f80190012006400e80110242183c005801f007e00a40be803d020e384a014c0671c95007e551860f0016001403c8037007205a48388f1b1c961044030401d803200440908aa30c1e002c00e802900aa1b04279801e805341b4839820d1ba5007e0b4907120ce373402b8f1a803b002c3078219092601e408081ed04a2007400580210c5a3ddc1068f74803b0284833819d1b99006609080110016010c7f18fe5041a36ea008c00b20d241bc08c90ef024248ac6e7400b801600e4034400b803e002c01f87308017010c00880191546183c00e8331005a00a4249813f019e002c024806c801700140058011006200f409040319cbe026c72e4029802207dc00c8011008a00a48b58030805300b400e8331027e002c00880290c1e2edc61c8b570062085c03e89ff02c601bc2d581cd00a20bbc1444031827e051c5ab807c805b00445a580110c1e00741988c650022183c09f807900622a8c0b1807d005a03f404b80358b0e1cdc017402d828e002c008813f005a2a8c0ef806b155e183c03c8031000a45ac4ff81cd009e00d48ed839e806b0044005800500ba0eec41b8b2f0b5500b603c8aa302022a640e68a57009e1cdc016403184da017a00ec011000a007400f80311ca9007e00f8010806300f47dc401d800a2b440344019800a004430783cf0032019c71740118022004c0088005000e006e343801500690046018801b00220072018c0310037010c0048fd900163fb413080eb00c6180429d801b00c90106002804080bb144c2c8400b80160bd4187401b87fe039443d401183a600240218015179e01ea000c01b02420004021801500ba018c3008fe7002201ee7ef818d05a23d7202ec1ef179e046c03d40018242006c02e81391b4a309437b800102b90176090801b184a036c716401583a6005400481af00ba0014714407d8336067c0b1405d800a0174128825f13a60bd405780ce80bb076c0028e42802b010c03e801500fe01742be8573024201dc13081db01320dfc040405d866201747118f9d025a01ea02ec33100f6017413081db1c620be4031887b0936170c70740818226023c10281031c6901fe002807d1c5e3e5c00281db04c2) (q (ReplayFast.packedGroup 4 0x10c0d78e2d0002002400a80070003000400586c1172e085c551860f027e48540d1800d046200142ec8c6513fd00160008bb71546002c09f9215034600342c3802f006a03f4013836b08da07b40a6860f000a02141f184050056010403a87351f710036029804b07162e3a005c001027e068c90a8b97042e0062000c00d000204045928b8900860464877800d00022c940f6800b024248e47f240018086004c00080091fb100360078013001a0004039400f80860484006800b001e183c0ff8fe71fca011c7f5807702fe05a4202802107ce126c7ae400f8c1e004c00680431fbe0094007400d802600240228011176e2a8c00d80fd006a183c10b820f027e0ad40b18c11066a016400680171642295a00bc52f002204fc15a8aa3176e005c28d8513003e00ba00dc217041e004409f82b500450036551820f002204fc15a8217176e0032009c01b00262e5c00e800700250076009801595461a1c00a80052005006e0098005003a2a8c00d401d8026001c00980450026083c02c8217002204fc15a8163176e183c006852f03c2007400b851b0a2600bc632806f003f129c1c2804d16ed005e008800b000a17dc00b856c803b0044009820f027e0ad410b860f02c62c846328013027e00665db806f14ad003602c81630c1e004400580191642) (ReplayFast.packedGroup 0 0x43000200cc03440018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34419 : (runProg 6 (evenMask 217) (s34419,get4 s34419 0) p34419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s34419 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3699,Z7632,(R u1 Z14 1)⟩,⟨Z1374,Z5068,Z1374,Z1374⟩,⟨(R u74 Z2178 74),Z5934,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2927 113),(R Z6926 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 (R u66 Z503 66) 74),Z3862,Z7769,(R u74 (R u66 Z503 66) 74)⟩,⟨Z1519,Z5287,Z1519,Z1519⟩,⟨Z2319,Z6244,Z2319,Z2319⟩,⟨Z3099,(R Z7030 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z740,Z4219,Z740,Z740⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2456 48),Z6500,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3258,Z7329,Z3258,Z3258⟩⟩,⟨⟨Z1114,Z4627,Z1114,Z1114⟩,⟨Z2004,Z5707,Z2004,Z2004⟩,⟨Z2749,Z6684,Z2749,Z2749⟩,⟨Z3458,Z7454,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3739,Z7709,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨Z2224,(R Z6026 u68 68),Z2224,Z2224⟩,⟨Z2978,(R Z6945 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3880,Z7809,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z5362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R Z6296 u82 82),Z2342,Z2342⟩,⟨Z3137,(R (R (R Z7085 u34 34) u82 82) u98 98),Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4327,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1839 u34 34),Z5528,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2481 112),(R (R Z6541 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3319,(R (R Z7360 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z1192,Z4711,Z1192,Z1192⟩,⟨Z2025,Z5738,Z2025,Z2025⟩,⟨Z2778,(R (R Z6729 u68 68) u70 70),Z2778,Z2778⟩,⟨Z3517,(R (R (R Z7512 u34 34) u82 82) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3794,(R (R Z7735 u34 34) u98 98),(R Z322 u3 3)⟩,⟨(R u96 Z1444 96),Z5173,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,(R Z6070 u70 70),Z2240,Z2240⟩,⟨Z2999,(R Z6991 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z627,Z4015,Z627,Z627⟩,⟨(R u96 Z1603 96),Z5422,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z6348,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3175,(R (R Z7132 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4407,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1911,Z5564,Z1911,Z1911⟩,⟨Z2645,Z6574,Z2645,Z2645⟩,⟨Z3351,Z7387,Z3351,Z3351⟩⟩,⟨⟨(R u96 Z1232 96),Z4769,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z5788,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6832 u68 68),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3572,(R Z7539 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z377,Z3829,(R (R Z7751 u34 34) u98 98),Z377⟩,⟨(R u21 Z1484 21),Z5224,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),Z6134,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3046 u115 115),(R Z7009 u70 70),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5458,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R Z6398 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3208,(R (R Z7297 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z4531,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R Z1971 u98 98),Z5606,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2673,Z6624,Z2673,Z2673⟩,⟨Z3428,(R (R Z7434 u34 34) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z1284,Z4906,Z1284,Z1284⟩,⟨(R (R Z2131 u73 73) u97 97),Z5854,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2843,(R Z6886 u70 70),Z2843,Z2843⟩,⟨Z3656,(R (R Z7590 u34 34) u98 98),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3706,(R (R Z7691 u34 34) u98 98),Z160⟩,⟨Z1381,Z5077,Z1381,Z1381⟩,⟨Z2201,(R Z5958 u68 68),Z2201,Z2201⟩,⟨(R u113 Z2934 113),(R Z6930 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z3868,Z7776,Z512⟩,⟨(R u32 Z1531 32),Z5304,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z6268,Z2327,Z2327⟩,⟨Z3105,(R Z7054 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z761,Z4235,Z761,Z761⟩,⟨(R Z1786 u51 51),Z5499,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2465 48),Z6520,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3262,Z7347,Z3262,Z3262⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4643,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2010,Z5714,Z2010,Z2010⟩,⟨(R (R Z2756 u50 50) u53 53),Z6696,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z262,Z3760,Z7713,Z262⟩,⟨Z1409,Z5139,Z1409,Z1409⟩,⟨Z2228,(R Z6040 u70 70),Z2228,Z2228⟩,⟨Z2986,(R (R Z6950 u70 70) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3884,Z7816,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z5381,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,(R (R Z6310 u34 34) u98 98),Z2346,Z2346⟩,⟨Z3151,(R Z7094 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4351,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1865 u98 98),Z5537,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2485 112),(R (R Z6546 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨(R Z1197 u85 85),Z4727,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),Z5745,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2783,(R Z6768 u68 68),Z2783,Z2783⟩,⟨Z3524,(R (R (R Z7523 u34 34) u82 82) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z346,Z3810,(R (R Z7739 u34 34) u98 98),Z346⟩,⟨(R u96 Z1452 96),Z5185,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),(R Z6084 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3018,(R (R (R Z6995 u34 34) u70 70) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z634,Z4031,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5430,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6362 u34 34) u82 82) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3182,(R (R Z7136 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4423,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5576,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6584,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3378,Z7392,Z3378,Z3378⟩⟩,⟨⟨(R u96 Z1241 96),Z4784,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z5814,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2821,(R (R (R Z6841 u34 34) u68 68) u98 98),Z2821,Z2821⟩,⟨Z3615,(R Z7544 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z3842,(R (R Z7755 u34 34) u98 98),(R (R Z400 u68 68) u70 70)⟩,⟨Z1499,Z5247,Z1499,Z1499⟩,⟨(R u112 Z2286 112),Z6148,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3051 u115 115),(R Z7013 u70 70),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z695,Z4159,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5462,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6414,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3223,Z7305,Z3223,Z3223⟩⟩,⟨⟨(R u21 Z1045 21),Z4547,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5642,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R Z2677 u115 115),Z6644,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3434,Z7441,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z4926,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2136,Z5860,Z2136,Z2136⟩,⟨Z2866,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2866,Z2866⟩,⟨Z3668,(R (R Z7594 u34 34) u98 98),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3715,(R (R Z7695 u34 34) u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨Z1390,Z5092,Z1390,Z1390⟩,⟨Z2209,(R (R (R Z5992 u34 34) u68 68) u98 98),Z2209,Z2209⟩,⟨Z2942,(R Z6935 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z531,Z3872,Z7787,Z531⟩,⟨(R u32 Z1535 32),Z5309,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,Z6276,Z2332,Z2332⟩,⟨Z3121,Z7060,Z3121,Z3121⟩⟩,⟨⟨Z768,Z4251,Z768,Z768⟩,⟨Z1796,Z5504,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R (R Z6533 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7352,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1160 21),Z4671,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2016,Z5721,Z2016,Z2016⟩,⟨Z2764,Z6708,Z2764,Z2764⟩,⟨Z3495,Z7482,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3764,Z7724,(R Z270 u2 2)⟩,⟨(R u32 Z1419 32),Z5143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,(R Z6050 u70 70),Z2232,Z2232⟩,⟨Z2991,(R Z6966 u70 70),Z2991,Z2991⟩⟩,⟨⟨Z590,Z3979,Z7826,Z590⟩,⟨(R u32 Z1579 32),Z5409,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6320,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3155,Z7105,Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4375,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u113 Z2508 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z7372,Z3327,Z3327⟩⟩,⟨⟨(R u32 Z1209 32),Z4751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z5750,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2787,(R Z6778 u68 68),Z2787,Z2787⟩,⟨Z3542,(R (R (R Z7527 u34 34) u82 82) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3821,(R (R Z7743 u34 34) u98 98),(R Z351 u67 67)⟩,⟨Z1466,Z5198,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6108,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6999 u34 34) u70 70) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4047,Z648,Z648⟩,⟨(R u32 Z1629 32),Z5440,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R Z6372 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3191,Z7149,Z3191,Z3191⟩⟩,⟨⟨Z993,Z4487,Z993,Z993⟩,⟨Z1933,Z5580,Z1933,Z1933⟩,⟨Z2665,Z6598,Z2665,Z2665⟩,⟨Z3388,(R (R (R Z7401 u34 34) u82 82) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z1247 96),Z4803,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5830,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2833,(R (R (R Z6846 u34 34) u68 68) u98 98),Z2833,Z2833⟩,⟨Z3619,(R Z7549 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z3854,(R (R Z7761 u34 34) u98 98),(R (R Z405 u68 68) u70 70)⟩,⟨Z1508,Z5263,Z1508,Z1508⟩,⟨Z2307,Z6158,Z2307,Z2307⟩,⟨Z3056,(R Z7017 u70 70),Z3056,Z3056⟩⟩,⟨⟨(R u74 Z716 74),Z4179,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1652 96),Z5478,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6428,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3233,(R Z7312 u82 82),Z3233,Z3233⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4575,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1990,Z5661,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6660,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3445,(R (R Z7445 u34 34) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R Z1330 u10 10),Z5001,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5866,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2878,(R Z6899 u70 70),Z2878,Z2878⟩,⟨Z3674,Z7607,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3724,Z7704,(R u1 Z201 1)⟩,⟨Z1400,Z5107,Z1400,Z1400⟩,⟨Z2217,(R Z6014 u68 68),Z2217,Z2217⟩,⟨Z2962,(R Z6939 u70 70),Z2962,Z2962⟩⟩,⟨⟨Z544,Z3876,Z7796,Z544⟩,⟨(R u96 Z1549 96),Z5330,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z6284,Z2338,Z2338⟩,⟨(R (R Z3131 u53 53) u57 57),Z7071,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z774,Z4303,Z774,Z774⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5508,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z6537 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7356 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1173,Z4695,Z1173,Z1173⟩,⟨Z2020,Z5730,Z2020,Z2020⟩,⟨Z2774,(R (R (R (R Z6721 u34 34) u68 68) u70 70) u98 98),Z2774,Z2774⟩,⟨Z3501,(R Z7493 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z309,Z3771,Z7730,Z309⟩,⟨(R u32 Z1430 32),Z5147,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2236,Z2236⟩,⟨Z2995,(R Z6983 u70 70),Z2995,Z2995⟩⟩,⟨⟨Z618,Z3999,Z7846,Z618⟩,⟨(R u96 Z1599 96),Z5415,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6336,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3163,(R (R Z7128 u34 34) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z941,Z4391,Z941,Z941⟩,⟨(R Z1897 u53 53),Z5557,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u113 Z2550 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,Z7376,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1218 32),Z4760,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z5764,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2807,(R (R (R (R Z6796 u34 34) u68 68) u82 82) u98 98),Z2807,Z2807⟩,⟨Z3559,(R Z7531 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z357,Z3825,(R (R Z7747 u34 34) u98 98),Z357⟩,⟨(R u21 Z1480 21),Z5217,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2269 112),Z6120,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3035,(R Z7005 u70 70),Z3035,Z3035⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4091,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z5454,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R Z6388 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3202,Z7167,Z3202,Z3202⟩⟩,⟨⟨Z1024,Z4515,Z1024,Z1024⟩,⟨Z1948,Z5586,Z1948,Z1948⟩,⟨Z2669,Z6610,Z2669,Z2669⟩,⟨Z3397,(R Z7409 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4863,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2112,Z5834,Z2112,Z2112⟩,⟨(R Z2838 u115 115),(R Z6862 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3649,(R (R Z7578 u34 34) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z3858,(R (R Z7765 u34 34) u98 98),(R u74 (R u66 Z499 66) 74)⟩,⟨Z1515,Z5267,Z1515,Z1515⟩,⟨Z2314,Z6166,Z2314,Z2314⟩,⟨Z3080,(R Z7022 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z736,Z4203,Z736,Z736⟩,⟨(R u96 Z1656 96),Z5487,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6446,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3248,(R Z7318 u82 82),Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1098 21),Z4607,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1999,Z5692,Z1999,Z1999⟩,⟨(R u113 Z2724 113),Z6672,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3452,(R (R Z7449 u34 34) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z1340,Z5058,Z1340,Z1340⟩,⟨(R u74 Z2166 74),(R Z5879 u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2891,(R Z6921 u70 70),Z2891,Z2891⟩,⟨Z3682,Z7622,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3701,(R (R Z7688 u34 34) u98 98),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1375,Z5071,Z1375,Z1375⟩,⟨(R Z2183 u98 98),Z5943,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2928 113),(R Z6927 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3863,Z7771,(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z5293,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2320,(R (R Z6254 u34 34) u98 98),Z2320,Z2320⟩,⟨Z3101,(R Z7031 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z742,Z4223,Z742,Z742⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2457 48),Z6508,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3259,Z7330,Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4631,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2006,Z5708,Z2006,Z2006⟩,⟨Z2750,Z6686,Z2750,Z2750⟩,⟨Z3460,Z7455,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3756,Z7710,(R u1 Z212 1)⟩,⟨Z1406,Z5133,Z1406,Z1406⟩,⟨Z2225,(R Z6030 u70 70),Z2225,Z2225⟩,⟨Z2979,(R (R Z6946 u70 70) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3881,Z7810,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1560 96),Z5368,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z6298,Z2343,Z2343⟩,⟨Z3139,(R Z7087 u82 82),Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4331,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1840 u34 34),Z5529,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2482 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3320,(R (R Z7361 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z1193,Z4715,Z1193,Z1193⟩,⟨Z2027,Z5741,Z2027,Z2027⟩,⟨Z2780,(R Z6732 u68 68),Z2780,Z2780⟩,⟨Z3519,(R Z7513 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3795,(R (R Z7736 u34 34) u98 98),(R Z323 u3 3)⟩,⟨(R u96 Z1445 96),Z5178,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,(R Z6074 u70 70),Z2241,Z2241⟩,⟨Z3005,(R (R (R Z6992 u34 34) u70 70) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z628,Z4019,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5423,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R Z6350 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3176,(R (R Z7133 u34 34) u98 98),Z3176,Z3176⟩⟩,⟨⟨Z967,Z4411,Z967,Z967⟩,⟨(R Z1918 u97 97),Z5565,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2646,Z6576,Z2646,Z2646⟩,⟨Z3352,Z7389,Z3352,Z3352⟩⟩,⟨⟨(R u96 Z1235 96),Z4773,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z5807,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2815,(R Z6833 u68 68),Z2815,Z2815⟩,⟨Z3578,(R Z7540 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z378,Z3830,(R (R Z7752 u34 34) u98 98),Z378⟩,⟨Z1485,Z5230,Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z6136,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3047 u115 115),(R Z7010 u70 70),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z679,Z4135,Z679,Z679⟩,⟨(R u96 Z1645 96),Z5459,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R Z6400 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3210,Z7301,Z3210,Z3210⟩⟩,⟨⟨(R Z1040 u68 68),Z4535,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5607,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2674,Z6632,Z2674,Z2674⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩,⟨⟨Z1293,Z4910,Z1293,Z1293⟩,⟨(R (R Z2133 u73 73) u97 97),Z5855,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2846,(R (R Z6887 u70 70) u82 82),Z2846,Z2846⟩,⟨Z3658,(R (R Z7591 u34 34) u98 98),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3707,(R (R Z7692 u34 34) u98 98),Z161⟩,⟨Z1383,Z5083,Z1383,Z1383⟩,⟨Z2203,(R Z5978 u68 68),Z2203,Z2203⟩,⟨(R u113 Z2936 113),(R Z6931 u70 70),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z518,Z3869,Z7777,Z518⟩,⟨(R u32 Z1532 32),Z5305,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,Z6270,Z2328,Z2328⟩,⟨Z3108,Z7055,Z3108,Z3108⟩⟩,⟨⟨Z764,Z4239,Z764,Z764⟩,⟨(R (R Z1788 u3 3) u51 51),Z5501,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z6524,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3264,Z7348,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4647,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z2013,Z5715,Z2013,Z2013⟩,⟨(R (R Z2757 u50 50) u53 53),Z6698,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3489,Z7469,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z263,Z3761,Z7714,Z263⟩,⟨Z1410,Z5140,Z1410,Z1410⟩,⟨Z2229,(R Z6042 u70 70),Z2229,Z2229⟩,⟨Z2987,(R (R Z6952 u70 70) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z565,Z3885,Z7817,Z565⟩,⟨(R u32 Z1575 32),Z5387,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,Z6314,Z2347,Z2347⟩,⟨Z3152,(R (R Z7097 u34 34) u98 98),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4355,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5538,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u112 Z2487 112),(R (R Z6548 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3324,Z7369,Z3324,Z3324⟩⟩,⟨⟨(R Z1198 u85 85),Z4731,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z5746,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2784,(R (R (R Z6769 u34 34) u68 68) u98 98),Z2784,Z2784⟩,⟨Z3525,(R (R (R Z7524 u34 34) u82 82) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3813,(R (R Z7740 u34 34) u98 98),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5186,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R Z6088 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6996 u34 34) u70 70) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z638,Z4035,Z638,Z638⟩,⟨(R u96 Z1608 96),Z5432,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6364 u34 34) u82 82) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3184,Z7146,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4467,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5577,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6588,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3382,Z7394,Z3382,Z3382⟩⟩,⟨⟨(R u96 Z1242 96),Z4789,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z5816,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2822,(R (R (R Z6842 u34 34) u68 68) u98 98),Z2822,Z2822⟩,⟨Z3616,(R Z7545 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z3850,(R (R Z7757 u34 34) u98 98),(R (R Z401 u68 68) u70 70)⟩,⟨Z1502,Z5253,Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z6150,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3052,(R Z7014 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z697 u10 10),Z4167,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1649 96),Z5463,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6416,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3225,Z7306,Z3225,Z3225⟩⟩,⟨⟨(R u21 Z1056 21),Z4551,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1977,Z5648,Z1977,Z1977⟩,⟨(R Z2678 u115 115),Z6648,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3437,Z7442,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z4932,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2139,Z5861,Z2139,Z2139⟩,⟨Z2867,(R Z6893 u70 70),Z2867,Z2867⟩,⟨Z3670,(R (R Z7595 u34 34) u98 98),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3716,(R (R Z7696 u34 34) u98 98),(R u1 Z195 1)⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2211,(R Z6002 u68 68),Z2211,Z2211⟩,⟨Z2946,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3873,Z7788,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5321,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z6278,Z2333,Z2333⟩,⟨(R (R Z3126 u53 53) u57 57),Z7064,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z771,Z4271,Z771,Z771⟩,⟨(R (R Z1812 u97 97) u115 115),Z5505,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R (R Z6534 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7353 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1161 21),Z4675,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2017,Z5726,Z2017,Z2017⟩,⟨Z2769,Z6710,Z2769,Z2769⟩,⟨Z3496,Z7488,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3765,Z7725,(R Z272 u2 2)⟩,⟨(R u32 Z1420 32),Z5144,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2233,(R Z6058 u70 70),Z2233,Z2233⟩,⟨Z2992,(R Z6968 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z591 u10 10),Z3983,Z7829,(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),Z5412,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6324,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3156,Z7106,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4379,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1886,Z5547,Z1886,Z1886⟩,⟨(R u113 Z2515 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z7373,Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1210 32),Z4754,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z5751,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2795,(R (R (R Z6783 u34 34) u68 68) u98 98),Z2795,Z2795⟩,⟨Z3553,(R (R (R Z7528 u34 34) u82 82) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3822,(R (R Z7744 u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R u21 Z1474 21),Z5203,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2255 48),Z6112,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3029,(R (R (R Z7000 u34 34) u70 70) u98 98),Z3029,Z3029⟩⟩,⟨⟨Z654,Z4055,Z654,Z654⟩,⟨(R u32 Z1631 32),Z5441,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2389 112),(R Z6378 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3192,Z7150,Z3192,Z3192⟩⟩,⟨⟨Z999,Z4503,Z999,Z999⟩,⟨Z1934,Z5581,Z1934,Z1934⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3390,(R Z7403 u82 82),Z3390,Z3390⟩⟩,⟨⟨Z1254,Z4805,Z1254,Z1254⟩,⟨(R (R Z2108 u9 9) u57 57),Z5831,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2834 u115 115),(R (R (R Z6847 u34 34) u68 68) u98 98),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3620,(R Z7550 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z3855,(R (R Z7762 u34 34) u98 98),(R u74 (R u66 Z496 66) 74)⟩,⟨Z1511,Z5264,Z1511,Z1511⟩,⟨Z2311,Z6160,Z2311,Z2311⟩,⟨Z3075,(R Z7018 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R Z721 u70 70),Z4187,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1653 96),Z5480,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6432,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3234,(R Z7313 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4579,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1993,Z5662,Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6664,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3446,(R (R Z7446 u34 34) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u74 Z1336 74),Z5007,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2159 u10 10),Z5869,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2887,(R Z6900 u70 70),Z2887,Z2887⟩,⟨Z3675,Z7609,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3733,Z7706,(R u1 Z205 1)⟩,⟨Z1401,Z5110,Z1401,Z1401⟩,⟨Z2218,(R Z6018 u68 68),Z2218,Z2218⟩,⟨Z2965,(R Z6941 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z545,Z3877,Z7801,Z545⟩,⟨(R u96 Z1556 96),Z5336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6288,Z2339,Z2339⟩,⟨Z3132,Z7075,Z3132,Z3132⟩⟩,⟨⟨Z775,Z4307,Z775,Z775⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨(R u112 Z2478 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7357 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1180,Z4699,Z1180,Z1180⟩,⟨Z2021,Z5731,Z2021,Z2021⟩,⟨Z2775,(R (R Z6723 u68 68) u70 70),Z2775,Z2775⟩,⟨Z3503,(R Z7494 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z310,Z3773,Z7731,Z310⟩,⟨(R u32 Z1431 32),Z5152,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2237,Z2237⟩,⟨Z2996,(R Z6984 u70 70),Z2996,Z2996⟩⟩,⟨⟨Z620,Z4003,Z7847,Z620⟩,⟨(R u96 Z1600 96),Z5416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6340,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3165,(R (R Z7129 u34 34) u98 98),Z3165,Z3165⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4395,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1899,Z5560,Z1899,Z1899⟩,⟨(R u113 Z2553 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,Z7377,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1219 32),Z4762,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z5767,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z6808 u34 34) u68 68) u98 98),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3560,(R Z7534 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z360,Z3826,(R (R Z7748 u34 34) u98 98),Z360⟩,⟨(R u21 Z1481 21),Z5218,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2273 112),Z6128,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3038,(R Z7006 u70 70),Z3038,Z3038⟩⟩,⟨⟨(R Z668 u69 69),Z4111,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1638 32),Z5455,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),(R Z6390 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3205,Z7168,Z3205,Z3205⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z4519,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R Z1950 u34 34),Z5597,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2670,Z6612,Z2670,Z2670⟩,⟨Z3424,(R Z7410 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4865,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2115,Z5836,Z2115,Z2115⟩,⟨(R Z2839 u115 115),(R Z6867 u68 68),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3651,Z7580,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z3859,(R (R Z7766 u34 34) u98 98),(R u74 (R u66 Z500 66) 74)⟩,⟨(R Z1516 u85 85),Z5272,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2315,Z6168,Z2315,Z2315⟩,⟨Z3081,(R Z7025 u70 70),Z3081,Z3081⟩⟩,⟨⟨Z737,Z4207,Z737,Z737⟩,⟨(R u96 Z1657 96),Z5491,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6448,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3250,(R Z7319 u82 82),Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1101 21),Z4611,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2000,Z5704,Z2000,Z2000⟩,⟨(R Z2731 u85 85),Z6676,(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3454,(R (R Z7450 u34 34) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u74 Z1343 74),Z5062,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2168,Z5883,Z2168,Z2168⟩,⟨Z2892,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2892,Z2892⟩,⟨Z3683,Z7625,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3703,(R (R Z7689 u34 34) u98 98),Z158⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨Z2189,Z5951,Z2189,Z2189⟩,⟨(R u113 Z2930 113),(R Z6928 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R u66 Z505 66) 74),Z3864,Z7772,(R u74 (R u66 Z505 66) 74)⟩,⟨(R u32 Z1522 32),Z5298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2321,(R (R Z6255 u34 34) u98 98),Z2321,Z2321⟩,⟨Z3103,(R Z7032 u70 70),Z3103,Z3103⟩⟩,⟨⟨Z746,Z4227,Z746,Z746⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u48 Z2461 48),Z6512,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3260,(R (R Z7343 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4635,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2007,Z5712,Z2007,Z2007⟩,⟨Z2754,Z6688,Z2754,Z2754⟩,⟨Z3462,Z7456,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3758,Z7711,(R u21 (R u1 Z213 1) 21)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨Z2226,(R Z6032 u70 70),Z2226,Z2226⟩,⟨Z2984,(R (R Z6948 u70 70) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3882,Z7811,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),Z5373,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,Z6300,Z2344,Z2344⟩,⟨Z3141,(R Z7090 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4335,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1850,Z5531,Z1850,Z1850⟩,⟨(R u112 Z2483 112),(R (R Z6543 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3321,Z7362,Z3321,Z3321⟩⟩,⟨⟨(R Z1195 u85 85),Z4719,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,Z5743,Z2028,Z2028⟩,⟨Z2781,(R (R (R Z6738 u34 34) u68 68) u98 98),Z2781,Z2781⟩,⟨Z3521,(R Z7514 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3797,(R (R Z7737 u34 34) u98 98),(R Z326 u3 3)⟩,⟨(R u96 Z1446 96),Z5183,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R Z6076 u70 70),Z2242,Z2242⟩,⟨Z3006,(R (R (R Z6993 u34 34) u70 70) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z632,Z4023,Z632,Z632⟩,⟨(R u96 Z1605 96),Z5427,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z6352 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3180,(R (R Z7134 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4415,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5571,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3372,Z7390,Z3372,Z3372⟩⟩,⟨⟨(R u96 Z1236 96),Z4775,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z5809,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2816,(R (R (R Z6839 u34 34) u68 68) u98 98),Z2816,Z2816⟩,⟨Z3613,(R Z7542 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z379,Z3831,(R (R Z7753 u34 34) u98 98),Z379⟩,⟨(R u21 Z1486 21),Z5231,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2281 112),Z6142,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3049 u115 115),(R Z7011 u70 70),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z680,Z4147,Z680,Z680⟩,⟨(R u96 Z1646 96),Z5460,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R (R Z6410 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3211,Z7303,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4539,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5623,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R Z2675 u115 115),Z6636,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3432,Z7439,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z4912,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5858,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2864,(R Z6888 u70 70),Z2864,Z2864⟩,⟨Z3663,(R (R Z7592 u34 34) u98 98),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3708,(R (R Z7693 u34 34) u98 98),(R (R Z162 u2 2) u3 3)⟩,⟨Z1385,Z5085,Z1385,Z1385⟩,⟨Z2204,(R Z5988 u68 68),Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R (R Z6932 u70 70) u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z519,Z3870,Z7779,Z519⟩,⟨(R u32 Z1533 32),Z5306,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨Z3109,Z7057,Z3109,Z3109⟩⟩,⟨⟨Z765,Z4243,Z765,Z765⟩,⟨(R (R Z1789 u3 3) u51 51),Z5502,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),Z6528,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7350,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4659,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2014,Z5716,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),Z6700,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3491,Z7480,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z267,Z3762,Z7718,Z267⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2230,(R Z6044 u70 70),Z2230,Z2230⟩,⟨Z2988,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2988,Z2988⟩⟩,⟨⟨Z574,Z3886,Z7821,Z574⟩,⟨(R u32 Z1576 32),Z5400,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z6316,Z2348,Z2348⟩,⟨Z3153,Z7099,Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4363,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1869 u68 68),Z5540,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6550 u34 34) u98 98),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3325,Z7370,Z3325,Z3325⟩⟩,⟨⟨(R Z1200 u85 85),Z4733,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2039 48),Z5748,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2785,(R Z6770 u68 68),Z2785,Z2785⟩,⟨Z3536,(R (R (R Z7525 u34 34) u82 82) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3817,(R (R Z7741 u34 34) u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5189,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R Z6090 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z6997 u34 34) u70 70) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4039,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1627 32),Z5436,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),(R Z6366 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3189,Z7147,Z3189,Z3189⟩⟩,⟨⟨Z989,Z4471,Z989,Z989⟩,⟨Z1924,Z5578,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),Z6592,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3384,Z7395,Z3384,Z3384⟩⟩,⟨⟨(R u96 Z1244 96),Z4799,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5826,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2823,(R (R (R Z6843 u34 34) u68 68) u98 98),Z2823,Z2823⟩,⟨Z3617,(R Z7546 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z3852,(R (R Z7758 u34 34) u98 98),(R Z403 u70 70)⟩,⟨Z1504,Z5260,Z1504,Z1504⟩,⟨Z2295,Z6152,Z2295,Z2295⟩,⟨Z3054,(R Z7015 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z703 74),Z4171,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1650 96),Z5475,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6422,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3226,(R (R (R Z7310 u34 34) u82 82) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4559,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1987,Z5649,Z1987,Z1987⟩,⟨(R Z2679 u115 115),Z6652,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3439,Z7443,Z3439,Z3439⟩⟩,⟨⟨Z1307,Z4955,Z1307,Z1307⟩,⟨Z2142,Z5864,Z2142,Z2142⟩,⟨Z2869,(R Z6895 u70 70),Z2869,Z2869⟩,⟨Z3671,(R (R Z7596 u34 34) u98 98),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3719,Z7700,(R u1 Z199 1)⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨Z2212,(R Z6006 u68 68),Z2212,Z2212⟩,⟨Z2958,(R Z6937 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3874,Z7793,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5322,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,Z6280,Z2334,Z2334⟩,⟨(R (R Z3127 u53 53) u57 57),Z7066,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z772,Z4275,Z772,Z772⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5506,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6535 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7354 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1164 21),Z4687,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2018,Z5727,Z2018,Z2018⟩,⟨Z2771,Z6712,Z2771,Z2771⟩,⟨Z3498,(R (R (R Z7491 u34 34) u82 82) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z300,Z3767,Z7726,Z300⟩,⟨(R u32 Z1425 32),Z5145,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,(R Z6060 u70 70),Z2234,Z2234⟩,⟨Z2993,(R Z6969 u70 70),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z595 74),Z3991,Z7843,(R u74 Z595 74)⟩,⟨(R u32 Z1581 32),Z5413,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6328,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3157,Z7120,Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4383,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1894 u53 53),Z5548,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6560 u34 34) u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3331,Z7374,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1215 32),Z4757,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5757,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2796,(R Z6784 u68 68),Z2796,Z2796⟩,⟨Z3555,(R (R (R Z7529 u34 34) u82 82) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z353,Z3823,(R (R Z7745 u34 34) u98 98),Z353⟩,⟨(R u21 Z1475 21),Z5211,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2260 48),(R Z6116 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3031,(R Z7001 u70 70),Z3031,Z3031⟩⟩,⟨⟨Z660,Z4067,Z660,Z660⟩,⟨(R u32 Z1632 32),Z5448,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R Z6380 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3193,Z7151,Z3193,Z3193⟩⟩,⟨⟨Z1005,Z4507,Z1005,Z1005⟩,⟨Z1944,Z5582,Z1944,Z1944⟩,⟨Z2667,Z6604,Z2667,Z2667⟩,⟨Z3394,(R Z7404 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z1255,Z4848,Z1255,Z1255⟩,⟨(R (R Z2109 u9 9) u57 57),Z5832,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2835 u115 115),(R Z6852 u68 68),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3644,(R Z7551 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3856,(R (R Z7763 u34 34) u98 98),(R u74 Z497 74)⟩,⟨(R Z1513 u85 85),Z5265,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2312,Z6162,Z2312,Z2312⟩,⟨Z3077,(R Z7019 u70 70),Z3077,Z3077⟩⟩,⟨⟨Z724,Z4195,Z724,Z724⟩,⟨(R u96 Z1654 96),Z5484,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6436,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3235,(R Z7316 u82 82),Z3235,Z3235⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4587,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1997,Z5671,Z1997,Z1997⟩,⟨(R u113 Z2718 113),Z6668,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3447,(R (R Z7447 u34 34) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z1337,Z5012,Z1337,Z1337⟩,⟨(R (R Z2162 u10 10) u34 34),Z5870,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2888,(R Z6917 u70 70),Z2888,Z2888⟩,⟨Z3679,Z7610,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3735,Z7707,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨Z2219,(R Z6020 u68 68),Z2219,Z2219⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6943 u70 70),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z3878,Z7806,Z548⟩,⟨(R u96 Z1557 96),Z5337,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6290,Z2340,Z2340⟩,⟨Z3133,Z7078,Z3133,Z3133⟩⟩,⟨⟨Z777,Z4311,Z777,Z777⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R (R Z6539 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3317,(R (R Z7358 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z1181,Z4703,Z1181,Z1181⟩,⟨Z2022,Z5733,Z2022,Z2022⟩,⟨Z2776,(R (R Z6724 u68 68) u70 70),Z2776,Z2776⟩,⟨Z3505,(R Z7496 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z320,Z3774,(R (R Z7733 u34 34) u98 98),Z320⟩,⟨(R u32 Z1432 32),Z5160,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2238,Z2238⟩,⟨Z2997,(R Z6985 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z621,Z4007,Z7848,Z621⟩,⟨(R u96 Z1601 96),Z5417,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6344,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3166,(R (R Z7130 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4399,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1900,Z5561,Z1900,Z1900⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R Z6568 u34 34) u98 98),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3339,Z7380,Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1221 32),Z4763,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z5784,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R (R Z6829 u34 34) u68 68) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3561,(R Z7535 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z366,Z3827,(R (R Z7749 u34 34) u98 98),Z366⟩,⟨Z1482,Z5220,Z1482,Z1482⟩,⟨(R u112 Z2274 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3041,(R Z7007 u70 70),Z3041,Z3041⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4119,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5456,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R Z6392 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3206,Z7169,Z3206,Z3206⟩⟩,⟨⟨(R Z1037 u82 82),Z4523,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1953,Z5603,Z1953,Z1953⟩,⟨Z2671,Z6616,Z2671,Z2671⟩,⟨Z3425,(R (R Z7413 u34 34) u98 98),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4900,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2121,Z5837,Z2121,Z2121⟩,⟨Z2840,(R Z6868 u68 68),Z2840,Z2840⟩,⟨Z3653,(R (R Z7588 u34 34) u98 98),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3860,(R (R Z7767 u34 34) u98 98),(R u74 Z501 74)⟩,⟨(R Z1517 u85 85),Z5274,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2316,Z6236,Z2316,Z2316⟩,⟨Z3092,(R Z7027 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z738,Z4211,Z738,Z738⟩,⟨(R u96 Z1658 96),Z5492,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R Z6494 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3252,(R (R Z7322 u34 34) u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1102 21),Z4615,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2002,Z5705,Z2002,Z2002⟩,⟨Z2734,Z6680,Z2734,Z2734⟩,⟨Z3455,(R (R Z7451 u34 34) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R Z1355 u82 82),Z5064,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u74 Z2169 74),(R (R Z5915 u34 34) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2921 113),(R Z6923 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3684,Z7630,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3704,(R (R Z7690 u34 34) u98 98),Z159⟩,⟨Z1380,Z5073,Z1380,Z1380⟩,⟨Z2192,(R (R Z5956 u68 68) u70 70),Z2192,Z2192⟩,⟨(R u113 Z2933 113),(R Z6929 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3866,Z7774,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5303,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨Z3104,(R Z7035 u70 70),Z3104,Z3104⟩⟩,⟨⟨Z749,Z4231,Z749,Z749⟩,⟨Z1770,Z5498,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6516,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3261,Z7345,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4639,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z2009,Z5713,Z2009,Z2009⟩,⟨(R (R Z2755 u50 50) u53 53),Z6692,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3465,Z7460,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3759,Z7712,Z261⟩,⟨Z1408,Z5138,Z1408,Z1408⟩,⟨Z2227,(R Z6038 u70 70),Z2227,Z2227⟩,⟨Z2985,(R (R (R (R Z6949 u34 34) u70 70) u82 82) u98 98),Z2985,Z2985⟩⟩,⟨⟨(R Z563 u67 67),Z3883,Z7815,(R Z563 u67 67)⟩,⟨(R u32 Z1573 32),Z5379,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z6308,Z2345,Z2345⟩,⟨Z3150,(R Z7093 u82 82),Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4339,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,Z5534,Z1852,Z1852⟩,⟨(R u112 Z2484 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3322,Z7364,Z3322,Z3322⟩⟩,⟨⟨(R Z1196 u85 85),Z4723,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2782,(R Z6740 u68 68),Z2782,Z2782⟩,⟨Z3522,(R (R (R Z7522 u34 34) u82 82) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z336,Z3800,(R (R Z7738 u34 34) u98 98),Z336⟩,⟨(R u96 Z1450 96),Z5184,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z6080 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3009,(R (R (R Z6994 u34 34) u70 70) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z633,Z4027,Z633,Z633⟩,⟨(R u96 Z1606 96),Z5429,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R Z6360 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3181,(R (R Z7135 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4419,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5574,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2648,Z6582,Z2648,Z2648⟩,⟨Z3375,Z7391,Z3375,Z3375⟩⟩,⟨⟨(R u96 Z1238 96),Z4779,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z5813,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2817,(R (R (R Z6840 u34 34) u68 68) u98 98),Z2817,Z2817⟩,⟨Z3614,(R Z7543 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z389,Z3832,(R (R Z7754 u34 34) u98 98),Z389⟩,⟨Z1498,Z5242,Z1498,Z1498⟩,⟨(R u112 Z2285 112),Z6144,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3050 u115 115),(R Z7012 u70 70),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z694 u10 10),Z4155,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z5461,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R (R Z6412 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3222,Z7304,Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1044 21),Z4543,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5638,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R Z2676 u115 115),Z6640,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3433,Z7440,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z4916,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5859,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2865,(R Z6890 u70 70),Z2865,Z2865⟩,⟨Z3665,(R (R Z7593 u34 34) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3710,(R (R Z7694 u34 34) u98 98),(R (R Z163 u2 2) u3 3)⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨Z2205,(R (R (R Z5990 u34 34) u68 68) u98 98),Z2205,Z2205⟩,⟨(R u113 Z2939 113),(R Z6933 u70 70),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z522,Z3871,Z7780,Z522⟩,⟨(R u32 Z1534 32),Z5308,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,Z6274,Z2330,Z2330⟩,⟨Z3115,(R (R Z7058 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z767,Z4247,Z767,Z767⟩,⟨(R (R Z1791 u3 3) u51 51),Z5503,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),Z6532,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7351,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1148,Z4663,Z1148,Z1148⟩,⟨Z2015,Z5720,Z2015,Z2015⟩,⟨Z2763,Z6704,Z2763,Z2763⟩,⟨Z3493,Z7481,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3763,Z7723,(R Z269 u2 2)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨Z2231,(R (R Z6048 u70 70) u82 82),Z2231,Z2231⟩,⟨Z2989,(R Z6962 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R Z588 u10 10),Z3975,Z7822,(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),Z5407,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z6318,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3154,Z7103,Z3154,Z3154⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4367,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5541,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u113 Z2507 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,Z7371,Z3326,Z3326⟩⟩,⟨⟨(R u32 Z1203 32),Z4742,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5749,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2786,(R Z6777 u68 68),Z2786,Z2786⟩,⟨Z3540,(R (R (R Z7526 u34 34) u82 82) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3820,(R (R Z7742 u34 34) u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5193,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R Z6092 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6998 u34 34) u70 70) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4043,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1628 32),Z5439,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z6368 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3190,Z7148,Z3190,Z3190⟩⟩,⟨⟨Z992,Z4483,Z992,Z992⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨(R (R Z2652 u50 50) u51 51),Z6596,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3385,Z7397,Z3385,Z3385⟩⟩,⟨⟨(R u96 Z1245 96),Z4802,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨Z2828,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2828,Z2828⟩,⟨Z3618,(R Z7547 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z3853,(R (R Z7759 u34 34) u98 98),(R Z404 u68 68)⟩,⟨Z1505,Z5262,Z1505,Z1505⟩,⟨Z2305,Z6156,Z2305,Z2305⟩,⟨Z3055,(R Z7016 u70 70),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z704 74),Z4175,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1651 96),Z5476,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6424,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3228,(R Z7311 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4563,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1989,Z5658,Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z6656,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3443,(R (R Z7444 u34 34) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z1316,Z4957,Z1316,Z1316⟩,⟨(R Z2157 u34 34),Z5865,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2870,(R Z6896 u70 70),Z2870,Z2870⟩,⟨Z3672,Z7604,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3721,Z7702,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1397,Z5104,Z1397,Z1397⟩,⟨Z2215,(R Z6008 u68 68),Z2215,Z2215⟩,⟨Z2959,(R Z6938 u70 70),Z2959,Z2959⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3875,Z7795,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5324,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,Z6282,Z2336,Z2336⟩,⟨(R (R Z3130 u53 53) u57 57),Z7069,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z773,Z4299,Z773,Z773⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5507,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z6536 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7355 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1167,Z4691,Z1167,Z1167⟩,⟨Z2019,Z5728,Z2019,Z2019⟩,⟨Z2772,(R (R Z6715 u68 68) u70 70),Z2772,Z2772⟩,⟨Z3500,(R Z7492 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z308,Z3769,Z7727,Z308⟩,⟨(R u32 Z1426 32),Z5146,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2235,Z2235⟩,⟨Z2994,(R (R (R Z6982 u34 34) u70 70) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R Z616 u68 68),Z3995,Z7844,(R Z616 u68 68)⟩,⟨(R u32 Z1582 32),Z5414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6332,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3158,Z7122,Z3158,Z3158⟩⟩,⟨⟨Z936,Z4387,Z936,Z936⟩,⟨(R Z1896 u53 53),Z5550,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u113 Z2549 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,Z7375,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1216 32),Z4758,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z5758,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2797,(R Z6786 u68 68),Z2797,Z2797⟩,⟨Z3557,(R (R (R Z7530 u34 34) u82 82) u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z354,Z3824,(R (R Z7746 u34 34) u98 98),Z354⟩,⟨Z1476,Z5213,Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z6118,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3032,(R Z7004 u70 70),Z3032,Z3032⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4079,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z5453,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R Z6384 u82 82),Z2401,Z2401⟩,⟨Z3201,Z7159,Z3201,Z3201⟩⟩,⟨⟨Z1022,Z4511,Z1022,Z1022⟩,⟨(R Z1945 u34 34),Z5585,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2668,Z6608,Z2668,Z2668⟩,⟨Z3395,(R Z7406 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z4854,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,Z5833,Z2110,Z2110⟩,⟨(R Z2836 u115 115),(R Z6857 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3645,(R Z7555 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3857,(R (R Z7764 u34 34) u98 98),(R u74 Z498 74)⟩,⟨(R Z1514 u85 85),Z5266,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2313,Z6164,Z2313,Z2313⟩,⟨Z3078,(R Z7021 u70 70),Z3078,Z3078⟩⟩,⟨⟨Z735,Z4199,Z735,Z735⟩,⟨(R u96 Z1655 96),Z5486,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6444,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3236,(R Z7317 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z1095,Z4603,Z1095,Z1095⟩,⟨Z1998,Z5679,Z1998,Z1998⟩,⟨(R u113 Z2719 113),Z6670,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3451,(R (R Z7448 u34 34) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u74 Z1339 74),Z5053,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2165,Z5871,Z2165,Z2165⟩,⟨Z2890,(R (R Z6918 u70 70) u82 82),Z2890,Z2890⟩,⟨Z3680,Z7611,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3737,Z7708,(R u1 Z207 1)⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨Z2223,(R Z6022 u68 68),Z2223,Z2223⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6944 u70 70),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z3879,Z7808,Z557⟩,⟨(R u96 Z1558 96),Z5349,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6292,Z2341,Z2341⟩,⟨Z3134,Z7079,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4315,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨(R u112 Z2480 112),(R (R Z6540 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3318,(R (R Z7359 u34 34) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z1191,Z4707,Z1191,Z1191⟩,⟨Z2024,Z5737,Z2024,Z2024⟩,⟨Z2777,(R (R Z6726 u68 68) u70 70),Z2777,Z2777⟩,⟨Z3506,(R Z7499 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3793,(R (R Z7734 u34 34) u98 98),(R Z321 u3 3)⟩,⟨(R u96 Z1440 96),Z5167,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,(R Z6066 u70 70),Z2239,Z2239⟩,⟨Z2998,(R Z6987 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z622,Z4011,Z7850,Z622⟩,⟨(R u96 Z1602 96),Z5420,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z6346,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3167,(R (R Z7131 u34 34) u98 98),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4403,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1905,Z5563,Z1905,Z1905⟩,⟨Z2628,Z6572,Z2628,Z2628⟩,⟨Z3341,Z7386,Z3341,Z3341⟩⟩,⟨⟨(R u96 Z1229 96),Z4765,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z5785,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6831 u68 68),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3564,(R Z7538 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z372,Z3828,(R (R Z7750 u34 34) u98 98),Z372⟩,⟨(R u21 Z1483 21),Z5221,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3044,(R Z7008 u70 70),Z3044,Z3044⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4123,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z5457,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R Z6396 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3207,Z7171,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z4527,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z1958,Z5605,Z1958,Z1958⟩,⟨Z2672,Z6620,Z2672,Z2672⟩,⟨Z3427,Z7421,Z3427,Z3427⟩⟩,⟨⟨Z1281,Z4903,Z1281,Z1281⟩,⟨(R Z2130 u97 97),Z5849,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2841,(R Z6885 u70 70),Z2841,Z2841⟩,⟨Z3654,(R (R Z7589 u34 34) u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z3861,(R (R Z7768 u34 34) u98 98),(R u74 (R u66 Z502 66) 74)⟩,⟨(R Z1518 u85 85),Z5280,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2317,(R Z6240 u82 82),Z2317,Z2317⟩,⟨Z3093,(R Z7029 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z739,Z4215,Z739,Z739⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2437 112),(R (R Z6496 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3255,Z7326,Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1105 21),Z4619,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2003,Z5706,Z2003,Z2003⟩,⟨Z2748,Z6682,Z2748,Z2748⟩,⟨Z3456,(R (R Z7452 u34 34) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z1360,Z5065,Z1360,Z1360⟩,⟨(R u74 Z2172 74),Z5930,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2924 113),(R Z6924 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3686,Z7631,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34419 ok34419)
