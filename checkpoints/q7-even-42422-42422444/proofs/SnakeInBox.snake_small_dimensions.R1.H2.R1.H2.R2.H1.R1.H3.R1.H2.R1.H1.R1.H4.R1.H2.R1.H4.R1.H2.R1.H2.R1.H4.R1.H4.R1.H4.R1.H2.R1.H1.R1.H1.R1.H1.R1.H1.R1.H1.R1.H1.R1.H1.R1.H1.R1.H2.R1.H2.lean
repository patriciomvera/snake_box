import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30691 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3162467) (lf 286731) (lf 286731)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 88520216166414) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 8781559984283183562766) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43432789811215) (lf 981891931620196380) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548349) (lf 954876382243569708) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 17248911468) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578660539) (lf 130852219371546) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1269787) (lf 8855355968876922372112) (lf 1269787) (lf 1269787)) (node (lf 9445588753034933305504) (lf 9298077847537477845046) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 1157562559563251828) (lf 1777873) (lf 1777873)) (node (lf 3227907) (lf 130849266352164) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 6862945485923151052828) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 963886882314960974) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 909804095509135372) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195187) (lf 108856349327410) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 92918464454789) (lf 92918464454789)) (node (lf 16376103093) (lf 963886879093735454) (lf 16376103093) (lf 16376103093)) (node (lf 52232641470535) (lf 1062938032812687382) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775538359) (lf 1098960780235407382) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 44533509398537) (lf 918841538447507508) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058205) (lf 9297996778346138517550) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 135247849472033) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419772) (lf 1125984577425801242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120409073885339) (lf 9297870665461944008728) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468216364308684866) (lf 8043708259921224646714) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1908841) (lf 74772293910536) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 15972810802) (lf 3211535) (lf 3211535))) (node (node (lf 10920940896786848227336) (lf 954862087518453788) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 130306960629901) (lf 9298140915524447191126) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438094895) (lf 1044912086343630860) (lf 69826438094895) (lf 69826438094895)) (node (lf 3440961) (lf 1062960569982206002) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (node (lf 3825655861) (lf 9297996775047603634216) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962077846) (lf 17247387684) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 66528306077753) (lf 82468875419670) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 151736094523416) (lf 981897981551394894) (lf 151736094523416) (lf 151736094523416)) (node (lf 12819325111) (lf 6863008549512073887796) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 1157552660871446598) (lf 8523604055) (lf 8523604055)) (node (lf 69827243729007) (lf 16375513124) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 121506572230797) (lf 9371765728147973521432) (lf 121506572230797) (lf 121506572230797)) (node (lf 99135754527527676485877768) (lf 9372062984415078187066) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 135249057988616) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424537) (lf 129755660517446) (lf 3424537) (lf 3424537))) (node (node (lf 130304812884109) (lf 9371783744745506291740) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 725162012505718792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 78070828793870) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342663) (lf 1108019656671526962) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 9297942734051098345516) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1318980) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 84666959036442) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488019) (lf 5829873768000938803216) (lf 100615985488019) (lf 100615985488019)) (node (lf 96718788214909369626001440) (lf 1080980470881976372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 135250735710290) (lf 778333) (lf 778333)) (node (lf 9445881521099733975230) (lf 134148203773988) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421577519247) (lf 6198817663272125448220) (lf 87421577519247) (lf 87421577519247)) (node (lf 58829979623499) (lf 963886882180743244) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792478797) (lf 1062924286098554888) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195173) (lf 16509747282) (lf 3195173) (lf 3195173))) (node (node (lf 3288719405) (lf 6862945487022662680606) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 88520081686540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 909805195020877838) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342675) (lf 1126008766681727046) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 1378133375302656034) (lf 954865386187603998) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1522266157846519874) (lf 1098966829294845966) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9298262528114529304756) (lf 1107963581578231822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9961593105864873598986) (lf 918841536971112478) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107771) (lf 981901278542774316) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 17248977012) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663316666) (lf 84666959151130) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 32437539397643) (lf 1144030863249358864) (lf 32437539397643) (lf 32437539397643)) (node (lf 614467) (lf 1135023666544738358) (lf 614467) (lf 614467)) (node (lf 1712289) (lf 78074452492296) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 1071984262045827108) (lf 3318163) (lf 3318163))) (node (node (lf 1315075283132653602) (lf 6862963500321660567580) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 44535388872717) (lf 9298140911126400680014) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366828) (lf 9395650572) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3359031) (lf 130849266237490) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680279) (lf 8043744273325080887326) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 1125988427595989014) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 108861718052886) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907429036952849072136) (lf 981886979388497978) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 8855337970971087274030) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 141300800766020) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 8560199061995336056858) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 837756402579759250) (lf 7527046284777389129752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 113263121064130) (lf 981901279482298426) (lf 113263121064130) (lf 113263121064130)) (node (lf 66527500509225) (lf 1098953083654012936) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 13288128580) (lf 3490065) (lf 3490065))) (node (node (lf 12416524425) (lf 7527091322972686172188) (lf 12416524425) (lf 12416524425)) (node (lf 8707854109071898132620) (lf 9298239996915272777818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735759) (lf 76971317428236) (lf 140203907735759) (lf 140203907735759)) (node (lf 3547567) (lf 1126010965704917042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42332338626571) (lf 3187075) (lf 42332338626571) (lf 42332338626571)) (node (lf 3825639465) (lf 954875282463490088) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 141302814277668) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 1098960780235522070) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 136353670520952) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 7379535397975390371892) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1157562556476244038) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634747998) (lf 108856349179940) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282853224588) (lf 8043618169236979400728) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128107668906183) (lf 8855365006862502707272) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992018976014504) (lf 74772294025224) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277083) (lf 137452242026566) (lf 3277083) (lf 3277083))) (node (node (lf 129754989961356) (lf 7896125283639350624284) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912858267791) (lf 17248092168) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107185) (lf 9530015758) (lf 132507192107185) (lf 132507192107185)) (node (lf 3244363) (lf 127550328815684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 33539064487963) (lf 9297969755648862617644) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 13288611910) (lf 16711884953) (lf 16711884953)) (node (lf 68727732002875) (lf 1062934181702828058) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 963870386017198226) (lf 8043483056850111528976) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564833) (lf 8043744285419708792884) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1157560359734657128) (lf 761937) (lf 761937)) (node (lf 1056895) (lf 1062958370958917668) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 6715326497336932417564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 50033081278475) (lf 1135023668021133388) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 8781695088973470040072) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424553) (lf 135255500439656) (lf 3424553) (lf 3424553))) (node (node (lf 7583703085) (lf 8043555122140730982430) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 1157552656979132428) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028083) (lf 1071934784022134798) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539287) (lf 9224471024023693590598) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 3557187621) (lf 9150422816960100646942) (lf 3557187621) (lf 3557187621)) (node (lf 134155184308437) (lf 10805755926) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827109511223) (lf 10066624534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113811198828687) (lf 981871586225709086) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 9298140892434703007788) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253801626) (lf 16778535034) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 68727732084845) (lf 1062934181702942746) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50029859659787) (lf 7526974227183351070744) (lf 50029859659787) (lf 50029859659787)) (node (lf 1459208065542299714) (lf 954873084648161338) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1990885) (lf 8559964864919107715080) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 1126029657402867748) (lf 3482023) (lf 3482023))) (node (node (lf 12215238824) (lf 9297933718055750565916) (lf 12215238824) (lf 12215238824)) (node (lf 100344827939107644646129676) (lf 1117010369560117334) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 9395912716) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 909835981346619442) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900803498022609028) (lf 3342709) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11437512784544570728470) (lf 9371927861033094037534) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804250415303) (lf 88521021358106) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822262) (lf 129752439291926) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 114908697043081) (lf 116561655914568) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341807) (lf 9298077843139431333934) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 141303619682372) (lf 16980353229) (lf 16980353229)) (node (lf 139105067180221) (lf 409636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981886983952621714) (lf 6862999526919656341528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 44535120453701) (lf 9298122885732774887482) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598065704) (lf 9127362568) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293461) (lf 15838576708) (lf 3293461) (lf 3293461))) (node (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 9372063014101892137072) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084813006) (lf 675618012786769934) (lf 139654084813006) (lf 139654084813006)) (node (lf 3260741) (lf 134148203888690) (lf 3260741) (lf 3260741)))) (node (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 981901278274338856) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 135247849357345) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 9002902903167637831702) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447049751) (lf 1080981565829988387) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 954873084245508148) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1157552661139882058) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711701987074490430) (lf 129749620244516) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882915351) (lf 954875281389748248) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107668906121) (lf 1117009269243183176) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255283307) (lf 1098953083654127624) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 130855440597066) (lf 3391773) (lf 3391773))) (node (node (lf 11142328850567662002190) (lf 981901277469032476) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 113813078204559) (lf 1098966828892192776) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107209818288) (lf 127552879132686) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3490125) (lf 135247849734212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 918820095555379332) (lf 116561320017944) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 67623924949019) (lf 9371783753541599313964) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195851) (lf 13557047370) (lf 67626341195851) (lf 67626341195851)) (node (lf 67627146502203) (lf 1125984577425539098) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1677910025) (lf 8043492064049366286352) (lf 1677910025) (lf 1677910025)) (node (lf 1548449) (lf 9372026952319524274228) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 1157559260491448428) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 111056177938468) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 8855419052257054507084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845393964) (lf 639588118403596300) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325))) (node (node (lf 11879702697) (lf 6715425577628246376478) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 88520215789582) (lf 5436416017) (lf 5436416017)) (node (lf 134706483601589) (lf 891790796243107854) (lf 134706483601589) (lf 134706483601589)) (node (lf 3318163) (lf 9003083075740035301450) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1188989885655154697) (lf 3244399) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12617973941) (lf 8043681222930297585694) (lf 12617973941) (lf 12617973941)) (node (lf 134155184308437) (lf 1157533965952270358) (lf 134155184308437) (lf 134155184308437)) (node (lf 1684412239320891446) (lf 82468875304982) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927837191354318991) (lf 1144006672784883747) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 7379508373079091216430) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 17247535154) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019261) (lf 909811792090791962) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10404369013426501148682) (lf 6862900447727854010392) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1630279) (lf 954875283671449658) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9127100424) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 13556596786) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 8043564128240474112028) (lf 1384489) (lf 1384489)) (node (lf 130306960629963) (lf 1144034166347645018) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574767) (lf 134149814779916) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522875) (lf 1098987168514752562) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (node (lf 16577454263) (lf 954862088323760168) (lf 16577454263) (lf 16577454263)) (node (lf 122609976533143) (lf 1318948) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 137449020801046) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 1080976068271767587) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 1135023666007867438) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 909835985037639750) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345000124) (lf 671780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6241361947) (lf 9297969744653746339864) (lf 6241361947) (lf 6241361947)) (node (lf 57729259986953) (lf 9298140900131284402234) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 127552476479496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293463) (lf 16778215492) (lf 3293463) (lf 3293463))) (node (node (lf 59926403915789) (lf 8043618171436002656284) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 111061479989322) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 9529753614) (lf 1974385) (lf 1974385)) (node (lf 3211591) (lf 1108013059601662002) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9887797121270329483274) (lf 3506557) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416639129) (lf 9298140890235679752232) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 409633) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360888) (lf 9076707893861119770646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421443301523) (lf 1144034165206794330) (lf 87421443301523) (lf 87421443301523)) (node (lf 516145) (lf 9371864822732938641460) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 1157562556744679498) (lf 14967038111) (lf 14967038111)) (node (lf 140204578824383) (lf 5503483940) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664234464075638292494) (lf 963886878691082264) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1044953874766045320) (lf 9298276015816687157320) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8255266891) (lf 1062924286098440200) (lf 8255266891) (lf 8255266891)) (node (lf 3408159) (lf 15570108498) (lf 3408159) (lf 3408159))) (node (node (lf 12819226767) (lf 8855419025868775440412) (lf 12819226767) (lf 12819226767)) (node (lf 131406606491847) (lf 88520081571852) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846332147) (lf 135249460641806) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 1099008059235991620) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 138001528610971) (lf 8855355984270085161004) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 2105426) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067229403) (lf 111061009776666) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 828750302635278472) (lf 8043618164838932889616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105529) (lf 8043618185729653817398) (lf 2105529) (lf 2105529)) (node (lf 1810649) (lf 1157560360137310318) (lf 1810649) (lf 1810649)) (node (lf 3162371) (lf 1107996566926999588) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 8855148809891132719132) (lf 270353) (lf 270353)) (node (lf 981897982156300482) (lf 9372026965513663807564) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139104396091597) (lf 8559982881516640485388) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 137454926381166) (lf 3457327) (lf 3457327))) (node (node (lf 11879686289) (lf 7896017198347805163550) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 88520216051726) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 9002902898769591320590) (lf 136905641074869) (lf 136905641074869)) (node (lf 3473761) (lf 1108013059601662034) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 141841429446666) (lf 3195235) (lf 141841429446666) (lf 141841429446666)) (node (lf 32439284441139) (lf 7379535385880762466334) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 1062927584633036814) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 9224281842053018107918) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43433863553039) (lf 837756396606275614) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 8855364991469339918380) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 15973228654) (lf 121510733373595) (lf 121510733373595)) (node (lf 138005018534075) (lf 134150754304026) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 17044376608779) (lf 9298077826646756917264) (lf 17044376608779) (lf 17044376608779)) (node (lf 1597507) (lf 954876382914658358) (lf 1597507) (lf 1597507)) (node (lf 2105561) (lf 1126035157578367094) (lf 2105561) (lf 2105561)) (node (lf 3252619) (lf 134148203888676) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 7379454319987958022172) (lf 303139) (lf 303139)) (node (lf 59928551710789) (lf 1080980472626806862) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 76971317166092) (lf 130307497500845) (lf 130307497500845)) (node (lf 3277107) (lf 111055641018418) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 134153036562613) (lf 981901277603250206) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003847) (lf 1071945232067444758) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 1125982378402283542) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 82208726765350394861289480) (lf 116561320247348) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091061) (lf 9371783754641110941742) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 141304022384690) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658288700) (lf 7453376403172240179226) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407194820755) (lf 954855490180153368) (lf 120407194820755) (lf 120407194820755)) (node (lf 1468220762355195970) (lf 9298086856935755857978) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66528037642313) (lf 1044909887320260616) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244303) (lf 16375513138) (lf 3244303) (lf 3244303))) (node (node (lf 89464347826477860678565896) (lf 8043591149838238384156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062970472298815690) (lf 9371927891819419615318) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584177088541573198) (lf 1062926485121548300) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3473729) (lf 1071967769371164722) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033385995) (lf 3473785) (lf 5033385995) (lf 5033385995)) (node (lf 3825655849) (lf 9371783751342576058408) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568621101206) (lf 10805084196) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 113643749955258445950812216) (lf 1044917583901769750) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18522275864) (lf 1135020368882270286) (lf 18522275864) (lf 18522275864)) (node (lf 12819325103) (lf 7379517383576880857140) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1062958374515998790) (lf 6376054815) (lf 6376054815)) (node (lf 69827243663455) (lf 16509747236) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 121508719730843) (lf 7379535382582227583000) (lf 121508719730843) (lf 121508719730843)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 137448081276936) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490073) (lf 130855172161606) (lf 3490073) (lf 3490073))) (node (node (lf 103365905588364) (lf 7527172387765978988572) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300615) (lf 88519813136392) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279994892218925104) (lf 1044913185855143950) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457353) (lf 108857154650180) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1056836) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979499) (lf 909811792090529818) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 118209782210711) (lf 6862891436130552741904) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 1117009267901005876) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 141303753916498) (lf 778329) (lf 778329)) (node (lf 9445881521099197104318) (lf 135247849619492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031895) (lf 6346391615862070296604) (lf 105014032031895) (lf 105014032031895)) (node (lf 50032947060747) (lf 981901280690257996) (lf 50032947060747) (lf 50032947060747)) (node (lf 68726792478765) (lf 1071931485487513608) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260709) (lf 16778215506) (lf 3260709) (lf 3260709))) (node (node (lf 3288719377) (lf 8043537107742221467678) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 88520081833996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 204517485248629) (lf 78070828908558) (lf 204517485248629) (lf 204517485248629)) (node (lf 3359063) (lf 9003056051943247773766) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13020315780) (lf 3342691) (lf 13020315780) (lf 13020315780)) (node (lf 1378133375436873762) (lf 7896044219945569435678) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 185823237136450) (lf 1107974028549603342) (lf 185823237136450) (lf 185823237136450)) (node (lf 9298276040562678857908) (lf 1125977980356149262) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96217938927759) (lf 927848736225869854) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074925) (lf 1080980470345105452) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356763) (lf 16510099574) (lf 138003676356763) (lf 138003676356763)) (node (lf 1135045111048782010) (lf 891797393312727066) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 50029725442059) (lf 5829873772398985314328) (lf 50029725442059) (lf 50029725442059)) (node (lf 680003) (lf 1144030865799495734) (lf 680003) (lf 680003)) (node (lf 9445732885817342951584) (lf 8707502788712033533960) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326211) (lf 1099005860212703268) (lf 3326211) (lf 3326211))) (node (node (lf 1315079681179164706) (lf 7527046286976412385308) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 51132458639373) (lf 9371927887421373104206) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994217999302828) (lf 9395798028) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424567) (lf 134148203774002) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261177481) (lf 3178869) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 8855419026968287068190) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 88521021095962) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 111060741341206) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82209907429036952849055752) (lf 981891933633462330) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9298010295745849426076) (lf 9371846805035894243374) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832804045) (lf 141302814277700) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245789) (lf 9002920919765170602010) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 981871590655615122) (lf 954857689203441688) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 117661167575234) (lf 1135023666813173818) (lf 117661167575234) (lf 117661167575234)) (node (lf 1621361844068098120) (lf 1107960283042971656) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522833) (lf 13556596804) (lf 3522833) (lf 3522833))) (node (node (lf 15637881001) (lf 954863187030097948) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464460) (lf 9298276025712291807322) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735727) (lf 8560199054298754662412) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178821) (lf 127550328815666) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825639449) (lf 8855355982071061905448) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 141303082745892) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554777) (lf 1107967979624480790) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30238650343447) (lf 138552693776508) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 7896044232040197341236) (lf 12819292319) (lf 12819292319)) (node (lf 105785658223678075989245982) (lf 111061479604298) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 115457138711704186634747966) (lf 111055640870948) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 9371783742546483036184) (lf 1302559) (lf 1302559)) (node (lf 119310502125705) (lf 9371873840927309676616) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117020815994978472) (lf 1044909887320375304) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293467) (lf 13556662346) (lf 3293467) (lf 3293467))) (node (node (lf 1062952877965025420) (lf 8043699236229295472668) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967695) (lf 88519813398536) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 108861181181966) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293515) (lf 129749620506692) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552835717) (lf 900827137522073616) (lf 112711552835717) (lf 112711552835717)) (node (lf 67624059232283) (lf 954863188103839788) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 17248600134) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 1071941381091786778) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 6346391609265000529936) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 9150566944242804670516) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 1126027460996972648) (lf 1056857) (lf 1056857)) (node (lf 1056893) (lf 1071965570347876388) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 6862900449926877265948) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829174300683) (lf 1144030867275890764) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722466349) (lf 9003083039456151584776) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506473) (lf 137454523727976) (lf 3506473) (lf 3506473))) (node (node (lf 3288670225) (lf 6862972508620426952734) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1157554856002420748) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 1098956382189010958) (lf 136905641320661) (lf 136905641320661)) (node (lf 3359067) (lf 1071967769371230282) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 9297996769550045495326) (lf 64324987412517) (lf 64324987412517)) (node (lf 14765719765) (lf 17248206870) (lf 14765719765) (lf 14765719765)) (node (lf 66528440148023) (lf 82466727821334) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95668115996815) (lf 981891931754414110) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107757) (lf 9371927868729675431980) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051418) (lf 16778272890) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 68727732084829) (lf 1098962979258777626) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 50031738740763) (lf 954848893110288408) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459208065542299714) (lf 8043681238323460374586) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1876163) (lf 84671522357256) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 1126030756914511908) (lf 3514795) (lf 3514795))) (node (node (lf 1425576) (lf 6715398554930970476572) (lf 1425576) (lf 1425576)) (node (lf 100344827939109294114897932) (lf 1135024768069632086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574827) (lf 127552744914956) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 1044943972181000242) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900812294115631236) (lf 3211639) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639127) (lf 7527055300772736909352) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 1157536165243994138) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028513516011702) (lf 130851950936086) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674566190327676371080) (lf 1080973874818842696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228341791) (lf 963886880167477294) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 141303753916484) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527069) (lf 557092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 7379508360984463310872) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 9371909862027747311674) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 108860778528776) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 15972810820) (lf 3326229) (lf 3326229))) (node (node (lf 26941055082509) (lf 7600896313666168111132) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556295) (lf 9372081028500401651824) (lf 61028197556295) (lf 61028197556295)) (node (lf 139654084812974) (lf 675618013994729486) (lf 139654084812974) (lf 139654084812974)) (node (lf 3293509) (lf 135247849734194) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 1117009267095699496) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 141303753916452) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238713) (lf 9076689879462610255894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1252030385236410391) (lf 1135024762163740707) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325151) (lf 954875283268796468) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 1157554860163170378) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889967) (lf 134148203626532) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 34636696870927) (lf 8855355973274968883224) (lf 34636696870927) (lf 34636696870927)) (node (lf 1044953874766045382) (lf 1144030867007455304) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315742795) (lf 1107960283043086344) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 134153975529546) (lf 3473693) (lf 3473693))) (node (node (lf 11142328850567662002190) (lf 1135023664799907868) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131406606491851) (lf 1107974028146950152) (lf 131406606491851) (lf 131406606491851)) (node (lf 9445818464106941382832) (lf 129751902421006) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3359055) (lf 137447141425220) (lf 3359055) (lf 3359055)))) (node (node (node (lf 918828891648401540) (lf 711654507528044572) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 94905178124558541550665754) (lf 954873083708637228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 17248632906) (lf 52232909840411) (lf 52232909840411)) (node (lf 13946306040904549089338) (lf 10335174682) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 84628054252200188107210760) (lf 7527046280379342618640) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105533) (lf 9372080995515052818484) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1108015261510713452) (lf 1827033) (lf 1827033)) (node (lf 2105597) (lf 1044946171204288548) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 954849992890368028) (lf 270367) (lf 270367)) (node (lf 99740291233316286277107722) (lf 9298140910026889052236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091621) (lf 82472767504396) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506477) (lf 137454792163436) (lf 3506477) (lf 3506477))) (node (node (lf 11879702673) (lf 6862999530218191224862) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 10805690382) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 78070829056014) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375457) (lf 9224471026222716846154) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1188989886728896521) (lf 3285391) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 134153036562613) (lf 8043699237328807100446) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 141297311170582) (lf 1761367) (lf 1761367)) (node (lf 1684415537855774774) (lf 1044917583901655062) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113261375897743) (lf 116561320181804) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107357) (lf 954862088726413358) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 10805198898) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 84667898822682) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421711769747) (lf 7379409281792660979736) (lf 87421711769747) (lf 87421711769747)) (node (lf 47834058006599) (lf 7896125300132025040954) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 74771354386440) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 671794) (lf 3293449) (lf 3293449))) (node (node (lf 26940786647049) (lf 6862999529118679597084) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 1117024663211278448) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 135249326424076) (lf 62129856700463) (lf 62129856700463)) (node (lf 3350935) (lf 1126008766681628722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 16577388695) (lf 8043591156435308150824) (lf 16577388695) (lf 16577388695)) (node (lf 135804653068439) (lf 2105380) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393833) (lf 82467935895574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403111059) (lf 1135019264605519907) (lf 10403111059) (lf 10403111059)) (node (lf 4228243487) (lf 1144030865262624814) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1157536168196784198) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513899808129212) (lf 15570108452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237069837) (lf 9371756720948718764056) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729796874309) (lf 9371927876426256826426) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 129751499767816) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326231) (lf 111063962566726) (lf 3326231) (lf 3326231))) (node (node (lf 11068532865974057410572) (lf 8855274910680699322396) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61028197523471) (lf 134151224172660) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 78068681310222) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227975) (lf 1099008059235991602) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9887797121271134789642) (lf 3539325) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16711622839) (lf 9371927866530652176424) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1318962) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 9224443976037650251798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100615582834835) (lf 1144050653250650147) (lf 100615582834835) (lf 100615582834835)) (node (lf 1056831) (lf 954876382780440628) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 127554154201170) (lf 17114587343) (lf 17114587343)) (node (lf 140204578693311) (lf 127550328700964) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572614550798358) (lf 981901277200597016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 9372062992111659581512) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 891787498513547272) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 15838576722) (lf 3490079) (lf 3490079))) (node (node (lf 16040583343) (lf 9150566931048665137180) (lf 16040583343) (lf 16040583343)) (node (lf 122609439662223) (lf 141296639705100) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 137448483930126) (lf 16846348531) (lf 16846348531)) (node (lf 3227987) (lf 1108015258624950340) (lf 3227987) (lf 3227987)))) (node (node (node (lf 17043571204107) (lf 927848736091652124) (lf 17043571204107) (lf 17043571204107)) (node (lf 104466222637210) (lf 9150503889449974857772) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626072694811) (lf 15570575464) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067229371) (lf 10335436826) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 972865490711134344) (lf 7527172381168909221904) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1450145) (lf 9297996782744185028662) (lf 1450145) (lf 1450145)) (node (lf 1810641) (lf 1126030759531855982) (lf 1810641) (lf 1810641)) (node (lf 3187075) (lf 1126010965704917028) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1319071) (lf 1319071)) (node (lf 113263389532354) (lf 9298276018015710412876) (lf 113263389532354) (lf 113263389532354)) (node (lf 139104396091565) (lf 9002704739286475030540) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506479) (lf 135256305746036) (lf 3506479) (lf 3506479))) (node (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 141296774184974) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 9076689875064563744782) (lf 139104664461525) (lf 139104664461525)) (node (lf 3490145) (lf 1108019656671526994) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 11289668611578937106466) (lf 7527109338470707314718) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027399313) (lf 1062938032275816462) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 1062927584633438222) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 43432789794827) (lf 878304192522305566) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094124077) (lf 9298086849239174463532) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 17248927854) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052860663513306) (lf 135250265948186) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 32437673631771) (lf 954876380364521488) (lf 32437673631771) (lf 32437673631771)) (node (lf 565315) (lf 963886880704348214) (lf 565315) (lf 565315)) (node (lf 1777825) (lf 76974940848136) (lf 1777825) (lf 1777825)) (node (lf 3260675) (lf 137447141425188) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 954855490448588828) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 1144030867410108494) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 1044912086343516172) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309875) (lf 5503483954) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 1499191) (lf 1135023664934125598) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1098966829831716886) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 10066739222) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82209907356971112272592904) (lf 918841538581725238) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12684992669) (lf 7600959373956556062766) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 141300532297796) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672121417788) (lf 891797394118197274) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073901723) (lf 9371702677753190219800) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468220762757849154) (lf 9371873833230728282170) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66528037642281) (lf 1062924286098178056) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 16509747250) (lf 3440913) (lf 3440913))) (node (node (lf 11879653513) (lf 6863008536317934354460) (lf 11879653513) (lf 11879653513)) (node (lf 990906280989769868) (lf 9298239994716249522262) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503521126143666798638) (lf 1098955282677383180) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3506497) (lf 1098989367538040882) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 3825655833) (lf 954873083440201768) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270018969750) (lf 141300800765988) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643749955258445145505848) (lf 1062931982679687190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18522472472) (lf 117661972848726) (lf 18522472472) (lf 18522472472)) (node (lf 12819325087) (lf 954863188640710708) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 1157555959406379078) (lf 8523604047) (lf 8523604047)) (node (lf 69827243663423) (lf 16778215460) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 990879889489084556) (lf 954865385784950808) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107132035271) (lf 9298077857433082495048) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 74771354501128) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522841) (lf 134153707094086) (lf 3522841) (lf 3522841))) (node (node (lf 129754989985965) (lf 8043681221830785957916) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858300559) (lf 10805641224) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107241) (lf 1098956382188896270) (lf 132507192107241) (lf 132507192107241)) (node (lf 3490121) (lf 111056177938500) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 7527082324569524437036) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 2105412) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 84667898560538) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 819742003801809042) (lf 7379400270195359711248) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564857) (lf 1135023666410520628) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 141304022384722) (lf 778321) (lf 778321)) (node (lf 9445881518900173848766) (lf 137447141310500) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014032031887) (lf 6420178592157042720796) (lf 105014032031887) (lf 105014032031887)) (node (lf 58829040082955) (lf 1080980472492589132) (lf 58829040082955) (lf 58829040082955)) (node (lf 59930564993069) (lf 1107960283043348488) (lf 59930564993069) (lf 59930564993069)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861))) (node (node (lf 3288703017) (lf 6862963501421172195358) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 141296639967244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 204517216788532) (lf 1044913185855258638) (lf 204517216788532) (lf 204517216788532)) (node (lf 3424599) (lf 9076843028238220197958) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 8043618172535514284062) (lf 1482805) (lf 1482805)) (node (lf 185823505571906) (lf 1125988427059118094) (lf 185823505571906) (lf 185823505571906)) (node (lf 2023543) (lf 9224443971639603740686) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 116561320067102) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074909) (lf 1135023665873649708) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 17248993398) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052310303523002) (lf 84667898675226) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630403) (lf 8043744286519220420662) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 82472499068936) (lf 876579) (lf 876579)) (node (lf 3350935) (lf 1108013059601661988) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447600162) (lf 954857689471877148) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 59928551661581) (lf 9298239990318203011150) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399170220) (lf 108861046964236) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3506487) (lf 135247849619506) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 11437260579666835947542) (lf 9150566932148176764958) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 103367511432038939215151126) (lf 10805788698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310192311) (lf 10067001366) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724190736521) (lf 918844288233209928) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 954875282866143278) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 141303082745924) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245757) (lf 9076707896060143026202) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981886983952629915) (lf 954858788715085848) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117661570228418) (lf 1144030866067931194) (lf 117661570228418) (lf 117661570228418)) (node (lf 1621361844068098088) (lf 1125974681820889096) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3178773) (lf 671812) (lf 3178773) (lf 3178773))) (node (node (lf 15637749897) (lf 8043600157037493141532) (lf 15637749897) (lf 15637749897)) (node (lf 1062970472298815628) (lf 9372063002007264231514) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507191861423) (lf 1062926485121810444) (lf 132507191861423) (lf 132507191861423)) (node (lf 3195205) (lf 129749620506674) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143932939) (lf 3277179) (lf 42333143932939) (lf 42333143932939)) (node (lf 8120639541) (lf 9298077839840896450600) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 130852689133604) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456473) (lf 82468875567126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47830836387863) (lf 139652205404286) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 8043618184630142189620) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 141300800831562) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634616894) (lf 5503336484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 17044242358287) (lf 7527172385566955733016) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595147913) (lf 963886881912307784) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621220008) (lf 1062924286098292744) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3326235) (lf 127556905664586) (lf 3326235) (lf 3326235))) (node (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 88519813513224) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057856721) (lf 111060204470286) (lf 132507057856721) (lf 132507057856721)) (node (lf 3342667) (lf 130849266352196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552966797) (lf 927848735286345744) (lf 112711552966797) (lf 112711552966797)) (node (lf 67624193450035) (lf 8043618180232095678508) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978075) (lf 13556596769) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243630651) (lf 1098962979258662938) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 963870386419851410) (lf 6862900443329807499280) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548473) (lf 9298140896832749518900) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 1157562558757945448) (lf 729121) (lf 729121)) (node (lf 1056889) (lf 1098987168514752548) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 7379409283991684235292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 58829979607051) (lf 8855401037858544992332) (lf 58829979607051) (lf 58829979607051)) (node (lf 68726792233005) (lf 78074720927756) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522857) (lf 130857722298476) (lf 3522857) (lf 3522857))) (node (node (lf 7583703057) (lf 954858789117739038) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 1157559254048997388) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 1107963581577969678) (lf 139104664576213) (lf 139104664576213)) (node (lf 3391835) (lf 8781695125257353756746) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 40133852274697) (lf 3244397) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852171315) (lf 9371783745845017919518) (lf 7852171315) (lf 7852171315)) (node (lf 16376332501) (lf 88520752775190) (lf 16376332501) (lf 16376332501)) (node (lf 69826975031351) (lf 82467935780886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113260302041231) (lf 1144021518340046878) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107741) (lf 9372026947921477763116) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 17249026170) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 1107970178647736346) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50031738707979) (lf 8043483061248158040088) (lf 50031738707979) (lf 50031738707979)) (node (lf 178125716103234) (lf 9298059835337991585850) (lf 178125716103234) (lf 178125716103234)) (node (lf 1990851) (lf 693629112761401352) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 557106) (lf 3547567) (lf 3547567))) (node (node (lf 1491112) (lf 6862972507520915324956) (lf 1491112) (lf 1491112)) (node (lf 130306155323595) (lf 1144031967324389462) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929871) (lf 129751768203276) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473723) (lf 1062958370958917682) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900812294652502148) (lf 3252619) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16577405111) (lf 7379508369780556333096) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415255) (lf 141297579606042) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371592886) (lf 134150485868566) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252850316) (lf 116561924350028) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 981901278676992046) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 137449758998596) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 13288128548) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946378253) (lf 954862087250018328) (lf 1946378253) (lf 1946378253)) (node (lf 57729259987013) (lf 8855419042361449857082) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 111059801817096) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211543) (lf 16375513156) (lf 3211543) (lf 3211543))) (node (node (lf 33538124849165) (lf 954865386053386268) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 88520082333708) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957436039342) (lf 84671925010446) (lf 131957436039342) (lf 131957436039342)) (node (lf 3342661) (lf 137447141425202) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 1144030864859971624) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 137449758998564) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 9224263832052555104278) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1252047979033067543) (lf 1144031966183538774) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516157) (lf 7896125296833490157620) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 1157559258209747018) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889951) (lf 108856349327396) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 52228882915343) (lf 9298077831044803428376) (lf 52228882915343) (lf 52228882915343)) (node (lf 972891882211819656) (lf 8855419050058031251528) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8255299691) (lf 1125974681821003784) (lf 8255299691) (lf 8255299691)) (node (lf 3490077) (lf 135253487173706) (lf 3490077) (lf 3490077))) (node (node (lf 11879702671) (lf 1144030864054665244) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 1125988426656464904) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818463007429755056) (lf 130851414065166) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3457359) (lf 1062977062656868420) (lf 3457359) (lf 3457359)))) (node (node (node (lf 918828892453732493) (lf 878288799225069596) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11585104751533025091610) (lf 7600977387255553949740) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195803) (lf 671777) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140467) (lf 10335322138) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 119307280507017) (lf 954862086713147408) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515697) (lf 954865387798216758) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 1126029660020228204) (lf 2105567) (lf 2105567)) (node (lf 2105593) (lf 1071967769371164708) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 7895918118056491204636) (lf 270365) (lf 270365)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057823949) (lf 693631310845132812) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522861) (lf 134156391448686) (lf 3522861) (lf 3522861))) (node (node (lf 16174686383) (lf 7379508364282998194206) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 17248141326) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 7453376396575170412558) (lf 139104933028053) (lf 139104933028053)) (node (lf 3408225) (lf 1062977062656868434) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1188989886728962057) (lf 3342703) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134153036562613) (lf 9298077834343338311710) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587207) (lf 1044923634303172630) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672243) (lf 1062931982679572502) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1187857) (lf 963864884028997667) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 954865387261345838) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 141303082745906) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 1062934181703090202) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120407194837147) (lf 954849992621932568) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027664488512367419458) (lf 8043699252721969889338) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16443613413) (lf 891787497707962376) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 15570108466) (lf 3326217) (lf 3326217))) (node (node (lf 31338833158153) (lf 7379508363183486566428) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 1144050659022061688) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 137448349712396) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375425) (lf 111056177938482) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033271307) (lf 3408249) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974287310998) (lf 6863008542915004121128) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116066455) (lf 3355738145) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393817) (lf 891795194289471510) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10335994003) (lf 1135019264605519939) (lf 10335994003) (lf 10335994003)) (node (lf 8523341871) (lf 9298140893534214635566) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 108862456348742) (lf 6376087583) (lf 6376087583)) (node (lf 9445872510601273245884) (lf 15838576676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 954863186761662488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 9298239979323086733370) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 130851011411976) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375385) (lf 13288226886) (lf 3375385) (lf 3375385))) (node (node (lf 90673421238059478307602444) (lf 9150422815860589019164) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61029271330831) (lf 137449759055994) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856946225) (lf 78069889269774) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260743) (lf 1108015258624950322) (lf 3260743) (lf 3260743)))) (node (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622761) (lf 9298239969427482083368) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 2105394) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302006923448) (lf 10335059994) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118207768879251) (lf 7526956208386795044880) (lf 118207768879251) (lf 118207768879251)) (node (lf 499761) (lf 963886880570130484) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 141302814277714) (lf 14966972575) (lf 14966972575)) (node (lf 140204310388959) (lf 129749620391972) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86441664369572614550798350) (lf 1135023664531472408) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081294923) (lf 8855365009061525962828) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 909801897023062024) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522847) (lf 15972810834) (lf 3522847) (lf 3522847))) (node (node (lf 16040452239) (lf 9298140883638609985564) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 10805673996) (lf 131405532684431) (lf 131405532684431)) (node (lf 137455464251635) (lf 78069889384462) (lf 137455464251635) (lf 137455464251635)) (node (lf 3277139) (lf 909835981883523142) (lf 3277139) (lf 3277139)))) (node (node (node (lf 43431850270731) (lf 116561320050716) (lf 43431850270731) (lf 43431850270731)) (node (lf 137451705696443) (lf 9298077842039919706156) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072629275) (lf 17248878696) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067032763) (lf 127553684439066) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972878685320454294) (lf 954873081829589008) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105521) (lf 954873084379725878) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 1108019656671526945) (lf 2105565) (lf 2105565)) (node (lf 3195139) (lf 127550328815652) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 1319069) (lf 1319069)) (node (lf 119860459299010) (lf 9372062994310682837068) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507057627309) (lf 9395535884) (lf 132507057627309) (lf 132507057627309)) (node (lf 3522863) (lf 137455329034356) (lf 3522863) (lf 3522863))) (node (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 909805195020738574) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 909805195557945358) (lf 139104664461493) (lf 139104664461493)) (node (lf 3514795) (lf 1126034055449444434) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 1378131176279400482) (lf 7600896314765679738910) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948497) (lf 1062927586042937358) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 1071934784022396942) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9961593105863934074890) (lf 900827138461597726) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124061) (lf 963886880033259564) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 16375881844) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052860663513274) (lf 137449289236506) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 50029859676187) (lf 963886878154211344) (lf 50029859676187) (lf 50029859676187)) (node (lf 581699) (lf 1117009268035223606) (lf 581699) (lf 581699)) (node (lf 2105553) (lf 630578717978099720) (lf 2105553) (lf 2105553)) (node (lf 3293443) (lf 1062977062656868388) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 8043537106642709839900) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710733) (lf 8855419053356566134862) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366860) (lf 1098955282677268492) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3326259) (lf 129749620391986) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261111941) (lf 3506545) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339772796951) (lf 1144030864188882974) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 1157560354231730198) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 10066886678) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849072140) (lf 918841538850160698) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091053) (lf 954873083842854958) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 111061479538756) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 9224263834251578359834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120409073868947) (lf 7379472332187444281368) (lf 120409073868947) (lf 120409073868947)) (node (lf 118211393167559) (lf 963886880972783674) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 1071931485487136776) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 16778215474) (lf 3457297) (lf 3457297))) (node (node (lf 15637815465) (lf 7379517370382741323804) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697804) (lf 9150666044325327929434) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503584176538449985582) (lf 1107962482066341900) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3522881) (lf 1107996566926999602) (lf 3522881) (lf 3522881)))) (node (node (node (lf 15944059559947) (lf 3539321) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120639543) (lf 7600977385056530694184) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568553853078) (lf 10805198884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955257345633878072) (lf 1071939182068645910) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 18522472476) (lf 119860996104282) (lf 18522472476) (lf 18522472476)) (node (lf 17114325179) (lf 7896026217641687826484) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1157560357452955718) (lf 6375989279) (lf 6375989279)) (node (lf 69826975227999) (lf 4563812388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990895282853224602) (lf 7896044216647034552344) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 114912455614601) (lf 7896134315027861192776) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621449384) (lf 891787497708077064) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244315) (lf 135253218738246) (lf 3244315) (lf 3244315))) (node (node (lf 129754184654988) (lf 954875281658183708) (lf 129754184654988) (lf 129754184654988)) (node (lf 131405666967751) (lf 9127862280) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107217) (lf 9529868302) (lf 132507192107217) (lf 132507192107217)) (node (lf 3162443) (lf 1126010965704917060) (lf 3162443) (lf 3162443)))) (node (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 954862088592195628) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 13288874054) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 1044919782924910618) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963857191877664914) (lf 954848892573417488) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564849) (lf 1144030865665278004) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 1157559260223012968) (lf 761945) (lf 761945)) (node (lf 2105473) (lf 108857154650148) (lf 2105473) (lf 2105473))) (node (node (lf 122606218076303) (lf 6641539521041959993372) (lf 122606218076303) (lf 122606218076303)) (node (lf 58829979639883) (lf 1117009269511618636) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930637) (lf 8707908112678497615880) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326245) (lf 134155988795496) (lf 3326245) (lf 3326245))) (node (node (lf 3288702993) (lf 7527046288075924013086) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 88520081948684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 204517485223988) (lf 1062927584633176078) (lf 204517485223988) (lf 204517485223988)) (node (lf 3473751) (lf 9224434995226674561094) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 9396355205) (lf 3211625) (lf 9396355205) (lf 9396355205)) (node (lf 33538661834789) (lf 8855274911780210950174) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846519874) (lf 88520752660502) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827109511255) (lf 84672461881366) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198713999) (lf 963877533244899358) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107765) (lf 1144030865128407084) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967399051466) (lf 16778215457) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2072701) (lf 1044919782925025306) (lf 2072701) (lf 2072701))) (node (node (lf 32437673615371) (lf 7379400274593406222360) (lf 32437673615371) (lf 32437673615371)) (node (lf 1663171) (lf 9298140897932261146678) (lf 1663171) (lf 1663171)) (node (lf 194620672196642) (lf 675614714251886600) (lf 194620672196642) (lf 194620672196642)) (node (lf 3449251) (lf 1071986461069115428) (lf 3449251) (lf 3449251))) (node (node (lf 12282355881) (lf 8043555121041219354652) (lf 12282355881) (lf 12282355881)) (node (lf 100344827939109294114947084) (lf 981902380738756694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 111060070252556) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3522871) (lf 137447141310514) (lf 3522871) (lf 3522871)))) (node (node (node (lf 756688309946753156) (lf 3309941) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123407855638) (lf 9298140884738121613342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 17248239642) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371822294) (lf 127553416003606) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 114908697059465) (lf 927851487487967304) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341815) (lf 8855355985369596788782) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 141303216980036) (lf 14832803997) (lf 14832803997)) (node (lf 139105067180253) (lf 8707908122574102265882) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 981886983818403986) (lf 6715425574329711493144) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1646665) (lf 8043744288718243676218) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 9127215112) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277077) (lf 15570108484) (lf 3277077) (lf 3277077))) (node (node (lf 1044936280432255112) (lf 7379535384781250838556) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 82472901722126) (lf 140203773255855) (lf 140203773255855)) (node (lf 3227973) (lf 130849266352178) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217674763) (lf 3375485) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825541145) (lf 963886879764824104) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 141303619682340) (lf 5973401625) (lf 5973401625)) (node (lf 136905775325369) (lf 1062931982679834646) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447000599) (lf 981902379597906006) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 9297996781644673400884) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 1044946175029739594) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186097745982) (lf 127550328553508) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696870935) (lf 954873082366459928) (lf 34636696870935) (lf 34636696870935)) (node (lf 128107132035209) (lf 1080980472224153672) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1071931485487251464) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 129755928952906) (lf 3375389) (lf 3375389))) (node (node (lf 1360147564766560303) (lf 963886878959517724) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 131405532717255) (lf 1071945231127920648) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057856689) (lf 9530130446) (lf 132507057856689) (lf 132507057856689)) (node (lf 3457357) (lf 134148203888708) (lf 3457357) (lf 3457357)))) (node (node (node (lf 774704907479523460) (lf 900803493190197272) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 67624193450011) (lf 9297996777246626889772) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 13557309514) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243499579) (lf 1107970178647621658) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 9371927873127721943092) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1157555961956515948) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056881) (lf 1126008766681628708) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 7526983236581629083676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99740291233317385855918146) (lf 9298122895628379537484) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749316948012) (lf 639588116256112652) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391789) (lf 134156257230956) (lf 3391789) (lf 3391789))) (node (node (lf 11879702701) (lf 8043564129339985739806) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 1157562552583929868) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 1125977980355887118) (lf 139104664576181) (lf 139104664576181)) (node (lf 3293535) (lf 9224434997425697816650) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852171301) (lf 954873082769113118) (lf 7852171301) (lf 7852171301)) (node (lf 16376365269) (lf 88520752922646) (lf 16376365269) (lf 16376365269)) (node (lf 1684415537923153974) (lf 909809593067274262) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 113261375783055) (lf 116561320149032) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107381) (lf 9372080991117006307372) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 10805084210) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019293) (lf 1125984577425653786) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10404369013426366930954) (lf 6641539518842936737816) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 178125984538690) (lf 9371846811632964010042) (lf 178125984538690) (lf 178125984538690)) (node (lf 16242213058) (lf 8559982879317617229832) (lf 16242213058) (lf 16242213058)) (node (lf 3178761) (lf 13288128562) (lf 3178761) (lf 3178761))) (node (node (lf 1491118) (lf 7379481341585722294300) (lf 1491118) (lf 1491118)) (node (lf 114912724082829) (lf 1135026967092887642) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 130851279847436) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506491) (lf 1071965570347876402) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900812294652559497) (lf 3277175) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819292311) (lf 7527082322370501181480) (lf 12819292311) (lf 12819292311)) (node (lf 135804653068487) (lf 294945) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280234678) (lf 135249997512726) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7674638256168252850312) (lf 981896882039767116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 1117009267498352686) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 141304022384708) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345131196) (lf 13556596772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4093878299) (lf 7896017195049270280216) (lf 4093878299) (lf 4093878299)) (node (lf 40136939708425) (lf 9150566947541339553850) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 9127477256) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277079) (lf 16509747268) (lf 3277079) (lf 3277079))) (node (node (lf 59927477723173) (lf 7896044218846057807900) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232104534031) (lf 88520216551438) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654017433774) (lf 693632413443768334) (lf 139654017433774) (lf 139654017433774)) (node (lf 3162439) (lf 1071984262045827122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 8855419032465845207080) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 141304022384676) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 8781559988681230073878) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252047979033116695) (lf 1135026965952036954) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516153) (lf 8855355988668131672116) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 1157560357721391178) (lf 17114587351) (lf 17114587351)) (node (lf 140204578824415) (lf 111055641018404) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52231030431771) (lf 954876380901392408) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560262142083443769480) (lf 9298239987019668127816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960523) (lf 74772294172680) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 137452510462026) (lf 3359007) (lf 3359007))) (node (node (lf 16040468655) (lf 8043744272225569259548) (lf 16040468655) (lf 16040468655)) (node (lf 131405532717199) (lf 725162012774154252) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 134149948997646) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 1099005860212703300) (lf 3162451) (lf 3162451)))) (node (node (node (lf 918828892453707908) (lf 837755297094647836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 138001394393243) (lf 954875282731925548) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 1318994) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140443) (lf 108861986488346) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119309428007049) (lf 8855247882485865283600) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515681) (lf 7896044233139708969014) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 1157562559026380908) (lf 1826977) (lf 1826977)) (node (lf 2105585) (lf 1098989367538040868) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 8043492070646436053020) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 9298239989218691383372) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823917) (lf 84671790792716) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359023) (lf 135255903092846) (lf 3359023) (lf 3359023))) (node (node (lf 11879686313) (lf 954862087652671518) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 88520215904270) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 8560181040999756775438) (lf 139104933028021) (lf 139104933028021)) (node (lf 3440993) (lf 1071984262045827154) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 84122371432581) (lf 3375473) (lf 84122371432581) (lf 84122371432581)) (node (lf 16376070325) (lf 8043708244528061857822) (lf 16376070325) (lf 16376070325)) (node (lf 48934106587159) (lf 1157552657650221078) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538391) (lf 1071939182068531222) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9346855575561) (lf 900818886352986164) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 8043618181331607306286) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 141303619682354) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 1098962979258925082) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120407060603027) (lf 8043492068447412797464) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027664488512367419458) (lf 9298077849736501100602) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 134156258181349) (lf 909801896485879816) (lf 134156258181349) (lf 134156258181349)) (node (lf 3244301) (lf 15838576690) (lf 3244301) (lf 3244301))) (node (node (lf 57727112224777) (lf 7527082315773431414812) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 1144052858045317244) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 76971317280780) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408193) (lf 1044946171204288562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1812062219) (lf 3424633) (lf 1812062219) (lf 1812062219)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 8657453092) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440393785) (lf 909809593067388950) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3557007385) (lf 1135019269370642508) (lf 3557007385) (lf 3557007385)) (node (lf 8523341855) (lf 9298239972726016966702) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 141300532396102) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 15972810788) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186381) (lf 7896026202248525037592) (lf 103914386186381) (lf 103914386186381)) (node (lf 99135754527527676485877828) (lf 9298276008120105762874) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 134149546344456) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408153) (lf 127556637229126) (lf 3408153) (lf 3408153))) (node (node (lf 130304007577741) (lf 9297996768450533867548) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 725156514947497992) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991998988336) (lf 891790796242845710) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293511) (lf 1108016358136594482) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 16711622837) (lf 8855220876281263800364) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 557089) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 84665751076890) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118209782161559) (lf 954846693550129168) (lf 118209782161559) (lf 118209782161559)) (node (lf 499745) (lf 981901279079645236) (lf 499745) (lf 499745)) (node (lf 17114587295) (lf 141303216980050) (lf 17114587295) (lf 17114587295)) (node (lf 140204310388927) (lf 130849266237476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86441664369572614550765582) (lf 1144030863786229784) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 58829174317131) (lf 9298086866831360507980) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722712109) (lf 1044909887320637448) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178789) (lf 16375513170) (lf 3178789) (lf 3178789))) (node (node (lf 1071961176731410574) (lf 9371927859933582409756) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 17248124940) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007157) (lf 891790796242960398) (lf 2007157) (lf 2007157)) (node (lf 3293523) (lf 9224281872839343685702) (lf 3293523) (lf 3293523)))) (node (node (node (lf 25840603766799) (lf 981870486714081308) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261210) (lf 9371864818334892130348) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 15839010924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578857147) (lf 129752707727386) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 972878685320454280) (lf 8043681215233716191248) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 954875283403014198) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 1157560360539963508) (lf 1810593) (lf 1810593)) (node (lf 3219847) (lf 129749620506660) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1319065) (lf 1319065)) (node (lf 119860593516738) (lf 9372081008709192351820) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104127590605) (lf 76969169682444) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162419) (lf 137455463252086) (lf 3162419) (lf 3162419))) (node (node (lf 16174686377) (lf 954863187164315678) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 909805198712061966) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 8560199055398266290190) (lf 139104664330421) (lf 139104664330421)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p30691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5435250ef81be09648774b7f89de2dfc0af4e97822619ac1018e96a1df117407e50578bb61a1a3aed0570eb943b60e183a50b1943ae12881a0a1d3141c281835295e71bcc3788af30a0613f420c8b9ea1cf209c394c7fd0e5143960f683f3014d438e6608c1f084a3372579c6f30de2438c8688af2a1c7083441050e1836201da54ac4131529436e2eb8beb8a36145a54ac2190c090bfe86790db05fe0bcc27e81490dee1bcc53f858d152a2fac378850309fa104c4ea8057151d436e28384fd21be0eb24efc8590eab1ff43aa49c18bae145a4bfd0db13be2704089897ea1b7436c50a810716750c461828183062130be6178c9504e231723aec6f30de21a2238ac7150eb932b65f583851959437e37b86f321bb14742c45063a0c6170a521c1470dea1bc45a085251485436e08681051461327e0e1858897670bcc175827c97630b8407987a10e8321043a04af18a0e0bfc17e808f016d051e37b86f10de62ecc37a8bb105f20bcc10c8af10bc2208464f411b89fa0bfc179811b028d43668688820a17b1d04420872499cf211c118878f8e2a1e3a3c4c85f0f11335e28182ff05f2003407f4cb382ea041c25e87518ea204f23a1c7fd0e8532766328c6b066a31f2625c5e12179310637b86f5033214942a68ce696ff1d5c3f9472789de1d0442087f68e231c44393475790be1d5a5bec7811067212c4194a97830606146204207830a1bd437986f10bae18bc318860308360894106840b2072081a54ac6f70de61bc454a8a9717652de6659838319ad2b66220862e952f15ac54b4a958dee1bc42b3856d152929fe5be86f10dee2de43798b7f15b215a48658a7e95b32df464e8c4b0de243441088ad8a1af0c5c85c818a8e571c54395431d863a4356807850e90431bd4379850309fa104c302476f90421dba869c7ab062d2006400850ea04b00f4287902506e12df65be8c890dee1bcc28e8586a1a30be4179821896fb1bd43788b7d0de62dfc17c82f30bbe17841118ad890471c4441150cf85fa0bcc0e150cd801a072a865c2fd05e607123e1c6f50de218c2305c8250f85181630585110c09432628c8544a18f0034005476d8e2a1db2862c0bb0015430e28184fd08261bc458550c1a02e1eda666c47d199942fe0f683f30b8542f614786a6a1770a5425086470d4e20f4428c85310a10c4618887b50e1a063285cc7650f671fc43d947458e2a1d1285bc5e1193f313c1088c9ea16b0c4c3d5c50f0f5642ce4248800a16313f417f82f3029142be184804106e142b637b90ab8de6161a3eec40f0e0b000c3ee881b0e0942a60b0812aa14f141c281800d06b11c5e4248716a14b085c0c650a38a7e197a4c8d0a305120a144c850a393120a4c4df432d861a0cb2850c17d028d4276277909d0d99427e2779069213b42243f945d582fa12a42ea485d90ba217c427509b82fa0a6c1608300a133176428b45d5899e142a201c6f7080617525f2cbe317ca0c0284bc6f70ba942561bb83e28f3f1e7c17050938b761692845d08b05c140de186800a907f1c543ff4735a06e1cd2387c70f107d1d46277875110a61fd23fdc8530edd1c4e38987fb09dd424627983e28fa31ff43e8508f8ee2209442b508d84821854170906921171e74844c85f10b9421e1bb8490a10b212c39a4f059e0a11e477d508388ca1972840c1190fb61d1e41a874697b7150c32f4bd997b62f64180507f98aa315c180507d8bb6145a83dc29f043541e628c851681f305fc07c507789621af283acc5d18b60c02839c2d10da6077a838c2c104f541368268734a0df1f243ed40d3844a034a368c6e909821b42836c6d30c6d1e4642f8790a0d71ba426286d0a0d31ba4368506790a61d42832c6ef0b82418e1708823104a1e8a410c85310411f8e42f87e28fa7217c3e947098fbe179c384882e9027212440950619006143a39bc81b0e6d297e3798a5f1561417e00683aca0bb141c17f82fd00ca02d23dfc7f10f7d1ee637a850309fa177c20c8b508dff1bfc18387b90649416e18590508e43212c39050598e0a000a82bc4fd09ea1242829c30b20a5415637b86f10b61414e2119051864a103c827c7b9209b212c3ec47c9906a1f22825c03b20930c5c37dc7ab0df61be637c8002a08f1eac424877e8ecf153c287470d8e1a1d9a206c30b0819411680b87d6a027000c809818c8e5b21243964117807604d408b5043861617841049039081941063f887de900f143c2068807207f206c3ee503d84f61a1a81dc30b081e082c81cc7df0fe21e1280ed01d0d0d40de4258780a043143c810820aa06b140c27e8418a06704d40635031900e143a817c77f205b21243af502ba0524084287502984260822813c3090aa61c0a812d0070f91408e10a850f04124086403878390361e0a380c8350e01407e056809694c3402c1ba4a5f8dee1bcc5308a5ea03b0bcc175827a8f971fc43e5470386e61f24381901b8e02000a805d00b0f9140663e3901790921eaa55fc3090a1d298637b86f30ad615b455f4a5f94c2159c52f50158a1e2024383c7090e0e000a809c75f10921be2808c3250f721bfc37ec6fd0005403e401900d90961ee2802d00518d5402e3819009900a143a803c835100940161d98c7299770c1c1848cbaa007153c6404205830a0812800c185040d102618584089fff141c281832706a5) (ReplayFast.packedGroup 6 0xc8a8a1c225228306640ca513f8c76179236cc2790db144f65ed850ea277413c20551398456444289bc707226b1e14800513382c2024a898c19703260594897c257047909e613b82788db31764346868b0db21ab4180512d842a4002895c401016d09e613c8300a25319d428b5127896a0aa4879483d907a21443515125876a2e8a891c337064544861fc91209897312c194512183fe425a88fc19f031144761ba911b88360ebc196511988f20ca419583af083641be1ba906f1069445e0cc8192a22b41043b2511383ba064a846c2112119444610a910f881643c681c9000a1770cbc1d78328a1471764355868a80b3027c80d871f00b14236800902f0319410e0e68192a0471c4c43350198616000a659c383062d312e1d7837097b74104205485f8816214e822831690970e1c1b8484986e24064189484187060c4a41ac479081120b61da8324905716fc41187f2904b0ae4846481b830a408a40ac6eb2175081e1858206901f126c659480d830a410a3fec6eb21e11fc63768c4a8f8b1bd485147a98dea2f6a18bc305062d191e37686468c8b1bb4322413d82ea04f2366c6e90d991b3e37486ce8d931ba436446cb8dd21b2a051c179014502960bc80a4862b0c1418a4313860a0c4a321c6ed0c851a8637586a08313060c0c4431f860e0c7a191c3070645062e0c1818a815705e405540a782f2029a2e1c6ef0b8503ce0bb80f28d471bac35146a78dd61a9a34fc6eb0d3d1a9637586a486e30c241b8437386120dca1b7c30906dd0dd618483748b7f1bbc2df47998f521e623bec7a90ef91dd63d487748f371ff43e2475b8ffa1d6a001c79b00051e1e3cd87868e9b1e6c3a6473b8f361cea399c79b0e651c763cd871c89971fc4265474b8fe21d2a39cc7f10e711cc63f887308e371fc438d47d5904a1f523e7c8250f9d1de641287788ee320943b847e590821f923c5c8410f151fb642987ec8f27214c3c947eb90be1faa404c81b10591d2640d87488e5f206c39747ff906a205238fc8350e3d1fe6425880e8e33212c38c47f7909220aa3fac8491019143e404850e89df1ffc27747f38ff213ba3f7c7f709dd1e963fa84ee8f471fcc27744cb8fde132a170c7a505c11c2e3d182e080071c2c001440b8616102a0acc17302b1056e0b9815a82bb05cc0ae40a982f202a2814c185205108260c28208864b0c1c192415f82e6057a810c555204105160be8144a12b133c84a50838dea420a87dc18121f543960bc90e4a17f1bbc85f50a58306429283bc6f320ed41ee12e907a8173060405c40b3830202ca05bc181016d02d60c080b486f70c3c1bd416f82f605ba0b5c17b02d5174e37b85d28ba31bdc2e8432b861a0caa194c30d06510dfe187837e81ff05fc07f40fb82fe03ea07ec17f01f90de6187837886fb0c3c1be46bd8de61af232fc6f50cbd1b9637886e48cbb1bd432e465b8dea196a32cc6f50cb1195e37a865682d305ec0b4416d82f605b2371c6f10dc51b8637886e08d771bcc35d46b98de61ae235bc6f30d6d43be0bf90ee8f43068417087a10ed321043b4483f8d1e1a2a3d3c2e109de20fc3d3479d8f3a0b82886c2e10f521e9a885c161012944261ee832ca20f02b403951058176058409850578ab215447a750218a9e3dca803c3070846408240cc50f200e2062813c0430706409a669c5570a9e334a5d0c55517411dde42f87768ec340343b0467384e219ca56ccad90c6116562ce8595028d2b6611d8ad8a0a3061481d502188ee4142207c1850dea1bc431882250a1e202481087f1164a103a58fc6f30de2415a55fcabf164a1bcc3788b1e99df15442aa8ceea207003486251018de61bc424685db0d0943fe8068780a1fb10a41924089807e022286bc63b0c3142ce18383250c321ef441bc81b106d06360c1818c909b206c4264cf981ba00c2662ccc519f1337e66f8c8ca16312343425011998233a42118cdc99bf31e42118c6a999b1a445794cc5998a108c66f420b830a082a190c30706413296183830519491d7e28790b30ebd30d60c190d6986730cc6668c34986711ec23b8c3294b71bd43788147175a149452d4b4989fa13d42474b0f96922c9437990c31692199c5874ba98dee1bcc0a38ba90cce2cd2671c54f20612e2602187048e031bdc378870096671bcc3788b89164a2ccc3328b30997f20d440c48038ace29fa3b3c8030ecd2e2637986f117122cba60dc18520412e9e66b90b096ab153c4054a578dee1bd45aa8ba70a52295a60ccc1b1832331a60dcc1b19c5306665f84271831306e211842918352d2e37b86f50de62d2a671cce3084a309a807c0bb02c203b25d1c30720211f7e334866d15e5103e3ef840e97431b042d34b8b82c2026a40bc84b102d2e265d086671745202e405850e96972ebc52e852916ad2d2637990c315f2199457d4b258cde19ac5794b1f957e2e2c3338b88957f1bcc3788b21164a19945914a918de629fc58f86651639168653686671521166e2d0859b028d20164028abe954b020404189ee94eb143c80783208e4729fc37b86f316ba165c53a856916bd1c065528b4b0b322d22044c14d0112000c38087228bdb17b42fd85168293141427c82a1029143ee0fc80b4a1f3135c21f509587ea42520a2c00d028943de1fe84a50a15170637785c0a1eb1bcc12f85f70cb543ce0be8148a1e3)) (q (ReplayFast.packedGroup 6 0x1bd437986f10a0e140c3e191db238a0d4c3ef8593219e327463e8c8d0c762d643318b5a8b271f7c281850723b647141a987c30bbe13f427a85950b26104421f90111699164e2ca90cf0fbe046c8ed85030a0e47141a987c30bbe1bdc37a86f109fa13d4208843f169a2d4c5a88b4f1832130431d86410b26149406486c9148a218c0c7878b15fa0ae411845958fbe046c8ed91c50f86177c37b86f50de2140c27e84f5082210fc2ca8cc1198e18ec5cd8b9d1722149c30a8a53031e2c1a2cac7c323b6471463287df219e16541d783352022337458ad13b06491656281850706a6327482a85df0a0613f427a8411087e16546628b4c8b2b13d4281843f0b2a337c5a347dfa3b6471464e87df20aa47223efd1db05e60bac880827d219e140c28391c506a61bcc3788cc90fbe2c5c3318b1499930ebc8ed910118ca328c66483210f6e40b480b859f0f861bdc379858d0362452462b51c9a19e47242aa8c84a3933254880c2f305d62c7c880827aa19f31948ed91c50dee1bcc8e4858d0702329461d8c9d219d47268ed8ca5238a0bf417981c315520ebc6358c9d2391476e632811b236e0bf417581df07a20ca4196837b06fe0cbc20d838108d60c4c3d8903f081231e28ead0b9031943c6205821321e146de37b86f1079e16c2876c7bf0641437e0cc81b10311433e0c190b4993f08f40ca47c38dee1bcc644851d0b0e0e7486790de8b3f0e04189411ba1da046c28e8c88823746dc642859f0236327c37986f105e647542aa8c8d192a1f0c343910120e1475664f859f1876319418281830dea1bc42879041191a18bc63c8ab78836102a2cfcc65236e32142ef90ed0a321bd4378850309fa475463e863b08222e742cf8ab6a3ab0c1461d8183100240c43fa883723aa476c31d8197032608940cc86170b3214b28edd0ed0a3231f28ead0ed0a3231f431d86f50bbe140c27e8411156d43b608d86f70de6161c1ce90eca39700fc3835183a0821ecc204918306292af63d5831482371bc43798abd193e1a143438aab02360c3417e82f905e6065c0c985170a3206bc0069071024f049c0054abd957a3252619c0e102d52af68db8abd19092afe42887a4957b19848db82f905e62af48e990d9032e322410d8abe957b0bac17982f905fa41d4639866104fa327c37a86f30de213f427a87c30c5e123c63c8225083611dc5d4905108121f843c39001041a2af48e58c890a3a180a55ec59915792afe17c82eb047a2bcc33082f305d609f437a86f10a0e140c27e84f50822123c8ea859b157e0f948828c2f18662cea8ecc1850a1d475e23b84088e0318ac38051d5a3aa2ada55ec667157947461bb848e993f144437986f70b0e47441ce8c9e80b300e402c51d58bc22a6a8e9cc950d8232328e8c5110de61bdc2c481b123a2474c3158196a3a71bd43788635044a31748468c3aa3a3046c28886f30dee161c28384fd074a1624035830d0016436417982eb0bba474405d875d84f61d728e8c2f905d608f40cb51cf99da1b0467451cd8b26143a8e5c6f50de22bcc5d685e12002471e81c840c9977199c406470185f20bac11e411ba36e321438085190dee1bd42a2832f023632ec8e38c6b0766155c8e4cc3b030629d28e3c11b18e543b637b86f3193f0bf41798c9e8e0343b4281850706a646dc27a811b07c21c02876d1b719092aae37b86f30a0e13f417e82f321d92aa61ce837a8237471408d85030a0e0d4c8db8c850e03327437b86f10e02166c55485971555471637b86f305fa0bcc28c85890b0e0e740e151c3884a217a8e0d017237f0c4c63251bd866a45aa8ddd0c10641046e08d83af193a3194635916b864245ac3db51b9866a42d208dc4f50a0e46dc1f3830f0dee1bcc17e82f3070216340e1811b032546de37b86f10b65046e17e82f9035e003405680710016046c04951b583da0fcc14a84a102ea216441386a50d4e16fc2e186410d8a0b828d9c5af0dc946c612d865ca35f06ac0ca51ad83ea17428d5c1df03e206528d4c2cf02d945b6016826101fd2fee2dd916d0add2fe65fc8bfb0a15168e35f85a28a5b18ec29651a787660dc260fc4230649307660f8c1d0601469635188510f3d468e213840a8a5716ec295860f0b4546861128194a33f08ac105519da12e0bbc35e4c4b8612312a8cdc38310bd46662ec85ff0d15465e0fd85d088bb039422e843ea32b1a7424c87a6a327390c19a8e3aa323108c191518f87f20ca2845d08b0d9d0dce3e48372a31b446c41a518b8402025a8c4c3090df632ca8c3c46b081944e62139138a30b102c8c1c32f08360caa625d01b22ce1f246255047a08e08228c0c2c903bd45fe3468685053a1af28bec2a30d7945ee12d865aa2f30d141945177862645d685c8188a2e70cd4189517188360c8a625c32f189545be34586bd05c61b928b6c813100145ae80b8312a177102c3ed87d70f92405c1b890bb062545a61978328a2cf1bec1895165835608cc0ca5163827e04a2402c3710f9220128b0c3f90ba1457e35f861aa2bb16ec297515b83ae45660d38192828304ac0be81410a152fae2ec8beaa0df11e483751578456451a424c32d06560ebc1978848a1ab43541d98324a2ab421406b51538eb60b828a8cbdb1071453e86a8322a29b15242a2826308b6196a8a5c46b08114526109818ca28f084c80051458672) (ReplayFast.packedGroup 6 0x199430bccb70c2e2dd45258b330a520c4a52bc6f7170e0c9c52b4a8b8f920dd60218374950b402c1b74803990a103c08d86f70de6141c27e83a3150a29fc401859716ed2a165458507081e13f408d83a3190a2a141dc83af1506081c28184f505fa0be417982eb07060e1c5fc8be50652429c1ac80ad219601ca401cc85040e141c20784fd02360e8c4018a8506120ebc5418cd306520cbc283840f09fa046c1d186f7237e2cce45c87aa9517141c20784fd02360e8c5428207190a146c59988030a0e103c27e811b074640d408d86f705fa0bcc5b2856d038a2a2a59dc70f0fdd2cce37b86f315e6165c0938b769007165c40147b9860a1ee2542c3af081e32a46228a830236321466983050306200480b916906292a0e2078c85200a0bcc17e811b038a103c28384f507c2081c37b86f309fa2a0c5428b8d0ad60e8c5af4a8385e60bf408d81c5081e141c27a83e1040e321427e8a830ada2cca541c2f305fa046c0e2840f0a0e13d41f08207190a1bdc27e8a830ace2cce1d18722903320645d048d3a06223463c19000913b31cc207c40f1027046c865440f98f20c2c288811b0dee1bcc378850309ea103c8db85b118d60ebc6408813087e337c192900d166611ac3428c950aa24184469889d0ad22342599c40f236e31ac37886f70b620ebc288881319be416c63c440f881e3212587c30b081a1f5c81f90172062159418b45278a4e062256cc5e1160d296e8ba831490271bd4378850309ea2b62207cc79161e081c2a785110dea1bc417e82f905e60bac185840f161e19842c88a5a881f18bc20d840f20e915c62a7880117f6204c67485710a361a4467f4b0f8a221bc43798b0f0d0a3252587c5110de61bc427e84f505e60bac587903d09252c3e23582070a9e2c3c6728ca3061606144034b1fa07e103258bcced0a363402587c5110de61bc48584b07a05a0632577c69119112bb650589fd019e246250ac6651429296e08d8c81190a1f0c52d814715d7146c555c5bb18f9296e64a87c3199a322252cc3ad06f5290e017853b006129060e2806e9193154c40248998d3a1e9a3efc6f70de62d0c2b48b44863b183c18e4751990230ec0dc8bde8e03046c28384fd0745185e66c8383196d164e0ba829100ae1d42103c11b1901049e1c18c648237164c639889911920ebc08d83dd17ea01040938c950ab2081c28890ad07022a5c4024207824e32542ac88991192046c1ee8bf500820ebc18683090dee1bcc28b851d187632240c1880b100a1c341c0858d03624292093c899040e185c18685930de61bc427e84f50fbe290400687010d0e1a1409384908e03046c3ef82070c2e29040068899065e0cac46483dd061a1bdc379850309ea14442ed90ad0b12110c82e8cf90015185e30b8c7c8237185c63e8899040e0cbc08d832b0e022324283859309ea0f94047830d1486002c06e80311481290e10385931556003452047019132081c2c9830d0c2e1c040058aab001a31f4520cc65067a2f22380c899040e0cbc19582f90c2e0bf452181af032a1c04002830d0de61bc405e8a410d0a049c3434a4185f2185c17e8a43035e164c5a48bb3148231f2521c0051132046c103832f1192141c2c984f507ca023c28182f901fa00c2464d169040d226630b8c9d040d185e103832f0dee1bd486442ff842e062a103c20718fa0bfc1c085190dee1bd42a381990de616240d88c650b2b45dc61d42ff8dee146485542078b2631cc17f861711322c7c08d88c91486081c64a818f0b29081e44c8b1f040e1bdc37a86f30de218c42888589192a165483d8c8918f21bd4379847714b22cdc2f08b389487232417f861711322c7c10386f70dea1bcc3788c89148618c42888589192a2c945878c790406296483d859494b31bd437986f115d62bb465d8aee9487046c0c7861705fe226458f88c91483165464a48c985fe185c44c8b1f0b262d2244cc1850dea1bcc37882f305d6099c13e85db0d0a18bc318846b0836089481d8c788c2f0bf417c82f305d641d2103c51d18f2081c62e42ff8dea1bcc3788c7905fe185c28e85d90d0e1a14301826708d6083462e875da38e082230bc61718f20bfc29085930dea141c28184fd05e60bac6468c890c7629042ab8c8520aa10445a888c906a60c9c44c8b91084e304c862875c94830c2461d87b918c90bfe17f8c9491b7147428b46178b2631ca2cac5950c2d22662c990a71555185e5218b2514b5165637b86f50de616545928665167a2cfc2928a408b2b1bcc5d485950a4a29643338a3e8b2b1bd43798bab0cce2cda17fc5950cc214842c9811b039a1bc46398c8d0612156430b8c8911b632148e9814721d20c3417f90a716922ecc5838b33065a0ebc5d08cbf162e149430990092186063c44c4b178dea1bc45d68b2516812c1e3308bb30cc21bc428184f5088631e48628477185e2cea46dc5210a0e140c1a9851d215a0e0437886f70b620ebc2c98c730ab20c2417e82f905e60bac1ee8bf5215e1f2483a81852011185e2c98c730ab2046c37b86f10c2e1b0464285b1075e07745fa8041152e164c6398559061240243e4837508ee31e230bc63b0b2631cc18486f50de2236c8189061106e1fe430b91430a61294e1908c6a8fbf164c55547c3a3a632122cac59521b232223dcc1831579190680b83148b2b323431d87b88b27))) (q (q (ReplayFast.packedGroup 6 0x46c6778a97100d13d664a8c850d8a1b0c17982eb0ea21f0c13e84fd02421bdc37a86f305fa2cf42cc85970b762a8459181df00f20f440488a1309ea18ac0c7823b1662151c87144f58de61bd459f860d0de2140c27a863515f6110412380c90462057c3ad878c9177049c51748b9820e26fa44ecaa11546199454f48218de22c943338a9290271ecc41748038bce10343efd041105d1eae0c6875fa22a10323a8c4fd061e048428b4723862a42e40c54721a36e13f2380c305202913f6380850309fa104c1038c730dee1bcc86888210e420e0c6588c99042a2b842b38ae48e431bd43798b6916ce42dc56946e789920afc84e4617857e1b3a1b7c36f062d182e18685168b2b41843fc915c8ae3422436745079396286c0828b1c88a3258c4f4810d13c9103e056803087530d8c80a43718e221d4a1b7c1830f550cfe1848806836f0c144054127967204144ee4121881e048463940878e42021a090c33f18ca141c20784fd02360e8c0938c810dee1bc40db85b30b62140c17e82f3038a04840068cd715e22f241b783a90ad2254c480801500261f7c1b88a4a87531bc437b81b70b6216cc5788507081e13f408d83a30de6140c4aa8903002a004c3ef8a4d06e314ec1ac436f97920bcc17e811b038a23cc494801500261652090c507081e13f408d833f0746049c0908c79192a2ecc5a484770de629fc5b986671521049e08d81271901048628886f30de21a14343836f024201da19fc20717be0e1c17586f10dee06dc2d883af0a220cfc17982f905fa1bcc83a8685030a081c2a9846b06122a121b7c6f10de6144480e433f867e046c17982fd0396103c28384fd07521bc437b81b70b620ebc37a86f305f20bac1b7845119ee41fc5f78553007a06e41b88a7d14f62b643e3445182360bcc17e81cb0ea2103c08d850709fa0ea4379845114f90dbe18486f70de206dc2d883af06de2c5c2ac857118922fa40c190248ae3046c17982fd0396103c28384fd07521bc437b81b70b620ebc37a851b19e2313c6588bed007a06e41b88a7914f61f1c816901703120c4c1978c4086df046c207850709fa0ea42b8836f192915c608d82f305fa072c379875114f90dbe2ac840f0236141c27e83a914fe1bdc37881b70b620ebc332836f0f8e40b408d82f305fa072c207850709fa0ea437b86f518761d4453c8a7b0a4a0622228c69119010cfe17e82f905e60bac19f838717ca0e0c19fc11b195906de179811b067e06dc17c853b0dea1bcc28184fd152a147a19fc40f067e31ca226c00d220d0cfe642845105e60bf408d81c5040e141c20784fd0746146c63283830c160ca4644838305e60bf408d81c50a0e103c27e83a3061206dc0cc86f50de60cfc53e8a7b0ae230ea19fc507081e13d41f284fd02360e8c53f82f305fa07140db85110dea1bcc3788751067e1664226856914be0244047818f143a01d4039863116022e9c002861101ca25540658c268c17141c27a83e1200a1c8a19fc507081e13f408d83a30a360be41798223067d166e0c1859a8b7b40b40c5459b8bc2166a2b8c5e11869114608d8c8108a215c465744518b7a16ec22845bd8ae232aa228c507081e13f408d83a31026049c228459b8ebe062a2b8cc8510260e0c283840f09fa046c1d18aab08a306dc17e82f9035e103c08d86f70a0e13d41758a790ea2003488383e503be1c8c2cd8aae889b1bd43798b7b0ad229ea19fc6f70dea1bcc5bb8b750bc22b5a128c479081906de10381b7024e081c19f81b70ad632142dd811b081e334c6228cd10306146c6548cd5060a202c38690a4836f321430b833f040e16ec08d840f19a61bdc37a86f30a0e13f40db8c4519a2060c2a683a319520cbc45e90b4836f321430b8af3067e166410385bb0b7a200c541840f0a221bd437986f10dce141c27a830908a222e45af8ab1149a2dec45d83e5064e0244128862f16de2874307844d098205cc15f8c530c8a20ec4239089221a1b340db857088a31bdc37a854d190a081c555833f8c2e200c5418319040e103c288811b0dee1bd437986f10a0e13f45d78b8d14ba094444e860d0c5e0c9c2a68b571696114466886451086182c19f83a316ed0cfe1f68383067d2276283840f0de61bdc30b8803171a1bd45d78af31506081c08d84fd14ae146c1d18b7716f2183c5d2889d1ffe0e0c5a58caa94af1bdc37988b916ee1bcc37a86f7175e2bcc207811b0a3e2de42a6860f064e2e9245cc40f0e01185e4018a83040e3214207851102361bdc37a850709fa0e8c44e86170a3e153445c814714ae049c5ba8b5d064e2db43078c8c94af1bdc37a86f10a0613f4317832708222e0a45cc32f0a0e103c27e811b0746144437a86f105fa0bcc2b388b90c5e0c9c0e287229173159c283840f09fa046c1d18a7f19a62ccc45c8cb70f72315a45cc5110de61bc4342846b06de47043e34617990a081c57586170de21bcc288868508d62274283840f09fa046c1d18803040e3214669812706121bdc45c8a848c2f051c28d889d0612141c20784fd02360e8c4018a83040e321466986f70dea295c8e7861716670c2408d840f19a61b043328c5316f2060c5424a57828e146c1848507081e13f408d83a30dee13d42478a57195633b41c1866516e1295e27e840f09ea123c28886f10dea18bc0a3850702360e8c66986f714ae) (ReplayFast.packedGroup 6 0x413c2044a99861e00ec54c90c518592a664a68997075e31dc235905b084a30424a6ca99175a2532027c40d0fae405c816818102fe084418b87ab062a24d447a818b009e0cbc5d54a9995322eb64a18c66953306040be8c77132e0ddc03a81b108d62a645f887ab17ed2a664cb8a99079e319a54ccc5b132e0ddc0be818100e2001463b82fb05d211ac0ef8a988f5708443d54a99807e05ec0be81971532099c0948c2c953308948e3820a93eb08443ae49c3830205fc0068030934f153c5fd4047808e040a4a6c94d17b9265e1bd838118ee11ac53e8c6093071a44401494d80722fca47dc555206101260c0817b0129011e0c0817d009223ec02389c2928706040bd83d10129249e34882170bcd246e63780431859243e3248602913f2f74437c03d18dd0dc663383371789040e0c0810311ca23f20aec4c9057e0572090c2950d45040e6308c3917ba00345e2817f02f6227c48d817d121e2f74090810300f60c543d687b50e321ccc00e80c503d60a340c3892700d6253424f83ef027a0dc40534121800a00344a1817f10de29fc090494382fe21bc53f8bcb1886250c13387070f0a1be438b801d033206541128c97042208124a1c17f02f6246c0be890f0252250c0828c30913f2f7400680051532260c5e580f1182e265c44f8211192d227e0bf817b01ca089453f82f705e2325c10c889f226d265e002817f02f6260c5ee800d179603c460b80e500262a6428284f705ee0604178850909fe325c10c821113ea28d403d818f01262fe24c1c00517ba00344c180131789260e54c817b02fa05fc5d4896d1306265c0c780e5134e26760658c10932f05f40bd896d15320bdc0c082f10126265c03f8bf7043208444ce4a99830205ec0be817f178603c40098c0f01ca2a644b68983031e024c5d78996953305fc0bd8bc301e2303c0728013030202fc5d68a3513ea063c0498a99175f01fc5f84bad85ee0bc410c4bab830205fc0cc8013006e2efa320c6410f6d2ea605f872291cb141427f8412809306040be8049009a23925b8c1a916a200da5a1c3fb16852d666ab8d5f066a356a12ec25d16b114c619e863b062a2dc42984ba788f610225d2c129095243ca0e4c34d0651071e0e382ef03912e861dd8b9d866a0c825cdc557234d2e460f683f30b812e36186830f0b520fe41f0444784a6115407990bd0151111622384f308892e1e22c843e9707094c3214b7b89be05ba5bcc47b08192dde22f845706552dd62058b73a08a0c525b8c7b310212dbe1e8837a8807100c8c7909696db1aa43434b6787ae0dea5b2c45b0cad2d7e38b801a96bb10942054b5b8e661ed25acc25503292d5e11b819696a309640ca4b4f86b20caa5a2cb4516972d2c1dc83bb1f212d2e7d183b51f2d2d2625386ba968f0cdc8b54b459bd2377c1d98de0968707cc04780b496831a2459fc68d0bb21af259ec2cd0dc12cce194832d152313345484b31870a0c4a592c4d923512c8e34885e6963b2afc3514b17896643ca580c733018d2bee19e831295e7027c00d47f583ba065a1d5c7b70fea45720c8c19903210e9e1d584fb074d2bc601480fe95df060c0c28eb095d718c431b845b0cbd2b6626d86e295af1c743da4ab1866e0c4a557c2630a7206ba555c4db23652a8e13080e49543119c8b64a97866a0c5254ac42320dd2a4e0d681929523116417c484190820e0c3d787c9215d2a1626e84df0b6d07de0fb8299043d2a0e39987e094ff061462d4a7d94f20c5a53dc381062d29e6822840c94e3109482d4a6185ee0bc417d82e920e9297e13e812894bb16242c582a309621ae252bc3f90b5a07d42e94a53866a293629783210f7e2042525c58f0b120ffc2e94a1d81ae0c9439d87c093d316cc2db91210325279616284d3024a05aa4e5c30914c12556056800d089a01c415290a092a7096c8bd865f0c4241e2481c62722f507a62b481e89203116c32e44ed89ce13ac2768667056a46923d4c2630f5123ce15782410f3d22f63fd81ba904309342f0864283d307a42df47c389ae0b3431686e08f1b11a413280fe8eb7116423380e88ea311a407e47218a76145a37bd0970deb1aec379cbeb0d791bc621e832c8db311a432f45ef8bde145a2eac5c50b69142e03b807103f202da27ec5c50b150c060d582fd846a065208dc11b0db1050608d814084f3046c13c42f9823643da179c11b0ba90bae08d909a8443046c285421f82360c02103c22105da087a0a3c00d01ea103a090c6fb0629046e27e812102361bcc37882fd05f20bcc1758c79061641d4103846b0d12099c1bf814718d61c841e88c8503be400c60d8225032d051e27e820708d60dfc1d78c79028e323427ac4231629081e08d8c8118f22a5c0a3830b040e337c6358409207e40c42a78c8520aa0ebc82d4207823631e454b830b0e4232148018806828f13f488081218236320454b812109fa051c8db8ca4824332542a881210dee1bd41038545065e418480684fd028e41541d791b714a5081e27e814720aa0ebc8db8c95040e154461d8c6b03060c1c830900d193a0c820a3ca9718f20c2c64a811b19de143c820820709ea051c579856905e60bac13e8c79192a046c37882fd038a1034538846b10411b1623583af06fd13d608d8c8109ea1d443e185d715de3252361c3810a070ebc1bd44f589ea32545928c790616)) (q (ReplayFast.packedGroup 6 0x27142a1898688eb060428484ff02fe11d42a1905f005d11d60c082f105f605fc8668030885b05f40c088e902fe2fe429e8987063b00dc0098bd482a31a3c28284f705ee0ba40a886e10cb61764345415182f605f44bb85a102fe189431189ad01d62672052c4f702f605f4174817f0cc2029437081510c4a188c075831d085a168423a810513ae26b40688c1088eb05ec0bf80eb140228a40678c10885b05ec0bf80eb09fe0bc433086bb030205c40be850905f6283447c8b39137225245978af90dd6128414a80d1089e130c12282b718421a446128649212e2cd40f683f30f4d0c7633084f705d21b8430686e309fe0bc435d817b02e205fc236847b08ea09ac16d889d0dd61a54083831d15da282c22787ef0fca10b234ac6eb02f605fc075818102e205f44b588e3134a26dc0658245056e113c2168c210fd21f8c34c87450f3a1e8c05080f284d705ec0be869482a3029427f82f10cc21aec0bd817d02a209ac34ac113021a19ac4be426b8cc213dc17486e10c1a1b8c0c0817d115209ac34a831d020e238c1f983eb137616a44d9469585b6115412984ff05e2198435d889d0dd611d4236818102e205f428482fb0b321c4c2908845212e190c34a87a71086041c47181ed1375210e0c0817b11da07b4507426b89fe0bc433086bb113a0b6c27b82e90dc61644370860d108609aa454c17b02fa284408389bc913b05ec0be88b8908706040be831d020e0aec471899507e616ac4dd431d830205ec47683f307d6283c2d48a0685b705ec0be817f121a041c48c426b85b20b5c16d847508da05ec0b8817d0a120bec22a85990e2614844228827212e190c34885bf141e041c4dd41518cc213dc17480a50dc61644370860d09fe0bc435d818102f605c428482fb02fe054484b884304d6283447c8b3912922cdc59a86eb052a094c22a81ed07e60c74395910d02a61a5e09a90e484d706040bd817104d609bc2d08105145a28bc47886971455210e0c0817102fa05fc4dc89dd13b623a448a89d904d609bc34bc6eb04a611540f683f3221a0c7642388290c861a442df41518cc213dc17480a50dc2183437184ff05e21aec0bd817d0a420c74138826b04de1a5c0a8862d93b6041451641518b4218340c0817102fa1bb412984550c8a20ec42188470f12208c886889d0b3222a408284c70986054447489cd13ae08bc0f185af0c5a264a454c591030205ec4788b9103c628ac2d589ee913b16440c0817b113a04144788b9107d628ac2d48a1e913b16440c0817d11d22e441f589d90b52273234bc4ff05e2198435d817b02fa198c4ee869718fd198e08284a1145d16860bd817d02fe247c08289148b331bb412984551676191218ec591030205ec0b8817d02fe283447c8b391372252459b86eb0942094c22a8645108621144118b91166a16a459084c707d61c4a052c4ff05e2198435d818102f605c40be850905f605fc4bf86e917ea2fc450688f9167226e44a484c90942166418e81e703da07ac0f185a1166a28fc44e9197212e14fc2a085ad166e2c4c5908455002a0fc404087f30e2204d4052431d82fa26e427f82f10cc21aec59c84a1052a05ec50684c9057e05fc4a4818111f21ba40b8850905f62fec170910d10d2211c834860d18262cd484b8521063a2cdc29e8b1307e2114c3d3431d82fa26e427f82f10cc21aec59c84a10cc605ec50684c902fe25240c088f911521ba453f81710c1e115459787130c8e0fc41f5869116260c7459083271985304e0b8910d105205fc4a4818111f2141417b83f317221e9c29084550cba2cda5fdc17b141a13240bf8949030223e4374850502e2093c129824b147e2cdc5668bf9166a0fcc5fd8bd916512fee29085430b822c4c41384530e252fe628482fb0a7e425a2ccc4ff05e2198435d817b02fa25fc5fa8bf113722ce414a8a0d09920afc0c088f90dd2142417d85910ba22cd42cc81ed07e622740bf8949030223e40bd8a0d02e20bec17481df00f2057c57c818f147e004c1278bf781521c44385415f819609148a9815e97eb05ec0be866f0cce22ea5f8c17b02fa199445cc8b914252fbe211840a8ea306b40ca80350a9609643a84a4185f60bc40be818114812fb625290a297d30ca4196832f08362dd25f2c70508192d3e5e48b4e97c713342204be1860e0cd48a74bdf9942084c62844d997d61b82071c0e309b205aa5ecc25f0bf2197a0fcc1f901712f5e01f8002979708ec3fa4bc986560fdc1964bc38306429410b850f0ac7158c2f34bc1853e08625dfc5d711b507be15381ef03852ece2ed868c8c83190418f4baf974e11ec8404bad86fa0fd41bf4a998bb21aa43454a79a0b21cbc3c180c714c3043410449f5800a42a24cbca7906290d7e189835f064125362a7880086df0c141b7489fa01232fc84948078616201a023c46b09fe13dc63b80470922227c0c0817b02fa253403780050252099c61c89f518b525360d88a610f5630e237fc00500e1011e27f85050826011a027c6ff0fb1011e4a6899706ee31dc2358047153211ac63b899706ee25340238c61075e001402282f702f60bc40bf905b083610940738c15009e303a023c3af05ee06040be82f105f60ba482d841b084a011c0388bd917c62f84027c219009d011e18c850502f614240bf800501ce2f5c60b800d06aa2f0419b80469757) (ReplayFast.packedGroup 6 0x5fc0a8894902be2cdc22a8253039605f44dc818111f205ec506817105e20bec0f683f30d2e055c14881c514d91a5e0bf8949030223e40bd8a0d02a6053c15d82b7088e2a7c57c8013031e28fa0abc15707e607b409cc1390f4d055e0f6815702aa0b84394869682bf072c0a888ab02fe25240be89b9030223e40bd8a0d014a141417b817105e213fc0af824f048a092c51f8af9159a2fe443f8b3512fe0fcc27586bd0cb61ea4093860d1626128422986e689d717e459441cb82a222ac0bd8a0d014a05f4178850909fe0bec37786eb177a2cd409386f3212d057e0a8898f1172057c0bf894902fa26e40c088f902f62834052850505ee05c417884ff05f60b843cf8729123e21445898977147e004c59484eb0d7a197c093853d09421ff459a83f30ad202ac5368045039525de0a8898f1172057c0528976931f22ac0bd8a0d02fa0afc15b897f10fe2be245cc17d02a226e40bd8a0d05e213fc1468295159a22e4093497782fe25240be89b9030223e40bd8a0d0a0a05c4170879f10a2247c58987a909d62ca248fc729056513ae2ef85f5024e1284351415f830223e40f581ed147e2fe459a4151814a06040bd817102fa16840a88105050e224c478815f09c613ac273844f08a611545118a29143228b42ff88e912fe1fa448a910d03d607b44f1869514552456282817b049e092c4f189fb0bf21ea23f4c50505ee05ec434885b0d9a183432d85df0bea1fa2474c50509ee0bdc174862309b3197426c865a8bff05ec449817d055e0ad4500887f12fd057e0bd8151020a06044788893050e168405282f702e205f4178815f13c6004c0f5824f0bfe25fc4748a2b0dde0fcc48682af140221fc5168525122a02ac05f872513f61c3c32385df044524560bd817d05e20bec022805103961142486c24f03d6004c170872903a123a60c0817b11e205c428482fb0ba216a441d8a1f013227bc1f58aa505622edc5fb45ff8b42093c0c0817b020a23c40f58013050e05c428482fb0dd20ad488682e1026a21a439480ab09ca0fcc3678a2b0b2217420afc17b02a204140c088f111261684052817102fa0bc427f815f0bfe0b5c12282530496280451689fb17f228ac1f9887f12fe1b1c30686271452130436688670e26198c45cc5f70d791b1e0bd817d020a224c43f897f030223c41f982870a0a0bdc0b890f50cba45ec3318a2f0d1214842ef8d030d46215c42c88230e261b1c5c8487f8a0a13dc17b82e90c4a197426c917a8bff0544082817b0bfe0ac415789ef031e280241dc50905f616ac2e845ff82a204140af818102f623c4052817102fa0bc428484ff05f617fc0f181ed13de28ac2e886950b2216b42d58a19143e25fc5a083f1098a1aec367866320451fa63518a2e8bff0544082817b107627ec2d0818111e205c40af828705c21ca41598a190d2a28ac886885b05e213fc3f486bd0bfe288a41dc151017e16823f4c151020a02940bd817d05e20bec3318a2f0ffa1dde2b481c508a11a5628482fb0a82425a159c01507e2074609a80aa82bf05ec37786ed14562fe4516415182fa0bc427f815113ba1af40af85f513a1057e27f82f102fa05444ee86bd02f625dc15985a10a120bec4ed8695212e27643f4815f050a263c17882fb0389057e0be818111d20fcc0f6845504a61bb42ef817b12ee13dc0b882e9221a1e7417088470eee1ca43238b830a46149430689c5130e1b9441d815f00fe02044cc8aab1399057e2c8817b02fa25dc0b8815f03a226b40c78998907705f40c088e902f625dc2828509098e130c0aa89cd13ae02a4193801106ad1fa60be815113ba13fc178869b967e1aea34ac17d09fe0bc435d86bd11022faa216c4f705d2436c26c415182f605f44bb82b3030223a42d085090d1e0a240a889db04a6115421686890d2a148434d81e703c607b44c7899913b216ac8cb469b88aa094c375817d05ee05c4178910d108e191c2ef85e1043a268a34ac68f04a6115421686890dd605f40c088e909ee05c428482fb05d2425c4ec81ed07e6443417088470e521a5432290650c1a1644372469590b61a3c34480a50d2a1a8431d8cf30d33176c345469582fa0bec284909713b2148c4e2885b108e060447483f308aa1bac43f817b12ee029453f81710ace157428386950d4613bc2f081551016439439990328d2b115428284f70a1213fc174869b1706183437283a306a60f3c1bf442d8dd605f40c088e902f625dc05284f702e2142417d82e919ea10b4370897f09921a54290909713b207b42dd908a8d2b05ec0be897709921bac0c088e902e21a544ec81ed07e644343d388470d36191a34ac17b02fa25dc26486eb030223a40b8850905f617442c886cf10c6219c434870f221a191c0f1869b13321c4c2d683eb139910b6375817d030223a4052817b02e21424306842d0a42191441d8847211244340f381e303da263c4cc89d9232e16ac2c886cb12fd10b630680a519ea1bac0be818111d205c428482fb212e33ac4ec81ed0a4a15a48868987131e211c32188210bbe41ec4d1415185121bac347817b02fa25dc159818111d21684052850505ee05c428482fb02a21a244bf8cf5085a425c32e865f19d6276430685bb03da1b2c434910d0496268c2fc89d0885b029467a817d030223a40bd842d13b2159c2b48507131e11d45ea80150026)))) (q (q (q (ReplayFast.packedGroup 6 0x25944bd82b503c6094c8454083824e02940c0817b02e205f4178850909fe0bec16d8099110a25ac476842d029e22a4129808309ca0fcc1f58a0f140e174411185ad0dee16444bf89eb113a0af40f182952115020e09382db029e22a422a842d02f605f404c896b0936060447680a502e2142417d808312fe12ec38984ef10ce1cac18e85d10b221b3c16c82b303a2280c009869513c10c7609382db029e22a422a817102f605f404c896b093610b4041897f09761c4c413885910ce042c0c088ed1106029453f82f109fe283c3838357063a16440af86cf0d921aec16a863b0d4622721abd1cd17210c760bd8181013223b409382db02fa25ac0a788a908aa10b424d8171010625fc25d8a0f0e26029417884ff0d3605ec0be897f113a1a248da85bb19f5020e09382db029e22a422a8253085a05ec0be809912d6042c24d8883014a29fc27b817105e2142427f82fb05d2111c389884510b2020c2e886e5141e183432185df0d7a22743fe855d2029020e216812705b6053c454845502f605f404c896b093605c422384ef0e56060447684c7140e0d5c41d89eb03c6020c18e80a686af05ec04c84c7140e1644216812705b6053c454845502fa25ac24d8171088e13bc39587a30fa61c4c413810b030223b44418a7f0a0a14245078843078216fc15981d1140600441ab8319077e13662a99014898f10b409382db029e22a422a817b02fa02644b5849b02e2111c277872b030223b428285090446210c1e082b314060744239c01106b1074639581d0888f049c0a788a902f605f404c82db014a0bc427f82fb096e11cc25c8a0b140e088c50783c1088e131c23a86bb19ea1ddc44e44758da611d2263c17b064e0f3c5018523199d11d628284f7087d111e0bd817d12d6221427b82f109fe0ba437286e30c521a2c28b86bd0bfa054a1e0c521013205ec09382db029e22a422a825302fa25ac24d8885014a1bcc44e82950dea177c2f0815113e5088e28482fb0b5217420a7c42d02f60264442812702fa088c1e0814f096e12ec50588e912fd10b60bd8099110a05f4178850909fe0bec37786e90dd6283c4bf8a13212e10b435e43c182f602640be896b024e0b6c28284531412280c18e83c117b2054a1e0c1cb108605ec111818111da14842a189e10026093c05587250ed2068218ec17b030223b40be896b0a1213fc0228053075a28120e5c50905f6072a111c17b030223b428482fb07e60fc45078a03039714f484b414f824e05ec0be809912d6126c0b8871310b2049c0bd817d013225ac24d82db014a053c2ef815102a702fc4f9415185ee0bc4111414f82f605f44b582f109fe048450986bd0bea282204cc2f109fe026434d8153030205f4093810711c605444dd83f303da05ec04c897f0dd2053c25e82db014a05c444e8689093233d467d85690ace16ec4c489b119d6072c454825308aa1e9c389869d108a191a0e5c18102fa238c23a8bd5002a004c4d785431301054e0c0817d024e041c471815113760fcc0f6817b013225fc374814f097a0b6c052850505ee05c417884ff0b221b3c432886710461704290815f0d76227424c871308aa22a40a9865e82bf0bc427f8b4082a7177c430885102fa1264351828f133617e44da415182f605f404c897f0dd2053c0c08127020e238c43c84bd05b6029428482fb02fe174484b85910a421bcc367889d0d12218c4338869093233d4387815111522fe429e831d130105460c0817d11c605c412984550c8e1c4c34e83eb221a26cc0f185ad132902660a7818102fa049c08388e310f212f4052850505ee05ec0b8850905f605444dd85d1212e20ec2d486f3132a26cc04c8153113a078c03f83eb180a303437586d317d6302c32d8c09115218f431f889882a3053c0be8127020e21e416d80a50a0a13dc17b817b05d205fc0a8815f039622a443f88e9134a03ac0658c290da613620e5c591030205f408388e3132a01fc1f981ed0dde12f416d817108aa054c389877b03a5057e0938107029e13dc174815e82a3053c093810709ee0ba40a8815f8dca18340af88a902a6049c16d845504a606040be810711c60fcc0f686ef029e12f40b882f109fe0bec3d38713108a190c2ef86bd038a26420afc4f705d21b940c0817d020e238c1f981ed0dde21e425e82db05ee05ec0b882f109fe0bec0bf887f11d2269407589b701960914610844f184616ec60e86490d7a30948ca889c82a306040be810711c60fcc3778879097a0b6c0b885910b5e26cc040815302a222a443f88e9134a26dc065844f16fd054622a815082a705f443c82f109fe12644df89b50bda1af20a8c18102fa238c1f981ed0dde14140b885090e261e8c27788270fa61cac2e083c101521484291831900220d5c4d7414f830205f4093810711c621e416d817b05b20afc0a9814f05760adc4bf8995134a20ec43f89bb11520fcc2238013031e2602093c17b02fa05445068697166a049c15f82bb12fe20ec54f412782fa05444dc817b141a22ac28482fb0d2e2cd42e890970de6049c14a84a10b2205fc4a4815f166e115412981cb030223e40528171098e25fc26486cf10ce21a4389910d07d6078c59085ad153d131e28482fb0ba2060447c817b141a05c441d85a9153e2c840f184c707d61e9a30bc4c90c2d1bd641e86468de70bc427f86f48d2f) (ReplayFast.packedGroup 6 0x286c029838e827705c403f82870f3e04dc886885b0e16208c388818102f6026408288f10106156c27b817d05d204ec05384e100a2014c22885070b0a15f42bf85fd0d4a07a433080a50b221b8a09bc18102f6026403f810511e20a1c041855b02fa0fbc1f985070bfa15f42288051117901fe04c8083030205ec0b8817d0a120bec0bf88ab141a252447c81370d2e13ac2fd84ed0dda11540a8851d153218fc4bf82bf02ae2cd434d85210ba6164434f8b2114ae2a7c0f1807f0e161de40e9469f82e202640bd8a0d030223e40bf89490bf613b4376845509d604dc0be808302a214744558a990c7e25fc15f8157166a132434b855b07d6020409d81e714da15ec2bf84a10e262164353413b8e161e9c388813b014d1a7625086a68d371bb42ad88150c8e2ce4423857b221a079c53645fb89d61a5c09b818111f205fc4a480990106156c28282f702e2263c2fd8bbb0cbe14843218b350f8a14f451f803700262f422fdc099131e13ac34b8137030223e40bd8a0d1156020c2ad817102fa147454c863f12fe1ba42fd8b3503da055c88684e710b62ca435385f5167117ee0bd817d0132020c28e88ab153218fc2fd897e89d705fc4a48253049613b456684eb02fe252412984ed048a131c45580830a0a254a34bc4ff0bbe141420c8b2882a305fc4a48151017e2b3209bc13701311a5635383ef157d190e0f683f320c518fe27b82e913821b8231ec57917e117be04c862d01062a642ef855b02f605f443c85c112fe17bc2fa89b48bdf05ec0be896b057e12f40c088e305b6141417b817f113a2fc424c869f109e215c84488230d9a1b3c30685910cba148485f89bb0a7e14f42f789808c5b020c54c85df0132156c28282f7030205ec0be817f021a044c4708875121617044bf866f09760ad4316897d05121a8442788572112208c36686cf0c1a164432e8521217e25e429f853d0bde2582316c17b02fa17d44b945fd82f605f44ec8105145517860bd817d013213dc17486e112fe141417b865d0b42020c0c0817f0b8a14fc29e80370bfa1784009801711fd17f60bd817d130e04144f145fb9382141417b865d030223e40bf89490106171429f853d147e17be01b80130bc32f545e986c1179d170627b82e9177e1b82276c09909da2cda2bfc09902f605f445d4567856a1b3229bc105134513b60bd817d0c59131e04c817b02fa2be44fe8107134911d61098709081511ce2bf9128888f1a2c34485db155510b63cc885a87830ebc4e543578b8a16ca18ec3d706fd088e0658245046107a60f685be839707b41f9882a82bf1b0430d414f873a0df2096c3550205049e28d86490a890296052866b0cce28c2052ca15141902660bd817d025a30b2041c17b02fa04b4616850505ee06040bd817102fa0bc427f817f014a049c0418113021a242c470809912f21bbc0f683f3029e088c2c881cb12fe057c15a86bb0d9e25f4430886521121264144885110461e8c35185c108aa177c290865f12f5072e1118591029e05f40938083022606040bd810d11c202644bc83f30dde21d40b882f109fe0acc0f48b91104e072c38941e9824e020c089810d0566088c0a7817d030205ec470809912f20fcc3778115014a141417b817105e213fc29081e90c1a1b4c35d8cf512fa126414485690f4a1fbc22888510e1e1a8c2ef865f12f61494410896120f6259a0f4c52102fa05ec43a850505ee0bc427f865d12f6148c4b6831d03d2072e24c81ca83d30acc2c8817d030205ec47083f303da1bbc43a887314fe05c417884ff0fe61c4441180ab0b7e406c38f81e9039725f40e586bc83d307a42b3805a863b141428484728447053c0be81270106044c0c0817b021a238404c897907e607b4377887502fe242c052850505ee0bc427f82230d7a25f424c8289063a25fc34482b519ea33ec2dd8ceb06ae113c229845512ea25b44bd865b0a6e187c28b435782f605fc0be890b0a0a05c43d187a72112091412986cd12d225ec306917a863b05f40938083022605ec08684ff05e21af44be82890932053c0c088e1013225e41f986ef014a05c417d82b30f4a21443bb86a4856705f40bd887502fe242c227845512ea23a44bd4223829e05f40938083022606040bd810d11c202644bc83f303da1bbc43a817f121602940b885df044625f424c82890d462164389844f08aa25cc4ba897b0bf223a44b3897f049613b2111c1270106044c086817d02f621d40e5c5ed12e5053e0938083022605f40bd810d10ea13dc17884ff05d212dc25d897512fe053c37286e30c52145c34586bd0bf625ca0a7c17d024e020c086811302f621d417884ff029e0a24141897d12ce1af42fe85ee829f020c0938113021a05ec0be84bb12fe12e44b885af12ca0ac42c8817f121621d425b897511d225ec129818111c202644bc83f303da05c4832852312da0c9c23a87c3032d02660938083021a044c0bd817d0a120bec2e88099097612e44bf85a912e102660938083022604340a7809902f605f443a850905f6425c379897d0512126437580a502e21c4c42c86a30bbe05ec0be850509fe10644b9414f82f605fc0be890b08a611544b681cb12f50266041817b024e044c086817d10ea142417d85d1212e1bcc4be82890dd616440c088e102fe242c052817109ca0fac1f8897112da088c2d681cb12fe)) (q (ReplayFast.packedGroup 6 0x7b41428643221a1484291886912da1b3c36685970c1e0d4c4b8832712e90286041809900fe004c086811301460ad425d866f00b605ec0bf817d1216115408a86ed02e202844b687a321121b3c366860d0c1e25d40bd817d10e629fc28284f7087e0c9c4b8859d2029028e0be818102f623841f783f312de15e44bc40a180260ad403f84bb0cde016c04c810d02f605fc0be81131216094c22a818111c21bb417b817105d200541f887a309de42243a286cd01e6183430880c9047a25a2009c07f0132004c083817b010602ac28e888505b602fc4f985170be22822009c08301562a6404c807f05b629fc0c0817b02fa238c43b896b022202a400a8013092e11b4051401380fe02640bd817d12d629fc0c088e305b602a408888770e0e005400980830156147454c88790c7e25fc15f84bd0bbe016c12984550dda156c0b880a1027621144238713221a0fbc1f989b1137615f42bc89908277204412984550dda29fc0b886470a5e47340e540a182fa0604471809900fe0b6c0548013130205ec4b580830156147454c88790c7e25fc15f84bd00b61154376855b02e207b40f381e3014226ec4c489950f461c4c2bd878910b222743f8813a815305ec0be8099010602ac28e8a9910f218fc4bf807f12d612f40c088e30bbe016c16d825308aa1bb42ad817102a6068c4dd80a905ba079c4c4857d0af626c434a889c815305f40b882db0302238c0bd896b097a068c4dd82bf01520fbc0d0863d1361068e0f683f30151054e04c808301562a6403f846d192102ae04c807f02a6041c055413b82fa01fc04c810710ee044402d82db04a629fc0c78707098e1e140658209045902a609d84ef0e5602a20d0c18102fa238c2ad817109d20fbc4d8857d0af2264444e910d10b61a920aac525217d054e04c807f02f605f40aa896a80b701fc04c805b020e05ec0868a1102fe24640d08a090bf2054a0d0c09900fe016c0868155820e05ec28284ff0832282202dc07f013207442f7815500b602aa0abc43d065502ae0be850509fe10644da405b85ee141403f85ef0cbe14840ab860d0132020c0c0817b02fa05fc08988e110ea242c1378961049e07ac009805b12f214f42e2803712da2f3c055876b034102ae0be818102f623841f8817f1216114c27b85090e521e6c054834100f20c641dd83e712e1016e0bd817f02fa026403f811312160604470801303d6093c43981150106156c53f81710dde0fcc85f881f104e20a484487290eda02ac0d1905920361cbc38f805b056625fc337856680b71c4c24b9033030e016a0aac09900fe074417b85050bde197c29080830ab605ec0be81550f520b5c0898875050d0b5e53f818102f605c40be82db11c621dc4b589bb135e044425e86ef07e642fc2298015104e1e6c3898343092e4122143c2f70a0a01fc2f7865f0a420264041855b14fe06040bd817102fa05fc08a811311c221cc485897912da1bbc1f990bf08a6005441388230f360d0c00187b504de1fcc24b831684df01fc04c817b02fa12ec25b897f11d225d20e8c17b02fa22a4089897a82af01fc28282f70bde196a0aac07f0a0a0bdc0be8155137a17bc3e2415580fe026428282f702f605f4089897b0c5a1f120a8c9c10cb904ee0a68155026f1c9c07940a58ae6145a051d167196901fe0be807f11ca274203fc0990106156c53f818102f601fc2d0810511e22244052813b026e0b5c13782b10bfe13b422a81510afe198c3fe885510ae216c3a0871102ae0744079813507d602240514157813201fc082817b030223c42d080a5027604dc15889ef055e0e4c5004151813201fc2d08105014a04ec09b85ff09da11540bd817d056a25fc15889ef055e28040c088f1050e020c2ad84f702e214240a885fd07e60ef422885851436014c24f8157104e1ca43e88713014e0e3c1db807906b6287c2d783e482af06040bd88f107e6170c2928156877b0fcc02881bb0ee61ca405583938026055e0c789e282a305ec0c088f102fa15e42bd8a1b00ea014c5ee413b830205ec04c807f020a23c4041817d0dde1bac2fe8a2f0af215ec50d807500a62ed2052c18102f6026403f810511e2020c27b817d05d2079c0f181ed08a227bc2fe857b014a16ac09cc6e30d321b92052c18102f6026403f810511e207b42fe808302fa079c228857b0afe1a240528c90826f05ec04c807f020a224c14385a102e205f417884ff026e138c273844f08aa114c5148a2309da2864474891512fe44343f4866117ea17d435c413782f6026403f810511261684041855b02fa04dc12282530496280427689fb10fe25fc09c857f0cc61a245fa87fd10b2213c844813b098228a431385e10d8e17f209dc18102f6026403f810511e205c438983f30d9a17f430685e08273141417884ff21ea17dc5d986b8826f06040bd809900fe041447882870b4205c4385910d0f3e0b843b887cf1046216c48f8137121a04ec09c809900fe04140bd89e31432060447882870106156c28482fb09c205442df85fd0a82174c0ab857f0d4a02942d485ab154a287a0abc18102f6026403f810511e20a1c2d080830ab605f42bd857908a2286c02881bd17520e4a0a8c4e100f205ec04c807f020a224c0c088f10106156c27b817d0a120ba42c883bd143e0f941f3835b064e28a4260897f0dc61b942ed868b08e6) (ReplayFast.packedGroup 6 0x1e143b9c7b32082167618b84eb081915960cc81ad03da1c8c2b283371a15093e28c85210306379c37b824f0a9e16742118de90e3e37b23b6c7650f0a1dae395818a8adb0e041be846b081a200c3eb856d160d11d6109840b08ea1d163eb902d202e06342b683168e570664308d1a12001093e10b885f08160e043eb837d0e5a40b480b87f70c2211ac06380c505fe429418a85e70bca301c6018de7002e093c0f28291101a444415787a08e532bbc2fc47278cc60d340e481ad0786064c0ca91ad03a21532392c1ad00691bde182850f0f661bda38fc51104761b4c14381950c6210d429c82630cbd1bde37b88068e231b4c2834347868e0ca226dc4db07cd1c3e19b83148d130cbc344832a87530ea423684251be90cfe287880b0f660cfc18b836320311c261a4843306551c0e3b2818a8def11ac2d046f5894612ac1be46f38dde1f8441a46ef8086000a376c46b06f91b9e42984088dc30f3c36cc37f16660dea364c0ef00391b1e554814f075e1b16235905a8d830cd418a90c1232119ee33d8dfe8d4346ec18a469f8a26431a33dc183060a19ec205469b8c7a373234cc3170f5a1ec4806903f0d2f0c9434ac6c508110ea60c1830506de0ea44034689883611b233dc7d7202e17f418b4663869a0caa321c47900861c0a20bc31706c6103220ac41709f21052308c217205a1fdc308463f80861be231ec55307060dba316c2130ac718b42b283170f6a1ec438688090ac60632316c183060a40c4405836f10121c34308c5e70ada0632307c1831b9a17e46e945ff8ab2376a2fec36106ca2f922b2c5650ac206342f388090ec517ee20d82868bf30c142f8c5530706434a2f7c4770ab2201a2f6c64d0a9917862f2841b044a18e431945c384224002283c14f0a0d170619a8dd08b7f1e1423587b30b4329ec1be45078a22141c1be459d9bde15446f34599884a165e138847b20a116561cd82208b27124c0094585842615fa2c0c425098d15fe138847b0eb9159e548837e8a47376c2a88dd28a0f0e6c8bf44ef898e10946d744bd86f612f41bf44ed900e0dbc275c46b07020df2274c217060a40c4405836f0e5e1c341c084e7818e429409990e089c70e041978454898f102c3ec87d7201a405c18b86c3064912f6235838114f912e60c288d288e7153c44f446d861644f222ac30522cd11460219118888f1ba4412440f830a1f721f9c2c104790fae0209124877b060c81543b782e61b9a1c9c54f0b290d0e24f85928343079c0d0434182ee166216ec18517ad0b6e0218a9485b30a0c47942d78306338a15bc1830e0d07b61828c34814f07b40534223856e088a16ac00d081d0ace18390fc815717dc05540a184c602820f4c3f303d104862508120850f176c836426f89421ff2135c2630f89038e16580e284a7136c5c6422d85a62dea0f5c4650f51078e13286d883a3116c48141cba322108c89d41a3867a0c520aac5c50a8d054e108818a814f0fcc05390e703d104ee2148322827308ec0cb40ab8546097c054c6b909f2197a051c4a70d71028623087c481330a7433d86b881070bd4177821880ff41e435e405b80f20f9a009c4f702f605f417480830ab6026403f8013021a044c050897f0152016c27084e5097225c4051897d05121a9442b8823027205f40c0817b11c216442d481e912f1028e0bd817d013202844bf807f0026044c08680830302238443a80a30cea11cc28b896f0b02114403a805517b9028e17884ff014502a60bd817d021a044c43a82f109fe198413580a38b821ae202dc17b02fa0264050897f00b601fc009810d02fe044c48584550302238437680830ab613dc0b882e901520b54158896502aa028c4be86a510b21c4c1f983eb12f225c42d584470dc5028e041805b0dda026403f8013021a044c0bd817f02fa242c22a80a905aa02844bf82af12d20ac44b2815502761dd416c818111c2156c0b880a30fe6208c0a9896f034211442bd80ab12f1068602a81ba82a7156c0bd817d0af2054c4bc415582f605f443a82f109fe126424b897d12de25cc23985ed0d71054e0be818102f62384055c155031e2582054c17b02fa0264050897f00b601fc009810d02fe044c48584550302238443a86ed0106156c27b82e9015220a40558451050a079c09d84e90932125c4be896f0af225e42df859108e61b8a09dc85b0ab605ec0b8817d09de1a94051897c815705f40c0817b11c205c405584ef07de0fcc4b7857d12f102ae0bd817d027502a602d809900fe004c086817b02fe05f4089890b04a6060447086ed010605c40558451015204ee24c849712fa16144b740a9813205f40bd807f0026044c0b8805b0dda04340c088e102fe242c12980ab08a202844bf845510ea020c2ad84f705d202a44be857b0b0225e40e5859122521b8a055c28503ce4432054c05b013201fc009810d02f605fc0be81131216094c22a818111c21bb4041855b02e20a24352910d10b207b40f3871312f211441f7857d12dd028602d809900fe004c086817b02fe05f4089890b04a611540c088e10dda020c2ad81710cde12ec15a80a112fa126414486a510b2216c389910d07de0fcc0f3896f12f215f422840a180260ad403f84bb0cde016c04c810d02f605fc0be81131216094c0c088e10dda020c2ad850502e21424050849712de15e42c2897908a2))) (q (q (ReplayFast.packedGroup 6 0xdf423583d711c6260447249898642403483089878a9e3cca4c0c8f91e6925fe11d863291cb2bbc472832112fb2c7c3de48e5900e239468d833912073b6c28c8edc91cb153c76f48e386fa11ac4cb837d08d60dec1eb8775066e23e469f48d38a9e13b23ffcd4f066e1a823bacaef0eea103440387d70a9e405c18a8337066a349428c8d228eeb349c35dc337132d036e06d8dca805f00c4017832f033245da293c50f201220043d987ff205a149c18942a78036240c88f410f8fb2414484280f7821e035a06dc8d301b6047c07b8df311a6036c153811e8bf71ed4285c70d0f0e0bca08fc00506fa0dec03683fb016e142c177811f11c5118e11d819481b720f406d80f708c637ca2dec5bd0f6d118e41e80db054f03dc1c08dc1054e45cc3da870d0f0e378c179c2110ed503de1c080f705e50fde11d85fa85e70dfc1d78dc9237a0a9e28d8dd081ef0ddc25e8dc881b7373c1be846b107a147428d897d01b603dc1798dc881ef13e400280f508c603dc23480bd091a047c03b8bc10c0a0a9c35d42f386fa11ac002877505e606c403b8133081a084454180c685e711ac002897f033200d4197899681b720f428d837d06f601b406d82f280db0014472807300e20a9403640db82fe0dec1be84cf07f600a41108483017a036c0ca42f388d625f400283f705e60d4c03b8035036206644bfc75f031125f66de85651b8525b63df890a87ef001405883f7006125560d691a0907b00144b6883d015a239447f895502fe25dc1bf83d50b2a0d440d6803292f708440f6497990be0c5c21287b51c261ccc10a80c492ef0ddc091809491cb00141be811f00e120f64bb896d017625d412788e51bba36cc5ae9041107925b64b688d292ef093c6f8496d92da02f24bac24f1be525ce0018a7912e31f84206496d815a246447f895502fe036407a809507aa16524aac00514852466056800506fa24644aa496b87060dcc6594703856e1c0a4b4d11505fd259670b8d1f10e63b5a379c425060e1bca4b0c55f0a5d254e19b832092930ce453a492f88f2010c5f244fb89e213ec1f0492796b60c5a48fc54f1eb524662548070922f11ec2aa8806922b3d04486c54f1e8515be0cf801d81e20cf40d18ad70039149e293856e9217109419245a1884a1682481c1b1013a01ca47fc39d0a3d23e61be846b081a1f5c396902d09cf001410b84e68d8b1094362410b8216031a027c425009e2d722d0c32520b61edc23590170b411bee37d81a28e0b1c145ae437386e61eba474c5bb066a45745298811075e1ecc474837a91e70cd4478c315218223b6212832291d30e048b948e5849e36f2469c24f1b9101b6850806d11a5238e850806311a712a41be48d188ae104a45ec4f109f2110245dc3a1044122e60218db4838307240d68193032a07440e048a98f66410444fd185062922762ca822107860dea44cc1fb040201ca448c37f06f613342528492910b0f342ca488380de44ac03b487f800a0d3401a48778aae4352411c33d104517fe2ff8dcc9047067c39142a182fa0604037429f85420a7c411887690f3204c493487785de0a8414f80b700dd21d638d876490e72d7419b8b7290cb37342a98dd290ab0cd41828abc90a71d841904847a072102a127c207049d211619b87229087475418b483d8eee1d943c2872b0d350d7e02183050dde40543e087b506bd20ee3e08322905708e4414c1db032d209e17382f5034e327a412c511032a065c0d3853920e618c2411c077080201ba410c2c1043d16561cb8594903f065c8978192902b06b40ca47ef85821fba29bc8150a6e259c08689fa8a6f044c29b481593362b3408389f286970d2c195480d8e1a073488b818a8ffb19f414e86b88a63067c29847f39b9a155c6ea47f184662a8c0ca47ef8586065a3f4d0010fbb033c06247d18da61a123e2c1a903291f0e1f4880e8f5314442d885730d091e6e56389f1019a24ba3bdc77b13f2032c49b479984b203f23bdc0d1019e245a3b4c071054a01ca193c935019a27da07dc0fb1269070619381c10ed11dde10b82111bd51da6193854d07f216b42e8469b8316054c10b8dea8cf7062c468876289df0b4437141c183ea15320aec15d0e2a211a0dfc1c1037e087a127c24f1b9e13bc6eb46118f6a183e38687870ed513be6dc821709de147c33d87b50e1a1e1c0c58199032a08948008dc689df14643078519042e0c1427787b50f621ecc38687871012062c5e181990c22379a277c21709dd0ea665983830f6a0ea40f6467b842e0c5c18a8381065e0cac194841b0b1a1f5c205458da05a1fdc0c5818d0bce06640d8868f0326295c2c645c184261daa277c519062e0c541c0832f06fa0dec23583cf0786460c3b2882f031617940cc8639032646b42a6424f9b9e093c6eb43a98f0e1caa127cdb9049e372c34d83a9042e36bc2e083150e461ed43d881990f0e40fc0ca8225047640045f78dec8753060c2128b5d075213bc33d469b8d3614646e9424f882a36e4127851f073a053c23587691bee085c20687d70a5340b480b87f703160c5429485e48ed3147c2ad8183042e2b4c3ba875d09da1034401866905121f5c24e86a5205a405c3fb88550316063418a85e50ed2079419b833521d51dd66f28565881a13be19a8b72849f372c28c8db90306085c277824f09da15940ca82252002) (ReplayFast.packedGroup 6 0x39d41888e7e907f084402d80bb107e23947138d731c620c4619a81b9062123963c0883c907f3cbc8e18e2e8e971d2c3c2481b8c7610a411590b285af1e14104405b85ae016c79642d780b60b5c78d406d866a1efc3d9806c8fff10a41158a1c85e739f428c8e7e85af016c75c805b05e63d7c10a856305ae1dd67ac85191eb5168e246868a8ad3153c80a4507842e158a281c48d06fd0fee01f901485e70bcc02d8eb885e7016c17943bd8a363d62179c51b1eb23cb416bc09d0e1a1e1c1798f1a81b30e042818320813b0cd43e087b500db0c84361917280b7036418c806d05ae027402d8edc813b0b5c4bb88e515de02ec06c831907f6027447c42d792ee01b457780d9060e14444bc82d71dbe3b1c77087750a9e338c10a881b100e3b94404826708d620fc2f342d792f225dc2ad851f0a4201b457780d9060e0b5c10888e91e6a1ffc1de88070e62043406342d795de3e247c5854f05ae085c403880b20c220243ba846b0e1a205c2f38f8f06fe141c8528569075e168a4bcc8e50176036473a497781b23acc06c8f150a3a01b457780d9060e0844474896d901612e438682252282062a47ccf8701b63e2a04ec8f9013a0e7479848f9907a16f618391ca87f73a7474f80db873a23e2036c0d91d66036478a80d911ca02ec73a88e515de036418c8307107a1efc82087070d2e00fc21180db17963cda02dc39d1552053c2de806d07f6133c02d48ff91fe3f6428c8fd691ff146c28e8fd491d3261c79848e581b2389c06c8eb30f0220f478a47ff905e1d947598bc30ffd20f6108876c8fff3cbc28d8f348e571e143b28f2f1d66146c1088f350e560bfa3d5c19704ae064a3c0c4250f7e410434a890a8d8b07f438b4421a2aa1e021a0c30717ad051e1d7804e81b30d0418c80d9028e0df42358997066a10841838aef0d8a146428d840d0fae1f8480b87f700060c5c01f8595100e1eac7368e69042a15842f347ab8176123470e85511c451b1670d8ecf0176399c20682dd0fc11a66806890a88430d0418c80d9028e1084183818306fa11ac20688f90fc2000c71a803f01763a0a210c51d028e146c18c80d906fa11ac4cb83350682060c1838e2f0176108401f8be48843060c7478eaf161e1eaa1a0c14706f60ebc362837c828f051c47f852107020c6406c830715de1a6442f84bd062e4124211842508420ebc3da87b1007e1ccc81f88090b2a103435083310ffe02ec7368215018e0d0406247ff862e1ec481f840d10121ed4399885f084210942118e2112f2085406383418bca126c1a0477588f61544403476788d6414234ccaef073a0e041838699062e1ed43d887b30e1a000c404803f0ece02ec7418bc31cfd1d9e71a8bc31c611a661c084250d310dbe3b386a0828f0dbc19a8337065e146c1c0831901b20c1c41e87750ffe051c18b8d110f6a02ec16e8d168fff0cd45778307232602ec3ff8e8e91c7032405e48d38f821f8434b483d86de0cd4577851b07020c6406c83070eea386c05d8e670fff00fc82447758702470a2cac8e31cbd0eae34a831e86df0e043ba42a7884a2eac4764147800a08444bd831703321ed401a873301de031206cc09d073a036c1d5836f0a360a9c0a3837f0b2a0cbc06c87fe8b2b11ac1ce8381060e2bbc18987ad0f621ecc806903f0a1e23b4204841b084620f42ca848720423db241ec46b07020c4c3d8903f0812106c2a8854f0b2a121c7bc40d9815a407c16a809512ee0b3c26980d902d5051e153851b073a0e041d7814722d61ffe5778337066a234c6b341478a360ebc1c0814722d516561ce80050a221ffc52085951c6223947b847ff873a0014288854f148238cc4748f768f773c7c2d0c54f1e41051e05683d5075e0e04002832f138600cc2ca8199028e25ec2d0919286df0eac04e80db107a12f4153839d07020ebc5a387bb1a7618b41b78d6a8f771ffc6a6836f8a9e0dba1d5c09d0702036c1d5851b0f761d9c8b5833712930cd469148e38176384a3ddc4bd0f76146c47148e98b2a2396325897e91c7238c1d7838122d5238e1ea83af073a0c1c577832f066a270c7838f090b2a153c0a3850f12da386a3ddc3d703ba407a1d5c09d073a0e0406d8aef107a0a9c1d583370eeb0c4c3d6900d06421d9e1d784bc87573494693854f0ded0a9e1eb84bc813b036c1bd83af07ae16f404e851b0a3a0a9c76c88e51aae3f247e683ab1f950a9e28e851b0f76239415347178326065c12b81ae854f0dec1eb83af15de00143ba833706421edc8068717205a1d9c0cf82a68ecf0c1c7fb87671fe91dd61bd83d7075e35846b18b591abe153c190877511d11eee28d851d06f60f5c1d788e51e02348477e8eff066e153c2dd832114a61dd63dd8199197e410c849409d8b7a036c41e809d1e591aee35d854f0aaa3c4235dcf0f0aa23c4a04ec37b075e34dc19b83210f6e1c5c1bd806d013a023c88b801a8b7b036c1bd83d7075e238c28d851d0d7623945778775129226047ea8f871ab2067c2de4981860e26224a4cd3106723cba3bac3071a363b7c76e8edb0a9e252235dc8e30a3a036c1bd83d70a360df457788e50eea0df423589810d7615946b3498186fa11ac35d837b06fa11ac1eb856511a7234c6b4477588d61dd2472c0ad00d9238e06d883d11c50eae19c819f07560c822dec321042216f2471c37b075e)) (q (ReplayFast.packedGroup 6 0x27e24f9ce3f1f3e3e9419a8a97042e1ec4391903f03322fbc0ca823b1f4d25d61af8e4501763a441af805b1f420c1c497464393e627ec321818306d20d7c183800514020cd4501851d140a085c2b783150d421ed41da87330e1a000c06390a5007a04cc0d88d8900de25d40568d48940b0d7c7d84a0386be3eb2500c35f1f5a14647d549fd8a3a3eb24fdc64303060c1c5ae8699009e1f841b580028f032e244ec46438f02016c1af83691f4214647c188f31f3d0da61b4835f00b63b2c2a986430b2a010c766847912d63b1a321c35f06d23b3402d836906be3b2c212919b1d8d136612d865e86d3016c1af83690c863e0c26c86e79c7602ec74446438dce0e0c2a989fb06be190c78d49fb86be2652321c183060e190a4fcce4301763a3a1b4c36913e70d7c78a43698dce0da44f5c35f1e351b9e1af805b1e3113660c184d88d3310944f543698706060c2128cb323121b9c3d683690d3127c678e851b1e4527be7f8851b1fd926ee73280bb1c310d7e1af89bb1d6527ae183850f0f7e4104485840906d240524f1c0bb1cd9275e70a80bb1cc126060c28980937726ec4eb49c3817639324ddc185060e26ec49789c293c338ac05d8e789387270c1af8e2713bb02ec73a49c39386275a472c8e51e61270e41e84251376061418390410e0e10241b689c293b7040405e42058eca1e140c5914304092766212883493af0d7c79649cd8a9e3d42471c10111c5271618383b50111270e18389bf842226f60c2896c93770d7c02d8f2a936f385c05d8e629367061455e499b82ea05dc06044e98b1a2b6a216c33511d90d7e274842d133626cc4db835f021526e675e851d1d810d7e19a8185060e085418a87b50f621ecc39987871012143c06390010412179c2ac829504de0abc427879106be09d24dbc5fb136726cc28c842d1eb126ce21684e91eb5266e216805b13363bc24d8c7330f0e1caa4cdc5fb13351cae063810982120822216c185060e10b439589a3866a0c543d887b3207e143c20683670d411cae2168185060e268c28c8ebb135e1cac05d892f1cf926be47c8b5c935b146428e8f66934710b42748185060e268c75e89ad1c6202ec49782f2935b08545ae89a5a0821db24d1c4e9133b3d9428d8f6e885b13a40c2805b060e266c19a83150f6a1ec43d987330f0e40fc404850f081a267428e8f53042a031c80082090bce0a541578671021a09bc2168274933b13a402d8f4e933713a402d89979e9e14647a645f19d720ea610883a889d3061427485f109b3010c26c4989860e46e24b2c3351e99249e49390328be317c402d862d1d6d17c602d89870be11e0602d8f4a8be3016c2f88335062a1ecc41e8eb68be3016c7a644e9830a016c18384e90f0217c47318d750aa626222f8c05b017617c44b24989807a40524b2cd811de2385c1c691c28f0313a44c4862d030a1e044ce8781132e00f46bd851b1af11e0602d8e788be306142fc44e9830a016c18384e90f0217c4731478189d2156c0c2805b060e02ec3c085df0a3e17c477889651c2e10944aa91108f0302ec274818500b60c1c3c0833513363bc44788e168f0313a40c2805b0bf23bdc28d8ef289d3061402d898909d21e044ce8e7889d326240c2805b000a39e42a984e89313268c316898893470cd405d818500b6267471588f11e95262602d863d13112676183899b8aa60e0c8dc499780b6265c0c284d8932f3aac28d8ea893133d344c3c51b1ea5136618384d88ac73b7428e8ee082173c0c28e8efe80b7042c02d8eb8877b3f2c28e8fce80db390405d8e8c80b7042c79683bd00b601b40c1810b060e261c3b28563013a1ccc4c48002930f060c39887b30e0e013610b804c8ac73eac4c385191f5901b602d83bd0622084c0c183070e621ecc383804d818e013418b405b877a016c0368311132d016e02d8563133614646d0499b80b60ef42838da28ac7016c2b185191b25158e1de821300b6158c6ca43bd877a01b441e810b1e350ef61de810b1ebd0ef608583bc933314746cc49938da61a32085c99302163c524cbc05b1b11264e08583071326146428d89970b022bbc4cc803b0df24124396838d20663eec10b8ed0933316544cc82170ac63a4405d8e449333392405d8e92932f016c6bf8da30a0e36924cace25017639ca4c9c10b06de3c724c8c38d2095263e01d80029313085c852804b018d261e0dc90a48e0b0614183870492ff23b48278b5c92f71cb43bf410b92fe1464085818500b60c1c6be8ebd1d660e3425e831712f61ecc6dc850f07ae153c75f497f92fe042c7594981807e25ca4bdc307007225ea4bfc10b12fe0dbc18385811c3602ec733803b12f525fe085897f06df0cd41b7497f80b636124bdc1852092000c4bcc3810fc2461c1be4977a05e0822188c2130ed9042e188883d20821cc40c2830704221c1c085840c91cb147479a483f871a45ca3c0ce7d0a363a0a188c3110a321e0473a80bb11ca389a3f5c84f0fd611fa3c0c5810e5602ec2fd8e7c8e5738bc2fdc3350acb17ec18a431180b60c44290851b040e105439580bb042235dc0e385651cfd1cae02d883f1c4e1e04395483f842216040e38d731c6215960dc8a6686230c441be837b08d60ebc538883f1cfa159473a483f80b602ec41f8e271ae60e3471848f9a08220f2188c05b0702084441f8e7d1aee) (ReplayFast.packedGroup 6 0x1c9e3f087b5081a2274205458d8b1a1c9c25e83cf113e0c1416e86890a9e1eba393c58d06be156c0c283050dea3d742a7880b05ba373a2c6cf4b113e2fa418282dd0d12156c4e683dd10c9149e182838d0372149a238c23b087a11c40ab44cb84ce082a238c195154203aa229c9731152227c3c287330e550ea660786e11c3d0e7e1828990849f08548238cb281b7085425c404d809a036c75c4223873e22ea08fc385124d04264d68a90809b036c78d804d0752047c50f82130bbe1c9c01f803b0086093c1af89970eda1cc429480c70efe0422026c3a9144620c4109876d0f661cc406d811f143e1c9c7ad85191336013406380c5062e0c542f3849f08a60e0419783ed0dd60a541958329027a106c1d7858d0e9e1d4c3aa90670efe1e243e788590f4a0824800915704460e3c35284710cce132a393c7270751288e38687870b811c9e1098183060a1c1c3b645f18aae202a08fc0db0752084c3b687b30e62047c50f85df0ab6147c6e7835f0be20014062831501de03c419787251ab9047e50f8a2301b6156c03c85df0a3e084c0c183050eda1ecc383803918ee36447a586e10e4e29ec08f4a9581e20312548c0431e3126b61af8dc6933b26b44ce4a8b80863d4a521ca431e9d2a0e2a989cc94ff067c0a94a798dc20f3c023837e94eb0c144df4a2b94563d02536c1830e0e20f21e4c3db07920882509ca131eb529066e789fd86be3d2a4fdc48d029d0ea606d83a90a363d7a1d4c0db142627ec50f89fd01b63c6c06d830504220ea470286c5148626f24fec18301b60c140208707144620f44fe8fb09447060c2a983831411287e06d89f293f7036c4f98a1313f63c6a509c51d1ebd27ee06d8305042227ec509891f1379284e06d8f5c93f71bd47a549f380b63cf2376c183060a084c50f45f9894e1242274c183082f0c1450940db8bf2146428e80db060a016c57784e900821bb420b8db91d6a1b143bb8ebe8ddb010401e8aef060a1bb420b87650f0a27ec2e089f30d8a1ddc79049fb80b6085c3b68f16882f1ecc82084168ddb3c8c4fc89fa89d32bbc1828a130dda13a457780db00b63b2410a87e9060a000c2fe880a8ddb17e428e84e915de0c1402d8a131dd913a657785f901b60c1400187070df241241c087e10a3a105402d889f081a0d74274883d1f3113a628e82070a32085c274437386e60c5a2fcca2317d21bb406d85f91ba60f745208a438aae3db2520ca2d14451f6e1d78e7f1ba611e41ee840d1eda155c54587da947f060c3804a3195de000a376c6ed01b627ae0208885860a2bbc50947a9886e0f6419647778aae143a376c5f900b6036c02083051dd2060c38385f900b620f47ca469b891a0df21b4c5110da61ea434283d9078e1abc11040db93d6036c1b48eb713d6036c442836986be0da46dc452588f6201a1b4ca3106be147428c87731bae20bc3b28369040e1ddc34d85e5147e14a429287d715c210342ba86ec947f0d7c6e84a3186be17e46e94a2f842e40ca06dc9eb01b63adc442c9f91e31036e4f580db15de28bc18284bd113e221472e83cf00063afc01c8d7d0dee053c2aa848d1d8928be2fc8ebc81b727ac0c18305113e000c01c85f90ee628bc28e8773146225d406d8d88946320f47914a2f907a3c7a40cc555103127ae02d89eb1e7528ae28e8f4493d7016c4f58f16944717e402d8f40943f14a437c45f98bf2154c50f8a2317d2273451583dd1b9917e639485f9143e016c7c88a2d95de2862515c5f9143e28a65778a291e31288e2fc8a22945301048c4490d9b960f5c4864a1f943e12f42fc8a23079e1682511c05b1e2d287e5778a1e849f093c6b64a1f9432016c2768eb494370c141c680392091286618288a90a1d25e61828bd7113d227620d846b06560df42cfc32f0b3d221601f830517ae121e4bc9048890322142438481113928568a5837c9427000c44f41c18382198a4f9c24f1add17e60c285f913e5284618290488d8b0f740ee911300561b1404b4a0f8706154c625402b87ba0774889809700560ca2506c479204d0c463d9831094170464068820a8e931d2408c4849a176106c4244a098082312a3f4c85f062e1ed439987870fd1281e213822b22a2435a502d041107122161bf888506f910c6218834a94070534840840c94031dcc3b649fb80b63d121afc94306bd27ce4f989fb1d6d227e3f087b5113d27ee4f9805b1e7627e6454883c8687423465c834293e712f44ba89eb079e268c75f49eb92ea016c75a49a38a9e1a260c283050d1226ca4bac77310791f26213846c81c744240ee87f507ba038c04d47af99060d7c6ea46f5800a0f3c370837b09fe142452083ac8c873d1428d8f3e8acf08ac0af44e7869210c41954059837201621b4c6f516ee104a1afcb6f07a20ca42b3832c80db2a140b5405b86be01b476684e700da0da41af805b1d963b442ca85191d8e3b3c4d18a9689cf27ac036836906be3b4428c8ec711e63b3a036c3690c8625d41af805b1f3a3eb428e85191f623eac7c2821700da010c0c18335062a1c8c3d787b50f6206643e487330e1a0d044049033227e367c273838117363ebc4f98de317963eca4f9d1131b6125d6321836912e9268e3d8903f04a125d60c1835f00b60c1c4ba8f83125e1b9a4bac18306be016c18389750a3a14644f989a312ea14641af8307125e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a03dc00500f61a4254fc04d0032121c53d82110c1e20c40c283051ec231dc7ac880b227e3d7c3098a0b0dc2280253dc4871d7128a62ab8f5c943f396405d8eac94330b4c37249bb8ab200724b6c4790aae201a423c427108e455a39bc4270456061482c840f0e6e1e0c06b8113233d21fe1ce858a8e4f08ac21385968def1ad430244878032121c000804d060a27e475e8c391d8608ac213911108163b043ec861310663b140af8ebf0d121b846dc8eb70ab201044dd46898d8a1714274461380124262243c613090e1a2418289f906be1c9c16e8db88d77085489f407b835a01ec3314689830a27e475b8ebf0aae2862309ca7b090e061418289f909c724bc75b448793f222721e0ca23113d0be60c28305007e0b7424340dd8d52184c54c40d38d52182205ec0f101a901ee06e887e803b143c820883508f2010c1e04019809a002400e8019145241f40c284e3141500764b6801980120134514907d0dee032405e89f90d122fa444f851706be0f3c38e87330e76175c35d807b05f210c400e80f10032031410a84e71e1501ee62a85551899007669685551a4d00660c2830501e21bec19e801d018a00640cc8a1f00f6034c0ca46bb93f21aea53dc3cf17d128a6514804d001229ec514896d830a0c1475c821112d929ee28b85db14011cd639a90009453013400486890a2e176c5148a7993f23ada514c55913f23b1207dc0c9002203c407d4a1f842208546e24a0f92f64002505cf630aaa3d72504c043007e37f2500cf4b0ab23d8a085c185021527ce7ab85551ea11d1e82b8f72886f1d1c3c18a0a85f3278c194832d06fe0dec21b82f893c70f0c1e682210732120c1be49bb88ee0614001840f0f9a44724d6c21113451bde4cb86f6934b0b746ed49a3934a10322bfc2110afd0f0620d83c106591ebe05d8e868def38b44ed899b134638e43d781850ded1ebe5f485550f5d268e0c28e39143215644f044af895e104a4cdc04d001241f22c9c2e909fe0bc413f8592932f02ec23849918aaa38e20d1c7b30345260e02080028deb118420945a1842e260a000c0010b423c6a000c0010422183c2ad89910dea16840c1830516aa3d722d0c991132e2fa41e785a09323266c78d899b132226b47f5854f13450a7e14f8218935b154c4d1ca75000126464cd8f4b133626441c180010422183c3da8dcf06260f748b4499b97d2265c4cd83dd0b4300040c185a11431266e4cd8a291bc1266e4c88dc6932f27e400049918706154c0008183141125e601f814d0fb641624b5cf570bb23d4a3a4c03f029a1d2482c41278c92049c2a581ff22c1249e74a80bb1c951f6e39b80d680033ae4000855b0dea1f6c75f48bba07e2e9a000c0011d723adc2a9838317d221240208ebf07ba36e244ece5d01763842000c54f1d720c1475b838319661ecc42480010eed181e2eb86068fb7153c51647af879e3a0405d8e328ea70f3c3a947978aa23de238ac71510d1181e32486068f130ea478c475391220cb23a7c6490c5d138e1e78a790652138c1bd4691869a1d4231fc2151645184e34285b5858e1b922d1c4b10759158673d80bb1c5913a61ee81dd0b6911c623881390ac21bc426e91a888a7154c7ab41098c72180a026c05b0212114c02680bb1ced114e02d845302123c5a229c10900b6114c27485959e82146479f44e98212016c274862d0c85114e084805b08a613a41088f3d140228ac29487d704a23cea2c6c2151dd9114e084805b08a613a41088a011e7913a602d81091d69114e22980430aa60e0c274810913e513a623c837288a7016c0848f3a875311e4021855312d50136084804d00b638a2085c305125d04261d4810b08a600fc084445388a613a22b0c6f108e2024409c44e982163c6a229c4e9021601342ca810b1d9a2bbc1828453125e3b2a229c10b1d9a2bbc1af89791b750ea6085804d1329093e5778bd68217093c4fc810b0752013471643a9817639ea127c24f113e22a43c3882f0752085489685e508a618e4112810b009a15842c680bb05e5163670d85191c391586417810b009a44fc2c68e1088a7093c44f8787075244b410a8209055e22a441785e70e66031c250828902161a4422985530706212413a803d0f2e1d5409e44538ac2093c454882f075208542f28639113e1e1c89682250216114c2c6c0bb0b1a39ba2b0c24f115220bc1d482150bca179c44f8787225a184c344856110bd1636288843d0c65114e1d4824f042a22a441785e70d22227c3c3820904ce1a3c5f4810b009a144405e89b7079e268c72b85a31cb5105e16885af15b10ea6127810b009a163420b8453009a0ea45f4855307062124020863f0176397231fce3307ba36ba20bc24f134626e21d4c3a90176105a2c6c51d13c63882229ce1d017639a220bcc2b1cc61b8473543a98752385a127c10b009a26ea085c58d0216105c108824f08a614647ac8529060a061431f44178216093c2ad89f91425042e08584531d71042e127855b0b1a010c0c284170215093e2c6824f0b1a0404182874f1426227c5f482dd0fb5093e12784531eb5093e10a80430aa60e0c1278cb306e61ed40868b008e9f16340218185141d1cae11987c48b1b1634395845313f226e2229c185060a0854229472b8b1a3d2c50982151eb63ae439585190a523d62395c35f030a0c146e7803f0df1) (ReplayFast.packedGroup 6 0x259a1e8c213081a1d14401434384261d742df902885f30c3c83e40ef81de0be47ab81010ea63d22077c2f907a20fec28d8343079e0ca4196853b083603ba1e8c2f907a20fee1388b7909c61f843c3820b044a1fd46e643d187a20c3c4e043d186860f3c3058329065a18ac31481950a8216c21a1c27116f2138c3f08787041608943fa8dbf0b0a37e217cc3431ef20d0c17c85190a360f447f98efb0c5a3fba1e8c5190a3604040c283050c8e40841e883fb1bb50f461e8889108d9191e7f48eef0c5a3f9a1a1c2f90a420d0c32389ef0b0a3bd2323cf4306be138c6ea42f985f23de417c8f51061e3afc4e085851ee9138e138847b007e280a243c30f00150be61a182f91eae106c1828f4908da269444f446d87a20cb217cc3431eae0d0c0c282f908d90d0e0c2891685f3102c3f08185060a260c1af8bd71bb503be8d085968007175c487400181de000c4ca834305f2061400080ef0006138c243850b1139138e50f842308161f8428589b6898f0c1443b436b8d52163a000c36b01de000c1a189270002201c21184c686d703bc001897511390be607780030fd103663df80d881df0be427180ef0f110be617c84bd06d603bc0268009075e41f427a8f2489c703bc57784e3060a24bc78c44e381de0dac0808aef1e3e167425e8341131e0ebc6e38d890d420e7448c83371a5d0dae33580ef86d603bc0c2830509c50dae17c84bd075e0dac077804d001241f42c0cb1508df108c761436b88de03be323836b030a0be418280ef084624bc3d740ef8422160407747af8012013483e8f548c8f0dac0008f3b042211e44d140ef90be102c5ba87d7065e0cdc39680ee8b031d943b1873120821e0c286c0c714c210321b5c18512e509361c08a1482bb0b9c13d4003860a0dac28687af084a217c2fe815d049a0be45ae87d9201a10b47cf90410fc216040018eca8b0300245f58fa486d7288c3d7424d8b021eba0aec7af084a238c182824d06860d9c479887311e2013c5ae87050b020cbc19987d90fae1f8484288330e5a40b43c389e11df208ac888815c86cf10941b3836b06da29c21b3c18517460d9c207424d830a1ebc212846c82bb08ac30d86192002035c126808502ba191a3d7c0010f5e3c5a19fc305067d1ebe17c8001009a00241a18f47084e08ac88890991e891086343883322bd000e417870d0e66060c47182f90cc20c1485282171786179c063829309421a9442c8755027a012c00141159e7628347a04111884a08ac39b810f022a0444210919e821f109408784088a4b2df430c434393360be617c83430f5e0d0c2928e38944710943364525868614940008f9b084a2bbc182885f08da16042fe8fa88a4b2bbc29284250e0a2d7481f897f065e0cdc3eb872d205a27840278343060a40c42c0836b1df52786077885e8fbb0cbc31c854a8a4b0d0c2924773900211b425c872d0fb90d0e17c83430ee62652403ce8b017638f2061c17502ee030a3b9c77306860be457785ef13c11dce3b982f9068622723b9c80715de0c14108859d0ee61ccc38687870412143c338840d0fae405c18b8315065e0cdc077480786860be43f4c0011cee02ec7144751847207640cb466d95de11b21a1c34315de0c143358b5d2082143c2c085591e3119ae0008f1686872bbc1a18305084a2d7481f87d910661f843c3866d0fae405c18a832f205a1cb442f88f310e60324026800501de19ac78687511a5519b6115919f0c3619b4818466b90e6109442f8b5d0fae1cb48169017062a0cbc07788f301922bbc0268009000a19ac4e08f0b0ea234a2335cb5d0fae1f843c387f7042a179c104866b0cd2201a077c381000a08440a9818d018a031c0cc81b100ae03bc0998077006a34121a1c2f9068611be0008eb48687000410887e90c1e20f43f087b50b3a1cc4206840b062a031c062847708de107c1f680cf068526c651187e08ba3152c0ff85d085f30be47938aef060a24bc7ab8ec512e70c14108859d136225ca54fce0d0aae380a2cec7b50fc216722bfc04308f2103a292c0011e910be629285550ab215fc17c847b15de3c64790840d097a1f841eb83411b8d29ee57788068aff15fc13882f908f62bbc2928555081a1f843c383410416089475f87f51b7114965778524931f0c144c74a418bae192430042f988f6103481f8aef00020c1453d800108f6103481f8aef060a290400084bd07ae3c5c17c8dca94f7276c8184a41930640c24edcf490ab23cea4c1cf490aaa3d0a47dc42508ee0ecc82d48838766401a3e6c47b1fbd1a463548586890f0c143f087b51016103406ac361062d000606a80190d223c6424380c913b6000478f835f1b8e3c8457783051ce6227c00180391b12053c235848d081a3c9c81f88fa8d230064243856187b628b2243c019090e3c6462d86e0890f0064577830517d2227c1ee89831b8d0dd623c87e10f9a46341ba40d58032035444f848715de0c1478c835f17ae371a243c01913290f6e2ab8f2081ab00645778305125e265203dc5c50a91006602680010032121c53d8211060a001441e87310e722a7c03d85610192209c7b08f5b18ee34dc11580f1056e423406080d5036204cc025841b1b220cb4195807711060f6c1a482228ac300042438a7b0422183c41e8185060a3d6c2b08691101628a48e58a408d2331dc34486e11412)) (q (ReplayFast.packedGroup 6 0x5ec3d7802f0092029c0ee8092814f1644284850506aa0d6c27b818102f60f8c1b8888710d622cc4578081014d01261ad84f70a120bec17483e10092077c0c9819906e245da3d7c51706b61ebc341c7dd09ee05ec0be84ff0922123c34181288fbb141427b817b05e214241748013028209ea3e6c30d00161ebe0008c76805f06040bf802e8c8b339c32247a183e2065c167821e86e70e141b9445f88be0d523cdc32f0a951e3e5a180368f1311948bd41f1832a07c40cb4781834a07540c94169859603a40b446a38982199c366885d0d4511f623e8ea30f9a3f7223ec7811fc211f4752478188f211dc753447f8f4a1fb423f477d861e144c2c4858f09660ffc1d2477b854a070a323c40107490516446800a81c30b2c08e84d3095205ac0a280e0880f101c32340e181c2002a060c0c118b2084461b40c1844a31640bb8175141e030212ac25510411dde18587068ee71aa454c868709a2128c248475385fe429481980c70bce079414981bb211e09ba3a2c1db16ad1cde3bd879a8e4f36dc6fe847d1c151bbe377872708f211ec7e347279fa611f47e246ef9d423a6c23b8e988b5b16b47388e6508ee398a2d6cf0508fa11ec77843f987f216b48d64459884e0fee1fd80d68887111422184590651092614182488ddb101c2e9469f8f1e21a2124c2490f3919ae3be88688c8f080405a4643859207d410f462b88ca195a0c1c18310a918a625188d08bf30a5c10c44dd89ba0f9a2f8cbad09660eb22dfc0391af901660c18058888f130422345b1861217c22cac3090eed16161838706886f0c24377440f8616103a1dbc6e9076d100e4e18e9a8007146c00142698a3629020aac0411171042e28c815481ef20bc5e140ef842219ea044c46b026101b603688f300da03bc4d78eba80db01b4044810b01ed061636987a9176617e4343410d83fe100a07bc305086e04346e680f71ea904360868437030a09a2271c5d909c50616330830d01de3d54503896b1ea60614271c51d0c15043621b83051eae1c9c0864437886e0c142718dcc886f09a418680ef086e06163628f4f139a000418281851a6a0cf44d94185830a431c6c785271d6d10de1868bbf1d6e10861e08f5284d303bc7a64115853209ea044c06d01de0c1421b82690112099c1388f3f030a3d1c7a484270456281c41a81151e8a1f6435485d9084110de182843705ba1f8412882688ad31aa4342443784d2372c75a8305011209c47a480ef1e7e099c02181850dda3d1421b896d1e8510de2ed81dd0da62db44f4426980da3cea044c479008606142bf901b086e4162036c06d01120c14271835f1b7203bc1af8dd90ad237442c285d90c1614741344585884e08ac2cb8dda8ad30f046eb4089860a022401f873700da3d1a044c0891d6913b628e9098811301b404485df061e3d1c213822b0b2e3d242ec8517145606141828211097a24343b9408980da03bc0448f45140e3d1a044cfe5108e3f8a036c06d060a138c1af8db9089a022223ac33d033e2bca226c30509c5022604483c106be0c3c6eb8bbf138209a60008269007635b434f856f1a1109a60c2830517e61b84134408981de0d7c18284e31ba101b675a806d011200fc6e5408980da372c0c283050df240b416e87e120920e04206846b06f20ebc04481cd054f064c0cc815280db0c3c07780011e7e01b401d8d8d218e15bc699406d81de3cfc37687510202032415381dd07ae01b404d42a7861e3d145df8185122a13b2134cdd50ad2374a088c54f1ba5043e1a6854a81ef00fc39b40ef81de061418281110f0203dc7aa80f7060a03bc088810f10e63502113c32f11e103de07b830501de06143c0822710e634d2113c0f7060a03bc0c28781084a205411289790e0a00ec75b8dcd089a363a07bc0ef084a03dc28d8519021e089c4398d3b08ea3462113c8731a7d043e0778815044a470c3828381021d03de18780ef0a4241f411390db01ee08a64398d1881ef08a4439858501ed08a669f83371efa11ec1534227861e41f407784250a42004440a82250b2e03dc86d8f7c81ef10945ae87050fc23b141098c8f19261cec38687870316063407b820903ca089c11482690f411136056800d084a2d7442f8b750fae0e04197902d089a437c01940f781ee082a258c7c10fc212c2087c37d08d6043a258c4250d2d044e2ca851b0b6103be18284b1061a03bc213822b0b2e044c2df857f17d63d5a2dfc4270456165c182818512f215b41af8dda822703bc21384b1060a044c1af87370afe2a2c1e08eb682270c140c28427045625e46eb83c1022516c60e085190b2b0724331834d035a13542a5845b088503be258830509c603bc2ca8185060a24bc7aa410d9efe04347aa459581de12c41af8dd889c70b7444f44b1860a12c427184270afe3cea271c4b1084e08ac2cb84e31e9215b61878bea89c712c47a288471d6912c60778f4687f742143ec840881df042c077410d830a26ea077c0ef021a0fec75b83c1130e11b62ed860a87f703bc0868f3a87a306b43ee410d821a0be41af8825044a044c44f83438f0e170a089c185060a227c5eb8db8821b0c3c5f5852105f214643218eb5019204341098185060a16546e5803f0ada4122086c2130bb61d441a1810d07a21652086c267020211ac089810d06fe0df434583d5096241dc0b5917d0552) (ReplayFast.packedGroup 6 0x14cc2b990968dff299c370c0bf1255126e24d89c7092e274224dc49f09362d8a065c0cb048a03ca162c2c502dd1b6626f816a8c8727d4862459387fa05fa032c40100c9142637584990976199458e45058636033c21744ff9d6a3d040dc8d8c89ef3cfc7a085bb1e8513be24c86a680ff01fc33c80a289030a5c161817c80f7146403d445788463902229cd1d1292346a227c91906410f1e1e3817e88830c24443441f831a42e418a416982d205b220bc29d04f9104e78a8f3904e239d21e4c2111d250e7e4ef812087171f3c3854389889e1e921b8c16101cd0da602d8516835308ec21e830d065a0cac0cb81950016009c0d48b4f0a8625cc20b8634835313cc23289730c6a16bc27741a5834a06a40be4359896a0aa485043558422085c6a842fb8bb6264a17bc34d00650bc622b843e85d3415c2298746854322b428b4279852e05f2009c0130c850956009825484b3004c3d042238026088a110c01313c5087e00986d8843b004c1e441f980260da20fbc0130901071600986e0837f004c0df41c3802607da08dc01302350606009827882ff004c110417d8026087a0bdc041146105c60268eb280cb01940fc4141972e2e643338b28825b0c1418b90171001029e0b0900f00ab039c12c80fe80a3155c43540479506290a017c9191215004e017814100a2011c6308013070200040538cbd026a336a028c05100aa3184009838102f605f4095837f0002029c1d78cbd237a336a017c1410ece13dc282812d088231844bc82f709fe0ba4000892f197a104c017823d0e0e33841158b04805f01446308001000a00bc5f384ff0a0a104c497830f00260d541c082f702fa0bc486d8995043a299c024804b13410506028891700a904b60288055002605ec0be80a702560ddc194832f002605ec0be80550256011c2c18c6080ab04b402a4135866a1152096cc2d007e2fcc6308051026a261c00983550542250c1b8812c826b00ec5ee405180aa011c028891a80ab3184009838100910146009850509ee06040bd817d0a1213fc1d2835902820014037401398c225e417882fb00a2011409a8013029a070c02a40138b26004c34d8c2c826b164c009869b185a014401d8013060a06040bf837b075e04d46008943197a28c43e08321065e0cdc19a8bcd19b606b401b41358026263c4bc8135084a319a09ac01306fa11ac028803b121d01460288bdc820710943ee4051830205f417882fb00ea00bc49381c50206164c009830f12f2146417c8beb0dfd004e41d813510de0c142c9866112f205c4009838507120e2c5dc835900aa28c43f08ccb08161034261841f08fd004e4bc835900a2015406680cb060a31dc0098c5a80ab0154475405182fa05fc488818102fe24a402888dc80ab06040bd817d00aa25bc02888ee80ab06040bd817d00ae015447041359076164c1ac813506d60e7c63f413586b220ec01d813508330e1402441358a0a13fc20c803b030205f446881351312239a1b5c51d06d520ee0c0817d10762f724b1c427121d23ae0c0817b02fa279c4b1805311d526561088c468f5f109448745938f5e164a497c92f192d263e4a18bf2930f00344c38926922f05ec0be89170255262602a898c930f0d5415049798ece30424b9c5db0c6525b601c838d08a925ae109867a92cf0e0c412484b807a154c425494d807601aa096c0450a0a1424096492f8002326a493c18102fa0034038490f8616243a48cd00d0fd11d9e3b38c5a922f12342c9402f830205f4150802f00e1243e486840891e301ac89a483b86b201d2265c3071075103e47890288027103c035846b0f0a132c00947af8f5e31da3b3cc770ece1ebe0008c608ecf31dc0bd817f01ca039c20d82250ece1ebc487476782f605f4094812b04ce1d9a48ac41b221d243e009846b008e103a486ca310fc123c603587848b27164c0bd817d05e20ba452f459389ee164a41dca31107523460248ca68e0f10942148ce08dff316c6458c772272321a341c32114621f02053cc610002029a1acc2f105f6070c4688359030205f437f435991a20bec17881c3030205f403882fb05e2070c341870706b1238e00385168e0f0bec17881c5000e41e21acc2fb05e2070c0068c61008a040e282850906b21c1c08148d186aa31823bbcaef0eed131e57784c6867f2bbc19f48c995de263a380caef0e0106de57781b6803b2bbc00e45ef95de17ba3e4caef0f9116c657785b091732bbc4bc439f95de0e7a459caef1435165657785948a4f2bbc293469995de1a62457caef13112276577901291232bbc4e245bd95de16f21a0caef0681161657785848df72bbc37d443795de10da379caef0de522365778be08bfb2bbc2fe488795de40521f5caef07d521de577894c88e72bbc239486b95de272a42acaef11910e4e577839290332bbc40c484795de269a412caef1895201657788048dfb2bbc37e46f995de1be2410caef20b1202e577880a900f2bbc818480195de20023f6caef2011143e577850e8fd32bbc83047dd95de2e8a3a4caef0e911f4619b84548f9b176c3e847af85e20ba413d4707978a0cf463d458387021156577845486ab00bc17d82f10385029e00c8c9a80d72bbc383404995de2842017c02f05e20bec0e2839d18dd00be0d883810a1213fc1ad83a3074a156c2c1857d00d630e43e680450302))) (q (q (ReplayFast.packedGroup 6 0x2ac2e981db020e065a0fdc1fb0af6425a0c3c8971136061c45142e38daa1b5c32e82f50ba50a46186830f0dde0cd423e426583ea064a083c25b03fe08e4055407380e60994039865501320024003846508d2118427984f9061a0c3c0ff90970ba602ac2bc857b0d52123c0d781db032e0b3416585b7026225241ac82d5113621f40a288b5118e015c0838d7684ff0b2c09842658caa06540c981f5059202aa039c0730cb2098c117c25b032901ce1018099000e11a4230845b09f2192c327919d045e09cc2bd85790552449c35c807311321b4c376422f89f246742798515061e2bac11786b9091e0b8c154823b04c909ce43e8871017e228a132c009025e0c340b58707079214dc1248211118a3c5c2128f1a8493084410b8e48845f145457586b10026064c0acc44909e613e430686610a2a0c3418781ff0ba605f4369828705920b0416585b70d1a252424880790202056411788d509862252117c4e509c20edc260888e82b3002400388c5028a23340ac887084371ba484f4159819a1b3438a815884070a8c10d40aba12e02a635a817c814b1ba484540a388d2099432e40998132028c2ed80a905de0bd4055865f09f2029435e40ab814602642f9907c8153028c04c853320f9028e04c860d015609242eb861f0c3a18840f182730af202a42e980a305da0a74154865f089211842328591040604f456e42038b2209fc4d589cf13aa244c4da8241037a0ae4067820310c61e2c117427f8b2208fc05f8175129e257c4a8894507da1ba4260849f056a427a11fc0bf12b104f649a8ad313422b145738ad102ee127c15c86e909820fb484f40a38152174c139857b03c602ac35c84f9095a12d4135865f0dfe1ae425684b5014628e409e8984837b0ae4368413d817e248a051c2730af215ec05186b9092a12b425a8573047e16442ad81e50c561ba409e828b030e09fc0ba8057037a1fec3cf82b9017e24f213fc28b03ca16444d589131256273a09ec9a10dd208fc172860d02ea0a4402b8417027a040413f8937221a21a456f84bb20d1105e374823f05ca1d541708417126d18ae57389d5017e257a2b9cb6b0b2215cc53286e1131515ce2b9862b133e272448889a9051624aa315cad305222d840ba844715fd15ce0f28a488ae3361c1088da481530bbc17a80a8849309240528273a12e0bbc35b42498be6145a04cc67d013219642f48516813319f4347863905ea0bb411f826504be098c12d90970ba615e42bd85910a2e17a4315865709f2112422d84610d72026433086750cf21e84124857115ce295458581e5030e257c5968203055e30fc1398101017e0d644ea457182ee250449d89251296061c1018c3c849324cc3ef8741049215c430a8bdf19f915c60bb893c84930a2c260857303ca111c57a86e9056a15c412445738dd224c4367886710d244340f085731492125c52845738dd21c4c2b983ed148e295c5194931856a0ae451e474189821ba449b86cf10ce24c43a08a3b146e125c49fc3ed0e2524c60bb89348e83079426089370d9e21a4374910d050a24c400b8740926f0ad415c8ac08e83130437486cf10c621a43a0910d01e60a140678ac08fbf1ba452781e50fbe2ba456a8937159612ec24b83ed02ee0ad414287a68fbf0a2c0f281870fbe2bdc586893f056a12ec0bb866a8fbf1ba415c87df165e2c6c4a384bb092e0fb40bb87a68fbf080c7698ecd08161f7c2f14933969a1ba4260898915862b2451a893305720a140f2817721152626522828b03ca2bf44a7892b82ee111a3d0c7a1151d1bfe37f898c8f4329cc5438a7709821ba41f68a6b12562a2415c861502ee125c84f467d8be614cc17a86588bef19f45a4421b84be17dc10d46cd857e1b321cfc39f0f41261e19a8b7481a7176428e80d28f1b1e3407445698bb215a2017c30b005d25ee183850e90771efc2ca452b8a9e14aa12ec2970fde07c412e472f907644fa12ec25d02f90f661e2837a8187030c63a43c7853643ca1b0c05b0015030e0618c5e836f0f641e340c381861cbc3d883170702030c39687d70e6606dc206836108d60df463646df8dbe08e4575497983b22d5a227c335089d25be11d828690ab0e0c42a4435866a464207fc0e5086a03fa4a4c5012121116611584588f2705f40c0916285b3155428742738506080c16c879304e5250e16181c2871305dc1c44255852e0952497c4650cb5249e23c840d00860c2c486491ba00225ec54a40f7881a1f5c820902d01ed246615990ff233d245e01f814d084a2eba485c13102560a6c58b48538672214c88f487590ea006a477c5d90c151d6e3ad8b4e91d72d5c11b82cf01c90b1609582c5025d23862ac8f7c91bb154c1c188ae869710cc1a548d187021a6a190c7bf0f660c84456c6c3062521be1d78a5290ab0ed442a483b8fee20023eec2b308521ef441b85668db30b4c36c475983fe095c0be45b38da616ca337c16f220605b2090c15b0eb2214420a85df024119ae37482830cde422a0e9d0690cd6074a3d0c4a1052a04f23b3c50108b60cac1f3470b85c60bbc0ef41ef8b0e07bc2c543c98792105438588a3042a397a3a3c2c103851c2e73683c9882a1c2c1e488a28e17085c4514707801204a418785ad1156224c44081051cb91a7614a869c8ae713141f4871284df05d42508abf04dd14f629e90828a67) (ReplayFast.packedGroup 6 0x4f4195858f0bbe112427c85910ab600c40c785b70132028405a80811512256c5cb8adf17322ad40bb86eb0496130415e81e1221a029442d81410d3a0bac4e840b5816a2a341458ae4816b0a4c1478a66810302d40bb8080816b257c05a895c810307fc84b85df0ab6032c5478b9f15ce2aec37584ef0496078442d910d055a0aec11e8081144d032e25b81ff0ba6164405a8a8d15ca2ae412582bd03c219ac59582eb02e502d625b81ff212e177c2e985910ab61994277884f2112185c36782ad057a08f44f6808181920202050cb93150e2b745ca895915662e3c149817704960af40f084bb0cca029204cc4f309f24742040c1ff059605f414090970ba614742db858f0bbe156c0d782cb09f2030404083d705aa0e92040c011089213cc84a89490cde05b41ad84070202020404c8b9f1732242437584b7093213bc4288b5307e21e9204cc6e90982028c04c8a8912b6028455a40a38dd22a344ae8ab90143092c15e81e11761026624c86650fd613ba040cae515a22b9c56f88f507e21422018c1ff0ba604f484b858f0b221fd40cb8a5703b605f414081af014600c48d4816f017603a2018c32b01d600c45688adb158a1cdc573831b0c2a394a018c0110656156c01880b5008a018c1ce848f0102092c03880f30e7e214405f89d309de2742040c95f129e255c48e891312b61ba43e14031828a00440188099001a0e941ad837f09260404065894f0142247446f831b010237ea065c4bf049601c4079873d0fa61d5c065813786360fa41df40cb942e2d4c15f815a814700445c98a8715ba2e544ac8b4d17022c14375817704960fa415c8509171e123c1ce84070062241c00281e701d20b840b787430196288204cca81170a241458181e7088d01c606680cf13fd019e131826b177e1972030c05303fe425c131857700ce0184224815104d5019e131853d138207aa030c1ff212e15f42bb80530ab6174c131807300e2177c09b860901a6175c32e890109f213cc051806100ce02640ac8ae515a624d45688add13421bac14a86a702ee0fb442c8713098212fc57385a915b505660ff90970afa174c2ad813d02b2257c4ae894f122625644a889450dd2199c26083ed04dd05660ff90970afa02642e985910ab605640b58173817e274a0b5c2830d4e213c844816b017e273a0b5c0bf13aa0ad433384c10d9d056604c89b5165a2c645938b2b16220a3437484c10d4e0fb44288388827b16ac59e819680cf098c03341378bd6145a090cae515a627dc5688ae7093a13241f6821a8143257c4ac86151279019e3a38943032d018615290f300c2019c01881ae80e307fc84b857d0aee014c2e9826300e6078c32c865f0142183427c84f308b6145c2ed861d0c4204f40d78121054a05f415685910ab601c45b18b6b16d22b4c24c84bb0cca41a4147885d0d4901c6152817d055a00442c8855b02b204dc038806121e504de09b8b93171e2e544ac86eb097605dc84f413782d62e645cf895f16162b9c25b86eb02ee0904067813682d71304083906902ee0b7c430895b12ba214433286a482b3125c24e8b96828b05cc0bb891c8243048415681c3028a0abc15a8b0a828b2cb415c8af4824307fc84b85d3024205143fa90fa828b20a40df41218afa1644090413d83fe425c2be848f06f6295c0cb41218132048409e89c7139e27540388106827b026409e823f15b904f6090813d017e257c46f894f07e2041a090c17902ea239a083c4c10435026604c89c709422da204cc49d093e274a038c3ed07de23f2029c1ff212e174c1318073061e144c28a81070afa014c30481e30cb2197c0f5822f09f213cc224845b013201c4247849102b2041613b868680e3002403882a521420bac13f817c80e31834004849b00e2002400388b1116a232c46688c7028a0fb433283b680a707fc08385d304c601cc23080a10cba12bc37a849509e2128c117805304c6002432e80710c4e20ac004812b04c619743e6860d0bbe06c4181830f033205f40e1828104061c1c377818914b61d9414887b3062e01ac1b18f4c80e30b2c0e1812f047605aa029c1ff212e174c083826308c2197411786f509e2002428a830d0c6e22f40298af101ca01c42db82cf011606fc87d4071861a0c3c04683e280a71bd4186826308c2197428a81ff212e174c083822f0c6e22f4064807309461f3427884af105615f40038071001206c4186830f03fe06640be81c3050204bc0cb87f502da295c3838187020a1bbc23e818914b60ccc19883350eca0484461886d10f6222c3758053101d0486181830f06ba3aa44a68daa820b235c455888111b2230444981fb0cce13140828120845f18942d581968407235c45588d9119e1a8c0fdc8ab056a23620c3c8a1117e222445b88a71d2e2292083c5150a2607fc84b85d300e6163c0838187015618220c3c263000e06bc28a830f03c6196432f81eb00621b7c27c864702fa018c155410784c6144c28a87ef02fa0a6c055860903c609ca055c4ab0de9026628a8aeb0cb101ce039829d0132098c0ff87ef02f90266039829d032a096c009819280e701cc04c85f5095a104204cc073020e08bc32f826500e6425c359817f0d521ad42e980990406041c0fd818700120c3c32e80ab0dba0bd400982cb0b6e133c09885ad118d0bd60398195020f098c0ff826b0cba)) (q (ReplayFast.packedGroup 6 0x49e28d812682d70c1437d415d860e201a0adc997035103ae28d80ea80c3265c03041598a260d82008c53f002105462eb874e828b02ec1b8414180120da209ec51b0c0d04de12b8746824b0f741944121853a17da08ec4a70ff9041e18485fc81e719242eb851b0c020a8c30340eb8356194c2a340e18a2e17a42c340dd884a223206cc1dd0135034e0dc8dd281a3449c2c740cd84262112045c08b1f32085c76440cb8d621a1a04cc0990ae2085c6bf40b59cee108c73d408b84221632041c0411e3101be185877723b100d626b85b480671a2c2688686800f1aa428e85d90c02034c12f8bc10bb2147435485df0cc20dac2c483ff09da0c3c01a808b09be001c3458bed074a12440228101023a21f41cf88ca800f00d41b584ed061e022c16984df0a3a1aa42c4806f0bb218041ff830d0106002400380d304be0a5c0be85cf0b9207fc10080d1143200cc312878c81171aa42ec86870ad212942698125092101be01a86a90bb201bc34389e50ad101be01a84ed0a3a1aa42c485d90c02034c12f82530db208b4037818103ea462a037c0d3006a176428e86a90c0208b41b5858907fe13b41878bed074a001c36c868b023a02d4037808b032d02d612f86a90bb2032c16580cd0d0d00d62ec851d0d5218041b5858907fe13b418680830012034c12f80b5006a032c34382cd019b189411e40cb852e0b040098759032502d61ff86a90bb203b40738469016a1a1c2b4829704aa12942e785c9019605fa05ac25f059a189429e91b1016a1714372408388b6018c2b4862321f1018e25284cd02fd00d606985d90a3a1aa4300825f06d616242768063010600d2031c30d061e0ffc35485d9019a018c34380d9099e033c1f085c90301036604d809503e61202031c3ff061e12941d2800904a6134434080950922018c09440cd8ad22a641298297058e026c04a81f302f9020e186844508b62f8c3118568806b0dac28e86a90b120ffc2ec8601019a00d413485c50ca20374252817e806b0dac28e86a90b120ffc2ec80d3006a07fc2e9825d032e16ac34340358bb21474354860106d616241ff84ed061a03440038035010503462328352806b00cc01a840708d2088a041c4ed000e0c3c1b5851d0d5216241ff85d90c02034c12f8083094a0a7c1d240838a3a1aa42ec86010106034a066c36b0a3a1aa42c483ff0bb21804069825f019a13cc06886370cb9033628e86a90b12176430080d304be173c066856915321b6c13c40d189e60b8a067c4a5099e421a065c48b0195033626885f90d0d020e12f856915320b1c14b808302f9032e0ae85d2816b1aa42ec80b50916134434380c1852e41c205ac51d09e615a454c86d504aa46c42e781a70a910296182868280c3055c378843d047604e423180ed0a860b3c31a85af00c1028e11c823502f902860069036813308542b840818ebe429203cc305066a22bc06c850e80e70ce4876897a80e300f41c2880480cf0c3400c800a80c31bc421e897315b218d2029c6a921b900c638f907c802301cc13181ff212e174c2c8805300c2019c279844908b6118423484650062196430680a1016a1304195801100f2295c0c781db03ba0a1c040816f028a01c449e8957129e247404c831b01a2218c3f2842e80e302940388b0313fe2bf415f83e90636041c72886931ca9020607580e9017605b203cc01104c6196405080b5045e1834033846508d2118422484f30b22156c0ff81970272188404082390a2e05f42ba80c109821ba403c892d154e2a6c556849d07da0e240838851057e0ad435289ed153a02fc33289e50536274203cc6e9057a41a443388690196078488681d300f205bc051824b0241028e4a880a3129d032e53b8a730147127449f401180ce098c32c80a1016a1304306846908c213cc2c881ff0196065c09c8621010208e428b8aaf002203040518079151a2ae415e81e103a5028e224895d09e605bc57280a3019a2892065c591031e076c0ee8b0905720264052886312721e2c1208231019203440b78920816b098c32c822f00ce11845cf82630cb208bc033846908c2257c37582630cb20284117806708ca118422481ff016a2a3c5a98ae70196065c55d862103c2145c2ba8aaf16d604e411c849d07da05f406784b709862e6451389e501c20aaa067c24b02ee1e9c1588b2d017e0a6c4ea40cb80ce1194230822f16a6183422484f309f216442ad8a57170a12fc0658b99019e12745b5857520fa063c585848f0a0a0d6c3f387d5026d033e1f484bf02ee1bac1c487a310a21f4c35281370cc20d6c24740cb87d20c6c25f81770dd612641c487a310a21f4c3f186a5026e11dc21540a1845e019c230845b172a019c230845b1726164403384f909e6112422d846108d211944ac81770dd21afc30680cf01e6073405a8a8715ba02840f0824b0f3a422483486cb099219843338a2101962c9a079c1770dd2164405a8a8715ba2d34559824b14ae2e0426283e920d6086c434849d094244345b089cf03ce241c03181dd080d033e15c82bd160a063c55940cb824a124a018c1ff212e014c033846508d2118422d806104c601cc3258030814b185415c8245019e026434f8230813318540de4081850205f4160808101320a2c1418a6e813302045348285159d0206149828f0512298a018c1ff0ba613cc84b851d01a6) (ReplayFast.packedGroup 6 0xb1c37e4389858e1be21b8c2c710410db6163880a86d30b1c4034365858e20021b1c2c70a1d0d8616387e886bb0b1c5184359858e306a1a9c423121d0d1e0d8833b80f6167c12a406b858e01aa083c33f020e01241b68a7c86670c345f5433181ca2c94074432781d2066436440bd817a057a18dc1ad069a01ea185c1b104a90c264bd87bf060f108c891430580f61e2408543038422443a17fc3370395086616389bc827b0b1c25c40f381e6086409e42f5858e155440c880d10150b9e18790da85c708ec40a42e182fe06dc1a342df86fa2eb42d142d5a236243a169c29704f905a613e8ba50261039e0b480e6859f0b1c44342cd8c5e136431b42c786160c1479642c184e20822118c3c50461015602a80ec857f07f4200805f004202e215ec4b3058902f641c8739017900d68bf803522dd0aee05e82110e690ae628c85cd22990ad63c3919e8563154c220429197920a4419542ad89060dfa155cd550aa23532153c409209a02f2086c54102190a960dc8d9085473d6c2a88f62853f0e641ca817e85273c6c1498dce81a735b40698db8852b0ca419684390b250a4e16e8e7a85230d240bf428f8bb21ab4301428d884620b2145c6af0d56147a144c4d501290a0e2ac880a8503061c3b0914484df09bc6c4427f952e204c89f42798086156451f426f84de362a0e1c309038509be13789991b2909ce02083b502f109be6be8d950a32364c109826f228e14a43bf426fa286365428c8d931afa09bc19d821303161d8c3c1902910121d943d98305062e17942f382890b3619a424e86a510ae1f3c1c7836500d509be109872284d715646c74269884625ec8208ba684cb449c097414d8846234a06bc14d084a035a123c5e5055e091c3224263876a029619b80a484c30034243425f884e217a031c45b0802018a12ec02901c9095e0118405017102ce20080b284ab146427e4253834a064a125c51122fd09165d6837d073205fa118c3d502fd08be0008eb8845b099c48c4223a2a2159a10fc2151d81086e1858511042a036c2f0840a840707e407c4201842a0c2c4c041eb83d60bfa0fcc26116a105ee0bd85b083e7065c3d5871705ce08f20f3c70b0e2d05c631d8427045614948ab405b86120104536404d829a116200ec20100b608b40f38171009a00741e78f2d045e0c2c0208a6d1d650786213822b01ad05c60b88202837b12140fc417180b608b40f3821f045e0104196830b121a2ada00ec01d03e5054e2a988e481f708444bb8152803b080c026801d13ba013407d8e2680ef0e7403b40fb82e2080407d81bd140e177c20a8215009a079c02d82070c1e1f84418840b0bca106c31c832b04363cda0dec0fb03ce0c2c02d822d009a07842a785bb10ee202c3f6902d0f0e32fc11185a5075e0ee410f81bd0ed63b5a111c04d039a064c0cc81531d65078602688e4803b03ec0268eb304020c2c00e82110c1e202c2aa805b045a00fc18581e10332088c0a941e18422183c418804d032a089480087850efe1cc4816875311c900760f38201003a0c2c2a7880b0e1a079c02682a7039a11cc1d7821f1e5503661d780d880b7016c0b840e38a32146c0e0405b8402013402d8f29040608c402680e31c4e078429086c51e66090628585b081c708c402680bb1cea038c11fc01d1e6508e6242817e846b25a4206423183ce0d7c117c04d1e5500761858557003908b60268dc884470adc3b2421b883614443178633045a0c9c233879883ff010c22041fb8aa6078a0e9c30900d6165207dc04d1d66074c07d804d040607cc78a81e7038a084430787e1009a094479541f3809a3cca0e9c04d03fe01344ee804d1c4d03ee0e98519009a07cc10d80fb0dce100c108830b0c1e088c05d81fb1c9d088e02681fb1d3903ee0f9821b03a6078428d8519009a016c7c38f8b040e3e042a78217038210547c287c91a8a3e3427380fa843701344eb81e11d8d07ce0e9851b009a07cc112821b12063b64770854f0616036c763421b83e6074c28d804d04060c2c10d88ff0a9e26fc7c5421b861608940268f150b22146402691470f0623a44034203809a3cb20f9c04d1e5a144400481d3032a1c8410181990a3614640268f350616013410b82ff0eca40b482081f310ee3e1a101c04d00b6240c76a8ed90a9e0cac20d866c8403013478a41ff83c23c520c2c511030907ee2a7880a83eb0c242a9880a83e71d8c3c187650e6214320f3c04d00b63ca20f0c1d30a3601340f38ee1042a01340f381d303c2016c76a822b1dc6139c28c851b0382346c103841501f5079e0f381e1044a074c28d804d1e6a013402d8f29042606540cc853b0656106c0c581eb97b61d920f3c1e1045608940e9851b0a32013402d85111f863f2c7e78ed91fa2084c0ca81970a7214ec0e686310652183c35f85af075e20747e6854f0b4d07860268f2d03c2074c026805b0a36079c79a91470f0a1cc41098a951a61079e1088f29122a198a0f1c43706e907860e9851b009a3b640f08d1b1dc2085448d41e1809a146c770805b1daa198c20d911083a7013479741c3808201aa0dec2111dad06ae2e885448353180c30484612361069e1658c32834315ac0d0418f847603b20c3c19f031501fe253807e82f30c1c34141778ee6001a07bc30b01ed05d6020885482e711943b340a78176029a0b6c3090afd)))) (q (q (q (ReplayFast.packedGroup 6 0x37c01683a10142008c6c1803d01c5008e186801d00160284089802300e2442c196809502ce110a089c01d01420ca4038c3af00e200f46c840df81be3ae2071ced9085e360a06fc01d061a431c06f855304de038c1978f2d14260c4459840e381be038c1958553140201345098f610eea138c109863b16ca07ea06fc30d003a431c0588119075e0ca419780df0ab609bc1b187b30225037e05880df1e590466186801d218e01c607181190ab609bc1b680710e1a1e1c2e083bc8233147c2ef836301be1f2c6d4884b0779044e59880e7881e0ef2058c041007a35c2016c02d01ce3c62047c08f0161039e08980e713f200b47954113805a3ada073cf4b005b00b401580e7022604641ed84790002010c18c8373097d046607384ad1f5d044e78a80e7805a00ac0738113003211e418c81e30aae12d2089c23f01cf00b401580e71e59023e331834d0392023c40a40e7945200640218319085e12ea06fc417085e36b2026c5531eb500b6026802d1e360d140f1402d809a054c06f80e708f200640218ec50ab209c422883750e9a1e1c08c820b029608940ca802d01ca0492073c18500da078c1748e3902020064073872b078214242a387450a3a13a435a8113023e09aa089c1bf036e163a06fceb904f23d8a058c663069a072418d8113102a06b454980df01621e3a0a9c04d02a614340f141858ab2078a0a9c2831fa504960368e10809b249c02685db061a054c83c812482a701342188101061a054c83e87a9030a0b8414587cd08d6040423882671b9e0edc716415382020a4c2d88f5c809b054c18d815303920134331843907ca049418684ed0571054e02681f5052a04040a9800101ce1cac1d484df1d6219747618ec11d76085412744df861a176446d8ebc852b01340fa815308f20ea414a89f904a23c7479184df0fad0a5618685d911b626b478f41539e2a3acc395834b0cba054c79a82131e6e093c7974153861a177c2ec851702a6078a0facf1b1d72013479681f50202006407386571ec23d647af8213049f18ec0fdc415040e2b8a0fac04309c6105c7ad404d924e013478d8e2d00863ae40fa8ffb07e238220fac2951ebd013618685d90a2e013418685d911b6177c0fa824f08f2010c1d481fb12c61382127c043082e3eb20fac1f500da07ee1d48e3083eb0c3428b81f50aa6284a0fac36d0086105c1278e04809b0c3446d804d1f0a07ec7c3404d861a236c2ef81f503c611e42a98dc91c9e01347ed41f59be60ef416e81f48ae7028c0d281948ae31f6c1b8408d807a362a03ac08d00e909ae1358d9c811f06b454990ef011d15ae01e842e8ad310041d645678a0a3ada2a3c8e11ea5043e071810e8a8b08f40b28130872b0e547974543880e3c92047c08f006d14f6759853b880e3c5229cc03b059d14de01c8d7687870f0c8bc42bd857a05fa299c5551bb50b0610882c08a4b24bc2a345218aaa101a28ac24f06d9143e01f8dcc87c70f8c18a450d8ab23ce2284c5570ab23de227ec35b09f9068e0d183628a0b156476244fd8ab22a7a21bd0c709de0b3a141c4370505079e17781e689df00f40208d6c89d305f40eb825289cb01046e444e191b63ef21a2c5591e4d038628e80e081cf13cc07342b9868a0ae226fc2170a51136626c865682e713cc0b942e585ca1b7a26cc65b22f646ba26bc827102a4604549431b8636049226aca051069134e00e861285af084416b44d18422208a267c5571e6513261d98479008621aa262c5850f09130e1098e3489830d9c34c44bf9e2e02846c444bb9b22028479e44b9945220921a3c35d0f6a0e641a383c8823f084408f44b791920db225acf43014229f41c28d96892f01047a5447f80823caa225c0391b1d0fb63d99041062e0c5420583ed081902260a5808887db12dc24b844b07da11fa158cf1900820ac478f44af88f2010c028c3b300a112b602181d289573ca40008f3d00323c6a1a3c199068d129e7a582f785623d6a058c00d0392198c17b84d501620f920bbc5d902ed12962ab8a3e87132d7c1c4449f9c4e3cc424f8f3289474314034864289431c240fb449f8a9e00ba24ec4251439126e386809c89330844421449580720d72249c6c302f1120675a81c51d7d11f64bd8473a0821efc211869688d30cdc190446586a217b2230c8b31d79116e2e683e688b300340008486889f354c86d8d5081cf10cc07a80e6889300ec01f8d6c888f1c342ce44458a9e149a1c9c33d072511060fc81ae8857102481f836887f307548ac43a1885639d216ac04105aa21aa0dbc3a1036d0ade10981c1856e1db2092c1ad152607041a681c90a360fe42a4410d824a13a40869112885f0e14412442b9cf6041c73c44178aa6259a208c4071ce5103e1b6870d06d21e0c2e0440784220862202c22506b1100e02082ce87e3084c0e1876c852b084c1f841b7836e0a52087c1ad021d0ffe2ab870087e308ac1df43efa01a0d8216bc06b05ad0fa61d9802e827b084409e43e3a02e0d92163c35d0f6906e60dc839885070b1c14143dd858e1cba149c2c705250f3e163844e87930b1c381417b858e05ea16cc2c705b10efe16388f087730b1c20743b7858e1d221b3c2c706cd0e7e16388b880b30b1c02c40db858e036a127c2c7049d0e66163889c85bb0b1c16e4393858e0e4a1cac2c7108d0ade16382b6871f) (ReplayFast.packedGroup 6 0x3ff20d1cf8501b63f3a0bdc42507f505ce14e8264812f025c15f8192826304c40a9c12b053605263f7827c821f04c4175812a814f057c24784f3014d03a60b09105078e04aa058c14905a604a202ac4f109f210fc02a4089884e15c404489628033164400c40238a2a397200cc21f00323ae4011835f1b7204947598261113e12546be4035821e198c2b681d1102900667588119003205ec6dc4019806a046410f815303ce3adc00c8eb91b7239742268eb2803305cc4fd80190a9e3af200cc1f70a060f3434d848d01d2007400c88ef05f23b6c0588d1a81d3121c034812b025e0b1413380e9080a096201ac21f0232054c75b856d006a3ae46dc8e5d04023b0201ac503091a1a6c0b989fb006905ce00780671d6500d61e6856d078607dc1cd817309ce0d2414880350a2206aa08cceb1043e0d7c08c8eb71d6622a42ca40b1834602c477140ff82c208ec0c787f101fd04660388ef081d307e4219823301d1038e071811882a700ec0a98eb51d7228b4759422d91520b6210fc03b1d690876103808b082a24d210dc0f5006d085619b832105b1082e1cb83d8817b10a405e41f5845a07d20f0c14d0e7607820fdc23b0272118c0f884410661021e01c808683eb29c404487fe83d30ecc3ee415f899a123c27c843e8077049401d40f3860203ca092c22f1d65040e0528d1881730cdc092405d82c24414321829b00ba09f4161809280773afc75c803b01723acc7588e11084a01b40af8e5d1d6e09846be88f302063aec6dc8a9301da054c33641df902a096c54981ad16e2152c2a680af0a3246b2076c5030122078a01dceb901da00ea0afc4c71d6503b60838eb280df0584072403b81723acc75b8eb1061e09846be80ed1cba00ec0af8ec300de054c2a785db1d7a41f411d813905c614743e281f115d60b440ef8487097a02440f4415f84c235f4759853902a6108c20586c10fae3aec396856d043e40ca076c0b91d6e121c012848704c20c64761842308161f64806883302b636e40b080e503c608940af8ec481cb039407680f5003e0a2421f4025847604e423181e903e20094475816103bd07a611d8463004a03920f1c69b091a242a05cc0b91d7d06de20d81c681733ae405c8e1104523aca05cceb31a3202e41d9883b12a502e67598d191d723adc05c8e5d03c606dc6be41e39a320cdc01d81e2836f3acc19b81e9029e2aa423583af036d07a67598ebd0a9e0f8a0f1c38f09961c6420d8423038e3b0a05cceb71d66346419b80b912a61edc806901706c2054c0e4c8d1062502e675b83af077636e45c5910b03aa061405c840107b1071e11d832708c50706281869b075e0e045a341bd82c2117480741b792fa254a0d0c30f0d3612342514185861e431402fd10b00be0dea043c09f010e0e3a05ec22b0179040e1dd8039020505c632881aa82bf108c0af416788ce05120adc3bb183d055e2a88ebc82a73b142aa8ebe82873aec759833507c504b6118829f06f504961908362823f265c0ab843d04761d6a089c47705a903f603889f9061a03f429e85530a1a3cc4089868909ca0ada08cd1050a89044e79a84ed1e610436021877681fb3ccc2ab853c81cf067c19e911f15f6006c29781a10ede07a2071c48f095204a2038c35b00e1037e10881c0817f0bd46b240719d7201c46e780df0ab6043405f40df9d723d6c34480bf9452101a038ceb900820bdc020830d056e3d7c2768a01059d00ae344810c8047008c0158f18807b3c54016c0011e3500ae016802b0002008c78a402b861a431c01180711e2a3624015803d070a0f6c412408f82f63e22038c30d218e008c78a84ef08323622016cf1b0047008c0168a791e5500b67a58023804600b4038808f003227e418690c708da35f4282838501c5023e04789f91d7627e41868019218e037c28280be81bf27e430585d9115220bc76186bb1d8102fe2b58d7c80e3008c0388eb3080e0c342ac907d1e7101c60168023011e01c475940b181623b82038c53d0c163cdc2868f2f0bb23cd4109863b02e202fa016c0231e5a00b40388019061a431c203856b1b0501c6186855920fa3d8a016ceb9080e023c500804d1ec23d642718f5f042644fc013c60f1061008e011802d00e200ac07380270e5203f2013c01d0142037c01580271dbe158c2ca904106d2202410d4071803a0c340898553218e13bc137841900e23aca089c0fd0226007418690c709de259a089c01d061a431c06f40fd880e3aca038cdc907e22392016c02300e200ac01680e78aae3afc046c9f91e6500b600e80a1011a00b406f83831afa038e01e884881bf15ac137402d803a02840168383025900b6137803d0059023600e80a1011a0b3a038c02300e2154c06f80e3011e22a441789b91d861aec75d40e393f2037e7598553061a0074863826f007a0adc47240bf9c4e0d2c26c81fa816308541ee4071861a007421b402d84de10bc013c40f11c9008e0168023016201c473d830d003a002c050843100561e043a8815b0ae60bb407e80bf004e3ae40ca82251b22037c152908c817f00ac00e80a1065208740a18eb906520ebc6c880df0ab60e1c152884b074e071c494898b0f8e02fc58340df807a039c1c284b881630e8451487a908622804514804d037a0b82038c30d003a431c0588d91085e3cb2011c0df004600ac5144023803a)) (q (ReplayFast.packedGroup 6 0x7c02a87f5222608940cc8097179602bc0778f1a815f039421280e9084a03c423b91d7015e1f841a18d2e81e303bc79340e99a6a0aec78c40e581de389204bc09700ab02a4124801f00aa02fe02e80a9017e109407180bd11f6475c47c8f2081c727cc06dc4071e3102fe71581071c4d02f60838f3880ab007c02a80bf1ec23d747b18f1b1a6e02f471640bf814e109405880bf08ee23ec69e8f771e4208ac05740bf9ef23dfc79383b303e902c67a88f551eae088c78c40a79c5638dc71c88831c65025e0ee87ab0fea007c02a8096812b05840a9910480bb1d440b080ff0476118c02e818f034a097421d809507c213ec1fa848f0ed203a202ac161003e0154053910501d204ac09f814881533ae401d801f1d8a3adc2b3814308ee1fd411281dd152634640578e11179602a2057c425054d02a67619007075e2e2c0e8402983ba1eac88987f501161e04014809783a208f41f983df0596038a014c161021e024c0af80290289022e88981dd0e2e07cc0fe9132803f121c01b801f043e260c2038f16803f121c01b803b003e0922031c30f177d007e24380370076007c031808b0aaa0da4208903f16f1022e79389751e7101be1ce806e805f10941b4802f207e1a5203fc7971ed901ce2928548803f121c01b801f00e63d0a031c0631e4101ce00f8f21007601cc03aca0b080d01ce01d801f00c725d4799405d804a03fa01bc3d703ba025c5b3401f861e006400f90c7006e03fc02e80630b22260c2038f931a8e38f42b78f8080c700dc3a8801f0602018c1878aa9073a053c28c82e7037e163c08e807f027e01d4094406380ba00dc3a8830f003e431c07f80190b223cf4031837f08d6122437180730116268c7cd8f950b423e62031c019060203e42c883c500c6022c0548d471c7a03c410e40a98b22260c10c407381e618a40a8406381e6117c093405d8b220174505830f003e431c00c8365202e3cb4203870f1a91017e79689531a6d0176187801f218e00dc07f805d1552053c1d7846b049d0176187801f218e00dc07f8591204201741d780e480bb0d84806802f093e254c6864037806e007c00c805d0b22260c79e8f47080e1f2471e405d861e431c00c859100ba2aa40a783af08d6018c505855514e238e202ec30f218e40841b0900d00c611ac02e83af080e017c19282b308ad018e1b0900d14f6101c7c28d491f66390419b813a80bb40841b2901706f20e0420383171e2900de00f830f218e0064243816100ba01542358489037a00dc0578aa9075e01cc054801900c601ce2aa8d431e4e3ce42688f6a80c7018c2038fab00e63522057c30f090e017423590c7204206141d780a920420d8440b87f9201a018c2038fab1f0a3eb46a48fb3066a14ac8a2406386c240342038c1f00bf354c4a98f8c806f08dc1198225061e0174244846b041605fc02f83af06ee00dc037902100c602a653d8f3c80df06fc28c858f0b16238c2e780a90bb9018e00c859120420d84806806300de068c06d895306aa02fa037c369207e1024211813d1f7a03dc7e040638a3605c201bcb8702cd007e00c8591061e01bc4c18063003e079c0588037177e022c07a80af06da11ac38681310356062a07ac59113060dfc23580af94f608ba01bc0190b22260c27f836106da205c3868189033206540c981cd006e0ebc27b85a4806f0dec12c8501015e0ff401b40b180de3cf400f806f0b22260c07a80b1024103d62c8898301cb0dfc058c46b14f5007e0378161026211ac24181e7003e08c407a8145083616444c1842b1e79007e0b08591090e079c01280e5046e05a41198063003201bc0988483091211ac8858201025a007c058814508360bc448086f70436102479e40638b22121c0318245001d018e24381610262079c3c0806283570664048819280df00642c8830f00de079c122823f035609945df81ed0493282c11741ed875e086c206846b02620df40a580910702065c0c9822503321274713824903d909961d7812108d6093c2c88a0b06c240347168f2d05660f3c7fc424f94e2093a0d5c06f03ce0dec1c08591048a099450581ab1e5909961bf846b14f6155425e8f38847f164403781e7048a00648108265078a09ac1d6837d08d629ec11f426b875e120c098837d012212cc0cb812f044a099c11f802f06b23892132c37f06f611ac1c08019204229ec7ad81ab054a0e52122c2650a32076409683d50462120c122412d855a0dfc244812c83b32a4c0ec8815035a0d440ef854b0c9a08f2132c1ad102a095c54981d9235a0964048813102d2120c176823108ca08f212cc2ad14b1095e280834f015e00de3cc8036849f1034820899106c508fe1b187b3080e3eac7c28fad107e367a117c4071e35048609881650122207a037c0190b22121c0b0813108d6122424181e7004a01bc1128233046e05a41778063024204b407a80b1028a106c17889010dee086c2048a0b027a3eac0c18f8484371f5c81f83690aaa3c9c1088f391ed614a47be4121890612242358161204208041d7823106c20d8c07a80b1201a41040a2841b05e2240418f84090436181409091270251086e0d1813d066a3eaa031c483152606b410d910b06f6080412b801f0a320514031854a843708c45a1835104350806885856906f5079e007848683a344c404d41ab915e3d6206dcfb501b6) (ReplayFast.packedGroup 6 0x109471381831c5d04862ed875107f20c040c0817d0d621a2c08ec46b021229ea08ccf7507d238d208bc01f00d600dc08b81dd0fea444c04887ab012607f40c0810f02521214032808b004202b432381590ef60342032c3570b8a146454986770b1201942c341178066012c2038109820e133a082c5d902ee14743548137018216242e281a881ff16cc369875901f31ac40824033806603cc025403380d6012c01b801f01f21d447958033074201b4715823b08c607c40cc80031ea6084c42287231a6a0cd41718f4c800705dc354827b0006045a019cf2b01fe0424019896482132dd44bf841b021238aa07fcf2b1a6a0cdc07f8f530426184418a40ff9a6a3cac00386a901fe21cc02b8e2a822f05dc28e81151495000e3588177052e000a019c7810ea2176c28c8301035a2054171818102fa076435882570d1600cc11c410982c2063a07fc3f90602000c0c0820d2332183c235897081f301ac0258037003e030c7aa842301f23cac17f8d3502120bfc69a842302ee147442f8b750d820e0419780ff1e9903e621181011e560bfc69a80f902133d4c109910f0d82089440a8f4c81f30bfc69a842318e219842ec851d0d520fb43608785107203e47a640ff86d61a440ef8a93102a0a6400940f992aa400430c820d021101ae02580f300d503de21184d50c3503d64b58f7a81e7444c3fa8199044a03ba074c78102c21cac4bc879280d700dc02384070095015e0b0806a8097007c01d81dd2226066402580571d7603a42d986d30b7216dc4378eb281d3015c7618ebb0d823aca05ec77b224e1df2048c1dd0179015e01d81dd003e0d5c2ea86d3075e1602025c03b0fea089400f81dd006e3adc75e8553009627a435f86d302ba3b0c41b84230c35012e75b8ebd0aa600ec00f911303ba2a4c68c804b1d86176c5e585b30da614d42e5853f0a8218bc75988bd066e0e0c1d182a080970c24759403781223c6c0488f3d090e00dc04880af01d20c3c00f8f2d042203c47ac83351046107c18a8d370f6a431c3998d91018e015c025813481e315b428c8f5f0c1e1ed4418870f062a17941e88d3681db126c88f40e9890e00dc7ae891f080d02c610884470319024605880911e2e03964ba8f2881bb01a409740918162121c01b80dd0122098407287bb1e2a053c554846b075e10343ec900d12a634ba072c2611e2a0394697409181ba02440588487006e007c18780e90f763c54276859d0e6636245178f2281d303740488d89096e3c5206ec0910162121c01b80dd080e03a40a7846b13590376108860f0b3a362c81987310ed9036619b84930fa102460588487006e007c06e80d901221eec4fd8e728123007c06c82610122345474480e5866e1ee2048c261090e1234281869b03420ebc1c080690256052c0488197044a12746878b471c750366243800f01b239ca06ec0b1090e00dc06e8261003e0c3c076855b13f6039483e8e750422344c41182f281db101c074c97511d1037600f80dd0161039673a8d1305fe3a12071c1871e5d0376243800f01ba03663c0848d03c603b406c81650f56094c2ed818102e61a2a06ec9751ce903660f180ed017b058489840b1890e00dc10f405d80323baa00fc05d1e36017405e801f1402101a00fc0bd003e01740588248817b3ae402ec05d0056007c00080bd01b23c540008f391e5611dc4d640d982323b7a05ec35f00bb02f400f800100ba3ca400f80011e563c5479c80d90742104c02182d681b3000405d8e27084a23ec8eb8f330fc21fd43c382250b85017675a801f017a087c3fa82251d8a0364758805d08de165a06cc7f5044a0e8405d8eb71c2211dc0bd814b01b229c205ec0bd003e02c40008f331e2a02fe2908f38817b007c10f80b183ba1fd418e83d70136048c54281a680e33c6c0388f4a815f00ec77340a9868a3c62053c5551e4d01ae09c84630fe207540d7401f803e01ac04bcf1b00e227f2035c01f012e01ac0538f190bde3c9a053c02b01fa27cc203409786be007a04ac19f072501ae00f80558056006475f402985821d2c08b401f80523cf4014801f1e7617bc7a44029803e00a41d080551d723d2c7b18f1b0086131416040558052007c02a83a100ba01ac3fa9113179608940cc80e5084a025423d85971522243a04ac6f31ead01ae03580e3021a1e1416085951e4101ae7ab84af1ef1017601d8ec51d621fd45e582250b32384202ac029003e015450083a103fe3d2a02ac029003e01541d0805d00d607745498097012a3dfc2ac8542812f3d547a68423130e3caa035c0971eaa3d5c4f9826880bb007c01483a100aa017402180970fea089404a806b0f0a170c79240978a1202542648f76812b11e4021835280bb3d547ab8e791a6a108c5d387d9201a0c1c7954055805200ec72e8ec31d8a1fd421182250b2e3ac2014c01f015200a4500822e8053007c014805d00aa02a404a81dd0fea444c54982250332039404b84c11e2a3c741a280dc812f03bc78c40958052007c05f405d97960172014c0550152007c0148095012e3d2c7b08f5d1ec63c6c0f48e2c812f029c21280b1017a11dc47d80e9012e08ac7bb4095812a11ac0af900f044a025c505813d1e35025e04b80ae805307745498028812f025c07491c70b8503a679088831e49025e7bf80971e4d02be7aa8f19012f108c18140558152))) (q (q (ReplayFast.packedGroup 6 0x373c6848dd70426372403682ff108a36bc0108dd880c328044bd40559ea6098c69f4053800a014c02a83a080b30c3c28b405380a6016473d405d8776254a02cc053000a016473a405b8fa213ac3d740598002344c19b830f10e6383c02c8e8508c600640cc80cd1d05016618c80b516e901562de883c80a700fc06f4019a1b607ea002c01900a63c5c02980051b9500a623d827100510016002805300aa276c2018f3a802f000410887310f66410406280c7062a1034099801708d604bc13380fa804f0844013863e80ab014c79e80e500a7014c6e38053000a015402c80a91e32044c78d405980a63c6c0e2805500a63c841168f1480ab014c0028f2680a701540388055000a27e40294035833e00d2029cf3900a63caa02ac1c5000a01d40e28005011a27e405f4035807200d2029c559080d01366d08da51b4e14c4683404b835a0c1440a40438da60b9407c803d834a0bf42744035813e0e2200ec69b091a0374246869b0be204ba002c01d000a00f2019c08f1f0500760028f17000a3ac400e8f191e2a041c78d401d9e2a007479184e311de3c7c4f881c51e4211146c480a1012a34ba00ecf151b8e3c6c021801d006a0f0c0258e73091a140c34d83cd07020134792803309ce0af2026cf1b038a0d8c3dd82210e12097c712404b807e221200ecf1b1e2a3c7400e82611b1200e4442404391523c6a00ecf151a5e085c411400f870207ba002c00f024a003c255800500ce3cb46e4804b000a019c00e88ef1e6a084c17c8f371e5a183c3f080431cea02ec8d18e2680870014033801d11de010c79a400f801e006675a8db91d723acc00c89eb1d6d006600c8480801f003c0268dcb00b63cea027c2110c1e26b410c87b501a90136038804b93f2372400ac05b1e55003e0078dcb1e52084400a856d1e8a183c3da831707021a6c73b8043807e0ada00acf291e7e134469982611b1a084463480c306b6198479e876d0e6240cc1f6400f801e373c4fc8dc8801f0844007803506660f0c0218207082a037c01c804b03ee128427383490406209c5688935016e005447a400f801e0984025803901bd012e6c889f91b15011e01c8d90801f084430787b5061e010c06f803f0016003c0238e7b13f239d2023c30f00160844246869b070201a4097826704121dfc816831701c5010e69889f91a6d00de1c680588067018408f402b814e3c82012cf7f0aaa3dda00fd02100fd000e01b80030056007c01280330086011c07e8560808f138c1af84211e31010e01980030056010c267853a8087000c1af8f2a806f025c0014025804a000c019803701fa3c7a012c033000600dc07e8024806f00cc001835f0056011c06d403380aa000a008c2b31c5900262678f2a8007004478d8003003e0024269911303321fd4112801100a63ae2004c011000602bc79e801d0012007c83e801f1ec2010c0198f5f1e5a00dc10980f104fe3d6201bc5071eb500ce2ec81408023000c00f801100663c5c8898199003a002483e84d31d623c8c792842303d500ce0018011222606643fa82250066007400f800920fa134c3fa822501e63b0476184232221004600180011e2a087c0018011006e3d0c1208f3a806f000400e8009003e3ccc79583b30aae41f479b82db1cea02ec0278e268023000c0008f2900060074004801f20fa087c0008f37002200dc73a8001000a08445f787d70e5a40b481980c7031a362c09981b100ed00de00080bb0a06051c7134011800223a423e400380063c6c0258003006e3cf47a58eb9222606643fa822503ba3cb4026801100a501367ad804d070623741b18f590f662a4c5588d3680a725ac7af404b80063c6c00180af006e010e7ae82411e95000e01b801f0006010c02e80110096014c78b404ba2261fd40ee85db0ea22f2c2d986d3009617143ac85b70d620f7c342849109f222f4166405383ba3c5479281cb05fe0cd46978a931e3900460ee87ab22261fd400f85d90a3a1aa4008804b0122024c04d81fd0302046c34380650b5206a45e0805280bb000c02e83db067e3c5202ec003006e3c6202bc719201a0cdc4398323036e38fa021c003006e3c6478f80259d6218f478a40218332118a001c037003e000c0128021008607743fa9113044a06640088eb512d63d12008c5d902ee14743548105018216cc30185c70021008600f8025006e010c0ee87f522261eac02580910136024c1e581fd0302043c094848500ca022c01080ad00160e943bd851301a1012e0ee87ab22261fd42ed87510b661b4c02b4043800600dc79d805d04823d0a012c003004a444c0cc87f5044a00ce0778eb4804b00dc0238003080e3ad2001c037003e012c0358033004a0e8405e85db0ea2000c0ee87f522262f2c2d986d3044a06643ac85b70d621f3434380cf022a1bcc33d836b0985000e021817700060bbc13d4043808611e40288f751362094205ec01f074211e405e81dd0fea444c1128199020a032c20687e10f0e451c7bd8f350d823d9a065c3570d7e03dc07a40bd8742010c23c805106a63dda012c01f00d6045c2ed8751004a07743fa80ff2225015e2e487590302032a012c06b003e045c019804b0242047402b81230f0204ac012816101d2002c05e812880af015c084840f0231047609387810256047454c412b84ee060405187c4824f015c091c1090cda) (ReplayFast.packedGroup 6 0x1c7419b819f01da11d429781b11b1216e443f4019800a005c6978f1500323e7403a800105fe1eb402b8fa68033001400b8035003200bc19b80670e3a00946c48f1b066e00e404f805b00360084712402f83820c3c19b85dd20f2019c38e8f1d08ea0134012caa9075e1a8200fc01700320014697801f005e00dc05c80251f3900de0228036805f007c0028f831f0a3e241dd8101005e0d8c71d86e70f7e0c9460f841b1f1a063c11d813902c646aa00fc0051e2a0cdc00f805500ce1c7402f8faf006e000438788730f5a391c8069171038d017e1dd86a0806f3ebc17f8fbe803f0cdc18c801f12a61edc80b81c900e900d60028017006a0ed4020803700be02947c3405f8aa601dc78a40379a8a05d46a64035802e3c6401a85df002e001400c805f1e2a00dc1878d49055601e46a5847d089d017e1878beb0a061a6c1d783811e2a46f478e4035800a006400b8d2f00be01847d28f831f4200d47d440619e2a00de01b80b880bf3c6400285030d360ebc1c08b471e29017620d864080ab3e8c2aa8fa8806f3c9c2a88f1e804f3edc7dc815b1f55007e1d785031695005e00f80171b9e041c6e4401f802e009c00c8005003e373c6848dcd1b920cdc05c852300c6376421180812321007e6848dcd1b92007c2b685030d3602e46e983af070201fa00fc51d006d005e002801706b6070c00f806100820b3c083850c803f01041c7900d076a017c02082cf00820e3c806828d06ce0fac083841b099e3cdc4b78e26802f101c00c8055003e3d2c69a8f571e56084400b89ad0ce20812012c33700020d8c3df871b00ba23b419181b71cad007e0138005080e037c00f8d371e5a142c033401f80720c3c00f802500fa146c86d808701162aa40a7839d0b8a0ebc235858b20a606c40588f368117022c7bf85511ee1022e211808d0aa2022c798408d88463ce4045c33716e9021e6cd84231b160cdc18380818f6e1ef480b903f049a0c4a03ec591061e01f45df80810aa23d94798809d08d21c34408808a8103021c79c8469102101f601c8081011a3dfc7b48551033e01f47b881b10a3a2aa41ce858b1e6e0ebc2dc8a52811b11cc211876510221b1c045c0870aa229fc7b240879ee63dac0cf833912c201f2040cd9d1b26366c2a8833908e6053421191910eca204438e82810f6e083c6c5901701cd00961878d43010234142a884230d8e34ea00fc30f003e14744e080871552053c1d7846b20a60092043cd9d0aaa365a040cd431a8215445df8d3a80ab00140138019080e015469a8f2b066e159203ec853223e067c19c807d10e901562ef856d0a061a6c1d78381006e015403f899d237a239203fcb471e5e214c0cf83390abe293202acd31237a34e201bc5d900b100d643c870e804f009c6e78005006a009e00280270032040401b8041076a070c3c280550426100c814914707320f240e985590aa6030c15781e5050a090c13a87950f221dc43bc879d0376073c0438bc680ab010402a8f34806f3d4c01b8f4a808b0fbc02e40379e56022c69a4027800a009c6e780359a12375c0458dc8804f02540478005006a009c02280371a6e0cdc7b18213042a3d7403f8f5b073a208c20f830b1eb101fe7b188790e1e34da01bc08b0186350c5e3859d04261c343c3818d031640a48a381e5050a09b4121879f0ff618b40dd40279e5a00140478095006a34c4022821306b6030c79c8c63004e3cc41ce814f08d6081c20a875d10062b4c0408235050a09b43498391033a066c1c5403580fe024c04582131ec6364410a8039006a00dc7ae8f59068e3d6a045c33704262114387887305fe2dd40cf87b50f6210743c388092052091c8a3407f80fe34c41098f390186362c045808d007200d404f8399075e0eec1d883c907723cbc0d881b3036a0dec799819d04da14642e280b320ca297447b407f842601fc6c540959ebe001404780951a7e3cd419b800101363dbc554814f075e11ac82980968137001479a8001066e3df42a8847d012f3dec38787ad0f62403438c903f0756106c21281c71c69025669f8f351b32024601c80d8811f0064002808f091a2eb434d85030632024404b89fb07363d6c7988d3b012a0bfc7b840978d360e0428183af0426024c04587d1007236448e1884505fe06646cd84631ae5022e0458d8a812734c469b8d05092a1672048c69b0702140c1d7848d175a0c642ad8091073602540498097168e3cb204bc62d09ea3cda04ac30f20fa1c4426d824a812718b469840918ab6084c2468bad0d36140c18c82df075a13c41f387cd00fe362c6c88d0505fe366a047c019000a1a6c1c08503075e34fc5a38f34811b365401c82b6811700e404383bf07920734112819080ff00e40dc4077876a0cdc42040758e1e3e0a034c0691f5d01c67ce80d71c7d019628c858b04aa116a029c33700a5006600c8e73003201946e3406b814a34ba034cfa3051a3efa032c0191a5e00140328f1480cf0cdc3e087b5115a254a032c33706821ed418a4053858e0c5201ac339006900660298db500a6001400c8dcd02aa0dc481f884d056e375c6e78dcd02da276423c84af0836108c6d78dd51bb2175c11d82870c6e376c2ff86bf0ce500660328053000a0c3c6e78d091b9201b40008daf00ce376c00c8dd9060e108c45d87bc80cf34246e4856d09a23742032c00500a6)) (q (ReplayFast.packedGroup 6 0x24008803b002e0e8400c88151526456c0ed801b0bb61b4c17180a302560034343848b055205bc094401b9d6e01041ae8ec30f820a3200cceb700820ed40814017802600140038009002201b416e87e1002e00641718e10803300fc12880531a3d005e16e87c11d6e0a3476140119d663ae42b6803b002e1a6c00883811d86108c42f40178ada0c3c01d80190a32011c17c8e5d007e0b7400b40199cba000401f806d05ba006c00b826108c235f200bc0170031006e2b6830f007600c4708401980a634aa00bc7e117dd0046246830f0bb641f438887cd20f20b7a004c0071d76001400380091d660cd41398eb68017041c75b4009800a001c01d830f001613b400880170d3627ec1c0800900920d7476c814d1dc6176c021401780220064002800706ba1ed40098a971d75004e0038eb28023002c00280070022140c4fd83af00120c640bc845301b20ce476d4011800e005a005c005000e002c0928eb31d763af4130833512da35f2005c005000e004c00580070045002e00280070016134c00880138a061a6c1d783811d6646f475d4011800e001472e82dd0f82004470881fb1d863acc75c84351d7500467598eb9085a3aea005c30f0076147c02c907d1d86004c3a280170176002c00e82770cfe27a40eb817d046606540cc8010802f397401f8eb31a3205ac75d40139d8638441158429073e397428183af002500567628eb91cba3844138891680273b0c7608ebb10363842008ceb91d7a3b0475d8bef0c761f643eb87f90fee14b42ae85e2801f055c76240098b7e001e0048dc7001e00240038dcf12ea17fc53a40078012003c00380111b9e04043308211009e1db45ff8bfd07d900464ba8dce800f00246e3800f0012005c0038dcf00220e842ff801e802336d400082611bb600a46b640078012373c00280170012003c008801b074201b4009801510ca36bc0bb80070d5214743a2827b022a0a5c14780ab0b1d004e0368013002a21940228dae8037373c0008261061e006c27680d31ada374c1c6849880370c3c00d80470025006e6eb862d1ba500460078009002e0014008801b0742008400f8e071bfa28243938050803f0da43c1801f0582380a010c4fd153e1554700401b9b9e0004130801b1b6a1124380401b8a663752008c00f001200441d087f31b9e005600f850f0e0100460078009002e00140088dcf061e13b400988150a32089483e8dd91bae108c87840139ba2375c1098611152d00460048dcf0012005c007800104c200442b68dd10042374c2938d6c8023002400d400f80123722006c27705f500260048f1b001a005c0088009006e001400a80830b0a0d743f087b51e2a003c00980a906c5004e00985db0da603e4415803c802b3c540008261005e0d74007809d1e3900460068009006e001400b8011074200fc1ae87c11e2a00547ce83b5001e2e747d54015807e3c5400a800f86ba1ed40d68815152614642e2807b02160cec164832f04b611540df800e802b00fc1ae8f150f6a1f8400a8025015228fa012c40b07ee009a008c009002e003401b8005004a0042013cb5d004d00961878057004a0d743da8a971e39009e54b8e42804b0184023401586ba1f0478e84351e49004e54b8bef1f7100460048f14801b002400680330106009451f400d802e0034004800506323c540168261006a00ac281869b03c60fd426e400d8012001400b800d074200fc18c8b450022005454981cd102a089401f838f210a0d043e0801305c601c444884a51c8d00560bc83351f3e0ffc7db401380d2074c7ce815b1f4d00467c18f85095e3e22006c009006e001400b80571e2a00340158a3e801b0d743e0830f001a41f428c805e801b0d743e0800d004e06b440a8a930a3215b426b872b0e16004c039400d86ba1f0419a8ba109963ebc2118fbe8013004401b8017000a002400a804d0082125c225800d02b2012c02a81ad05c601ec1138e2a80ab17ec7a6404b9eaa1b047a681ad102a2a4c2e2915b0216096c164817d037e162435a804a801300240088017000a013402080391ea2363c1dd800d02b21a8419783351e9a06b440a8a930e4a152438581f900250026008800908fe0b3a023c05520f10116171804a8023011400b8037061e00140268019042225d430780470f820274554910300b60ebc0084061835a171403d810b065e160c0704055835a205402586210215011600b8005009a00e400c80451e59006600c805480bf3c845d08f1c80af00fc7394037806e005c1588f1b1e2a00041308f1f1166362201bc03700ae125c253405781be101c0208f2b18e2030c01f905707da20f201bc017000a00dc02b405b907a1ecc2c280471e5a3d847ac800d04c206b440a8159028218843cd831480af01340238f2d1eb60984283840702823d7c2ec82a280ab00fc73d404d8b0a20f201bc017000a00dc06f803912ea01161878d8b0422440c30784b11c4d00de00b80df003300fc00c84591ce900d6167802f80723622012c3db1e31006e00d80218222375200fc10d06c5006e2078dd68033112429b4017802e371c00d800500320ed4020801700d5006e00b8f148033005c00f8d2f00323c5478c80171e36001400b80350a3a0c64234881100363c742e280eb00422aa40a7839d075e0f4c032846b037e29c43a28e24804302446c4401b80ce) (q (ReplayFast.packedGroup 2 0x71a007c00d000200ec7618e11029a1d148b2835d090e00e46be826100de346400780b8801b00041878425001a436c114881504c20894887870500720262006c00100223b0c00681f503c208ac133808501110056002800700263ae41b78eba8023032400a400d856a0532004c0071d72004c0008005000e) (ReplayFast.packedGroup 1 0x18001000e3ac2000c0071b72001c000801300163ae2000c005000e004c00480151d72003400780011c220b8c2ce84bd1a321c741d7833700ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30691 : (runProg 6 (evenMask 217) (s30691,get4 s30691 0) p30691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h42 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h105 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s30691 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3765,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R Z6142 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,Z7148,Z2993,Z2993⟩⟩,⟨⟨Z309,Z4172,Z309,Z309⟩,⟨Z1519,(R Z5481 u42 42),Z1519,Z1519⟩,⟨Z2329,(R (R Z6476 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3147,(R (R Z7430 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z618,Z4872,Z618,Z618⟩,⟨(R u96 Z1658 96),Z5678,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z6708,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3321,(R (R Z7548 u82 82) u105 105),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5077,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R Z5817 u42 42),Z1924,Z1924⟩,⟨Z2778,(R Z6951 u82 82),Z2778,Z2778⟩,⟨Z3555,(R (R Z7688 u89 89) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z179,Z3827,Z179,Z179⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z5292 u42 42),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2200,Z6274,Z2200,Z2200⟩,⟨Z3029,(R Z7317 u82 82),Z3029,Z3029⟩⟩,⟨⟨Z372,Z4436,Z372,Z372⟩,⟨(R u96 Z1557 96),Z5540,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z6525 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3180,(R Z7452 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨(R (R Z1788 u3 3) u51 51),Z5727,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2628,(R (R Z6799 u82 82) u105 105),Z2628,Z2628⟩,⟨Z3384,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z1014 u19 19),(R Z5120 u42 42),(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1970,Z5855,Z1970,Z1970⟩,⟨Z2807,(R Z6986 u89 89),Z2807,Z2807⟩,⟨Z3616,(R Z7707 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1414 32),Z5371,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2237 u105 105),(R (R Z6360 u82 82) u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3067,(R (R Z7346 u89 89) u105 105),Z3067,Z3067⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4632,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1599 96),Z5587,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6580,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3222,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z706,Z5001,Z706,Z706⟩,⟨Z1843,Z5751,Z1843,Z1843⟩,⟨Z2673,(R (R Z6827 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3434,(R (R Z7655 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z1141,Z5147,Z1141,Z1141⟩,⟨Z2002,Z5966,Z2002,Z2002⟩,⟨Z2865,(R (R Z7088 u82 82) u105 105),Z2865,Z2865⟩,⟨Z3651,(R Z7730 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,⟨(R u96 Z1456 96),Z5429,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,(R (R Z7401 u82 82) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z550,Z4751,Z550,Z550⟩,⟨(R u32 Z1642 32),(R Z5634 u42 42),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z6646 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3260,(R (R Z7528 u82 82) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z761,Z5057,Z761,Z761⟩,⟨Z1879,(R Z5796 u42 42),Z1879,Z1879⟩,⟨Z2742,(R Z6864 u105 105),Z2742,Z2742⟩,⟨Z3489,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1203 32),Z5197,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,(R Z6058 u89 89),Z2024,Z2024⟩,⟨Z2959,(R Z7120 u89 89),Z2959,Z2959⟩,⟨Z3706,(R Z7781 u105 105),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z5261 u42 42),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2105 u9 9) u42 42),Z6158,(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨Z2997,(R Z7156 u105 105),Z2997,Z2997⟩⟩,⟨⟨(R Z326 u3 3),Z4220,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1523 32),(R Z5489 u42 42),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,(R (R Z6484 u21 21) u85 85),Z2336,Z2336⟩,⟨(R Z3155 u117 117),(R (R Z7434 u89 89) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z626,(R Z4888 u42 42),Z626,Z626⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5691 u42 42),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2485 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3326,(R Z7553 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5091,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R Z2782 u117 117),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3572,(R (R Z7693 u89 89) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z184,Z3832,Z184,Z184⟩,⟨Z1372,Z5298,Z1372,Z1372⟩,⟨Z2209,Z6290,Z2209,Z2209⟩,⟨Z3037,(R (R Z7334 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨Z378,Z4535,Z378,Z378⟩,⟨(R u96 Z1561 96),Z5547,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),(R Z6540 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3189,Z7462,Z3189,Z3189⟩⟩,⟨⟨(R Z665 u69 69),Z4957,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5733 u42 42),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2648,(R Z6803 u82 82),Z2648,Z2648⟩,⟨Z3397,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u83 Z1023 83),Z5129,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1974,Z5864,Z1974,Z1974⟩,⟨Z2821,(R (R Z6994 u98 98) u105 105),Z2821,Z2821⟩,⟨Z3620,(R Z7711 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z251,Z3866,Z251,Z251⟩,⟨(R u32 Z1424 32),(R Z5383 u42 42),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2242,(R Z6380 u82 82),Z2242,Z2242⟩,⟨Z3080,(R Z7350 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z512,(R Z4664 u42 42),Z512,Z512⟩,⟨(R u96 Z1603 96),Z5598,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6600,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3232,(R (R Z7513 u82 82) u89 89),Z3232,Z3232⟩⟩,⟨⟨(R Z723 u74 74),Z5007,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1852,Z5764,Z1852,Z1852⟩,⟨(R Z2677 u115 115),(R (R Z6832 u89 89) u105 105),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3446,(R (R Z7659 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5159,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2010,(R (R Z5984 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2870,(R (R (R Z7108 u21 21) u85 85) u98 98),Z2870,Z2870⟩,⟨Z3665,(R (R Z7748 u98 98) u105 105),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1472,Z5441,Z1472,Z1472⟩,⟨(R u112 Z2287 112),(R (R Z6459 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3114,(R Z7406 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R Z562 u67 67),Z4763,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1646 96),Z5638,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),Z6668,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7534 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z5061,Z772,Z772⟩,⟨Z1886,(R Z5800 u42 42),Z1886,Z1886⟩,⟨Z2749,Z6870,Z2749,Z2749⟩,⟨Z3510,(R (R Z7676 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u32 Z1216 32),Z5217,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z6080,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2973,(R Z7124 u89 89),Z2973,Z2973⟩,⟨Z3724,Z7795,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R u10 Z1315 10),Z5265,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R Z6246 u21 21) u85 85),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3006,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z346,Z4235,Z346,Z346⟩,⟨(R u32 Z1533 32),Z5501,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u105 105),(R (R Z6490 u21 21) u85 85),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3163,(R Z7439 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z633,Z4912,Z633,Z633⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z5710 u42 42),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R u113 Z2508 113),Z6773,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z7560 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5100,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1949,(R Z5840 u42 42),Z1949,Z1949⟩,⟨Z2787,(R (R (R Z6975 u21 21) u85 85) u105 105),Z2787,Z2787⟩,⟨Z3589,(R Z7697 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3849,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1385 u19 19),Z5306,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2223,(R Z6310 u98 98),Z2223,Z2223⟩,⟨(R Z3047 u115 115),(R (R Z7338 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z392,(R Z4564 u42 42),Z392,Z392⟩,⟨(R u32 Z1574 32),Z5557,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),(R Z6560 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3193,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3193,Z3193⟩⟩,⟨⟨(R Z670 u69 69),Z4980,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6819 u21 21) u85 85) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3418,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3418,Z3418⟩⟩,⟨⟨Z1095,Z5139,Z1095,Z1095⟩,⟨Z1984,Z5870,Z1984,Z1984⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7057 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3637,(R (R Z7715 u89 89) u105 105),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R u32 Z1431 32),(R Z5398 u42 42),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R Z6393 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,Z7367,Z3092,Z3092⟩⟩,⟨⟨Z531,Z4677,Z531,Z531⟩,⟨(R u96 Z1607 96),(R Z5610 u42 42),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6608,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3236,(R (R Z7517 u82 82) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z737,(R Z5022 u42 42),Z737,Z737⟩,⟨Z1864,(R Z5771 u42 42),Z1864,Z1864⟩,⟨(R u49 Z2686 49),(R Z6836 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3452,(R (R Z7663 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R Z1172 u21 21),(R Z5173 u42 42),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2016,Z6018,Z2016,Z2016⟩,⟨Z2890,(R (R Z7112 u21 21) u85 85),Z2890,Z2890⟩,⟨Z3677,(R (R Z7752 u98 98) u105 105),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4096 u42 42),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1485,Z5463,Z1485,Z1485⟩,⟨Z2309,(R (R Z6463 u21 21) u85 85),Z2309,Z2309⟩,⟨Z3125,(R Z7410 u82 82),Z3125,Z3125⟩⟩,⟨⟨(R u10 Z567 10),Z4779,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1650 96),Z5649,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z6680,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7539 u82 82) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z5065,Z777,Z777⟩,⟨Z1894,Z5807,Z1894,Z1894⟩,⟨(R Z2759 u50 50),(R Z6894 u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3531,(R (R Z7680 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨(R u96 Z1232 96),Z5235,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z6114 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2982,(R Z7128 u98 98),Z2982,Z2982⟩,⟨Z3756,Z7812,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3821,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5272,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6260,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7313 u82 82) u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z351 u67 67),Z4309,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1547 96),Z5511,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R (R Z6496 u89 89) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3167,(R Z7445 u98 98),Z3167,Z3167⟩⟩,⟨⟨(R Z644 u9 9),Z4926,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1765,(R Z5718 u42 42),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z989,Z5110,Z989,Z989⟩,⟨Z1958,(R Z5846 u42 42),Z1958,Z1958⟩,⟨Z2796,(R (R Z6979 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3596,(R Z7702 u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1404 83),(R Z5345 u42 42),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2233,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2233,Z2233⟩,⟨Z3052,(R (R Z7342 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z405,Z4605,Z405,Z405⟩,⟨(R u32 Z1579 32),(R Z5570 u42 42),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6571,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3207,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3207,Z3207⟩⟩,⟨⟨(R u10 Z678 10),Z4989,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1828,Z5745,Z1828,Z1828⟩,⟨Z2669,(R (R Z6823 u21 21) u85 85),Z2669,Z2669⟩,⟨Z3428,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z1114,Z5143,Z1114,Z1114⟩,⟨Z1993,Z5923,Z1993,Z1993⟩,⟨Z2840,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2840,Z2840⟩,⟨Z3644,(R Z7721 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3878,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1445 96),Z5410,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3100,Z7375,Z3100,Z3100⟩⟩,⟨⟨Z539,Z4708,Z539,Z539⟩,⟨(R u32 Z1629 32),Z5624,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6628,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3252,(R (R (R Z7524 u82 82) u98 98) u105 105),Z3252,Z3252⟩⟩,⟨⟨Z746,(R Z5036 u42 42),Z746,Z746⟩,⟨(R Z1870 u98 98),Z5786,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2698 49),(R Z6843 u98 98),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3462,(R (R (R Z7667 u21 21) u85 85) u105 105),Z3462,Z3462⟩⟩,⟨⟨(R u83 Z1191 83),Z5183,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2020,(R Z6046 u82 82),Z2020,Z2020⟩,⟨(R u113 Z2924 113),(R (R Z7116 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3699,(R Z7760 u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,⟨Z1508,Z5477,Z1508,Z1508⟩,⟨Z2313,(R (R (R Z6468 u21 21) u85 85) u105 105),Z2313,Z2313⟩,⟨Z3137,(R (R Z7426 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨(R Z612 u74 74),Z4854,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1654 96),Z5658,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2477 112),Z6696,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3317,(R Z7544 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1919 u69 69),Z5813,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2774,Z6940,Z2774,Z2774⟩,⟨Z3540,(R (R Z7684 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R u96 Z1241 96),Z5241,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R Z6130 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z7142,Z2988,Z2988⟩,⟨Z3761,(R Z7821 u105 105),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3767,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1255,Z5258,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6149,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,Z7151,Z2994,Z2994⟩⟩,⟨⟨Z310,Z4211,Z310,Z310⟩,⟨(R u32 Z1520 32),Z5484,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,(R (R Z6478 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3150,(R (R Z7431 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z620,Z4874,Z620,Z620⟩,⟨Z1659,(R Z5680 u42 42),Z1659,Z1659⟩,⟨(R u112 Z2482 112),Z6710,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3322,(R (R Z7549 u82 82) u105 105),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5078,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1930,(R Z5819 u42 42),Z1930,Z1930⟩,⟨Z2779,(R (R Z6952 u82 82) u105 105),Z2779,Z2779⟩,⟨Z3559,(R (R Z7689 u89 89) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z5293 u42 42),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2203,Z6278,Z2203,Z2203⟩,⟨Z3031,(R Z7319 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z374,(R Z4444 u42 42),Z374,Z374⟩,⟨(R u96 Z1558 96),Z5541,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R Z6532 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3181,Z7453,Z3181,Z3181⟩⟩,⟨⟨Z657,(R Z4945 u42 42),Z657,Z657⟩,⟨(R (R Z1789 u3 3) u51 51),Z5730,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2645,(R Z6800 u82 82),Z2645,Z2645⟩,⟨Z3385,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z1015,Z5122,Z1015,Z1015⟩,⟨(R Z1971 u98 98),Z5856,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2808 u51 51),(R Z6987 u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3617,(R Z7708 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3862,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1418 32),Z5372,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2238 u105 105),(R (R Z6362 u82 82) u98 98),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3075,(R Z7347 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),Z4644,(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42)⟩,⟨(R u96 Z1600 96),Z5588,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z6582,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3225,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3225,Z3225⟩⟩,⟨⟨Z707,Z5002,Z707,Z707⟩,⟨Z1844,Z5757,Z1844,Z1844⟩,⟨Z2674,(R (R Z6828 u21 21) u85 85),Z2674,Z2674⟩,⟨Z3437,(R (R Z7656 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5148,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2004,(R Z5974 u82 82),Z2004,Z2004⟩,⟨Z2866,(R Z7089 u82 82),Z2866,Z2866⟩,⟨Z3656,(R (R Z7734 u98 98) u105 105),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R u96 Z1457 96),Z5432,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6455 u21 21) u85 85) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3107,(R Z7403 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z557,Z4757,Z557,Z557⟩,⟨(R u96 Z1643 96),(R Z5635 u42 42),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z6648 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3261,(R (R Z7529 u82 82) u98 98),Z3261,Z3261⟩⟩,⟨⟨Z762,Z5058,Z762,Z762⟩,⟨Z1880,(R Z5797 u42 42),Z1880,Z1880⟩,⟨Z2743,(R Z6865 u105 105),Z2743,Z2743⟩,⟨Z3493,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1209 32),Z5203,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,(R Z6062 u98 98),Z2025,Z2025⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R Z7121 u89 89) u105 105),(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,⟨Z3716,Z7784,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3774,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5262,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),Z6162,(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,⟨Z2998,(R Z7157 u105 105),Z2998,Z2998⟩⟩,⟨⟨Z334,Z4224,Z334,Z334⟩,⟨(R u32 Z1530 32),(R Z5490 u42 42),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2337,(R (R Z6486 u21 21) u85 85),Z2337,Z2337⟩,⟨(R Z3156 u117 117),(R Z7435 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z627,Z4904,Z627,Z627⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5692 u42 42),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2487 112),Z6743,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3327,(R Z7554 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5093,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1942,Z5831,Z1942,Z1942⟩,⟨(R Z2783 u117 117),(R (R (R Z6972 u21 21) u85 85) u98 98),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3575,(R (R Z7694 u89 89) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z186,Z3842,Z186,Z186⟩,⟨Z1376,Z5303,Z1376,Z1376⟩,⟨Z2210,(R Z6294 u82 82),Z2210,Z2210⟩,⟨Z3041,(R (R Z7335 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z379,Z4536,Z379,Z379⟩,⟨Z1570,Z5550,Z1570,Z1570⟩,⟨(R u112 Z2385 112),(R Z6548 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3190,Z7465,Z3190,Z3190⟩⟩,⟨⟨(R Z666 u69 69),(R Z4959 u42 42),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5736 u42 42),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6804 u82 82),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3399,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u83 Z1024 83),(R Z5131 u42 42),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R Z1975 u98 98),Z5866,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2822,Z7010,Z2822,Z2822⟩,⟨Z3632,(R (R Z7712 u89 89) u105 105),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z255,Z3868,Z255,Z255⟩,⟨(R u32 Z1425 32),Z5386,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6384 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3081,(R Z7351 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z518,(R Z4668 u42 42),Z518,Z518⟩,⟨(R u96 Z1604 96),Z5602,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2427,(R Z6602 u105 105),Z2427,Z2427⟩,⟨Z3233,(R (R Z7514 u82 82) u89 89),Z3233,Z3233⟩⟩,⟨⟨Z724,Z5011,Z724,Z724⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨(R Z2678 u115 115),(R Z6833 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3447,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3447,Z3447⟩⟩,⟨⟨(R Z1147 u82 82),Z5160,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2013,(R Z5990 u98 98),Z2013,Z2013⟩,⟨Z2872,(R (R Z7109 u21 21) u85 85),Z2872,Z2872⟩,⟨Z3668,(R (R Z7749 u98 98) u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z292,Z4012,Z292,Z292⟩,⟨Z1476,(R Z5447 u42 42),Z1476,Z1476⟩,⟨Z2295,(R (R Z6460 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3115,(R Z7407 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z4769,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1647 96),Z5644,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6670,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7535 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z5062,Z773,Z773⟩,⟨Z1887,(R Z5801 u42 42),Z1887,Z1887⟩,⟨Z2750,Z6878,Z2750,Z2750⟩,⟨Z3514,(R (R Z7677 u21 21) u85 85),Z3514,Z3514⟩⟩,⟨⟨(R u32 Z1218 32),Z5224,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6084,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2975,(R Z7125 u89 89),Z2975,Z2975⟩,⟨Z3733,(R Z7799 u105 105),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z1316,Z5266,Z1316,Z1316⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R Z6248 u21 21) u85 85),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3009,(R (R Z7309 u82 82) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4236,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),Z5502,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u105 105),(R (R Z6491 u21 21) u85 85),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3164,(R Z7441 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z634,(R Z4914 u42 42),Z634,Z634⟩,⟨(R (R Z1735 u2 2) u50 50),Z5712,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2509 113),(R (R Z6781 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,(R Z7563 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5103,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1950,(R Z5841 u42 42),Z1950,Z1950⟩,⟨Z2789,(R (R Z6976 u21 21) u85 85),Z2789,Z2789⟩,⟨Z3591,(R Z7699 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3852,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u83 Z1394 83),Z5331,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2224,Z6320,Z2224,Z2224⟩,⟨(R Z3049 u115 115),(R (R Z7339 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z401,Z4576,Z401,Z401⟩,⟨(R u32 Z1575 32),(R Z5566 u42 42),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z6564 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3201,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4981,Z671,Z671⟩,⟨Z1820,Z5742,Z1820,Z1820⟩,⟨Z2665,(R (R Z6820 u21 21) u85 85),Z2665,Z2665⟩,⟨Z3420,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3420,Z3420⟩⟩,⟨⟨Z1107,Z5140,Z1107,Z1107⟩,⟨Z1989,Z5871,Z1989,Z1989⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7058 u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3639,(R (R Z7716 u89 89) u105 105),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u32 Z1432 32),(R Z5400 u42 42),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z6396 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3093,Z7368,Z3093,Z3093⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4685,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R Z5618 u42 42),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6612,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3248,(R (R Z7519 u82 82) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z738,Z5025,Z738,Z738⟩,⟨(R Z1865 u98 98),(R Z5773 u42 42),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2687 49),(R Z6837 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3455,(R (R Z7664 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R Z1173 u19 19),(R Z5176 u42 42),(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2017,Z6022,Z2017,Z2017⟩,⟨Z2891,(R (R Z7113 u21 21) u85 85),Z2891,Z2891⟩,⟨Z3680,(R (R Z7753 u98 98) u105 105),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1489,(R Z5466 u42 42),Z1489,Z1489⟩,⟨Z2310,(R (R Z6464 u21 21) u85 85),Z2310,Z2310⟩,⟨(R Z3131 u57 57),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z590,Z4804,Z590,Z590⟩,⟨(R u96 Z1651 96),Z5652,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6682,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7540 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5066 u42 42),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1896,Z5809,Z1896,Z1896⟩,⟨Z2771,(R (R Z6920 u21 21) u85 85),Z2771,Z2771⟩,⟨Z3533,(R (R Z7681 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z1235 96),Z5236,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2983,(R (R Z7130 u98 98) u105 105),Z2983,Z2983⟩,⟨Z3758,Z7816,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3823,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5280,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2189,(R Z6268 u105 105),Z2189,Z2189⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7314 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z4344 u42 42),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R Z5514 u42 42),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3175,(R (R Z7446 u98 98) u105 105),Z3175,Z3175⟩⟩,⟨⟨Z645,Z4927,Z645,Z645⟩,⟨Z1770,Z5719,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z6796 u82 82) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3357,Z3357⟩⟩,⟨⟨Z1001,Z5116,Z1001,Z1001⟩,⟨Z1959,(R Z5847 u42 42),Z1959,Z1959⟩,⟨Z2797,(R (R Z6980 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3613,(R Z7704 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3858,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u83 Z1406 83),Z5347,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2234,(R (R (R Z6356 u21 21) u82 82) u85 85),Z2234,Z2234⟩,⟨Z3054,(R (R Z7343 u89 89) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z443 65),Z4613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1580 32),(R Z5571 u42 42),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6572,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3208,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z680,Z4990,Z680,Z680⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨Z2670,(R (R Z6824 u21 21) u85 85),Z2670,Z2670⟩,⟨Z3430,(R (R Z7652 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R Z1119 u21 21),Z5144,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1996,Z5943,Z1996,Z1996⟩,⟨Z2841,(R (R Z7084 u82 82) u89 89),Z2841,Z2841⟩,⟨Z3645,(R Z7724 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3879,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1446 96),Z5411,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,Z7394,Z3101,Z3101⟩⟩,⟨⟨Z541,Z4725,Z541,Z541⟩,⟨(R u32 Z1631 32),(R Z5625 u42 42),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),(R Z6630 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3253,(R (R Z7525 u82 82) u98 98),Z3253,Z3253⟩⟩,⟨⟨Z747,(R Z5037 u42 42),Z747,Z747⟩,⟨Z1871,Z5787,Z1871,Z1871⟩,⟨Z2734,(R Z6849 u105 105),Z2734,Z2734⟩,⟨Z3465,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z1192 83),Z5184,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2021,(R Z6048 u82 82),Z2021,Z2021⟩,⟨(R u113 Z2930 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3701,(R Z7761 u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z302,Z4160,Z302,Z302⟩,⟨(R (R Z1513 u85 85) u89 89),Z5478,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2314,(R (R Z6470 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3138,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3138,Z3138⟩⟩,⟨⟨(R Z613 u74 74),Z4859,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1655 96),Z5661,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2478 112),Z6698,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3318,(R Z7545 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5814,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2775,Z6943,Z2775,Z2775⟩,⟨Z3542,(R (R Z7685 u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R Z6132 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z7143,Z2989,Z2989⟩,⟨Z3762,(R Z7830 u105 105),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1275 u9 9),Z5259,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2074 112),Z6150,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,(R Z7153 u105 105),Z2995,Z2995⟩⟩,⟨⟨Z315,Z4212,Z315,Z315⟩,⟨(R u32 Z1521 32),Z5486,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2331,(R (R Z6480 u21 21) u85 85),Z2331,Z2331⟩,⟨(R Z3152 u117 117),(R (R Z7432 u21 21) u85 85),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z621,(R Z4876 u42 42),Z621,Z621⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5687 u42 42),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2483 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3323,(R (R Z7551 u82 82) u105 105),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5081 u42 42),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1931,(R Z5822 u42 42),Z1931,Z1931⟩,⟨Z2780,(R Z6953 u82 82),Z2780,Z2780⟩,⟨Z3560,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z181,Z3830,Z181,Z181⟩,⟨Z1360,(R Z5296 u42 42),Z1360,Z1360⟩,⟨Z2204,Z6282,Z2204,Z2204⟩,⟨Z3032,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z375,Z4480,Z375,Z375⟩,⟨(R u96 Z1559 96),Z5543,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),(R Z6536 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3182,(R Z7454 u105 105),Z3182,Z3182⟩⟩,⟨⟨Z660,Z4951,Z660,Z660⟩,⟨(R (R Z1791 u3 3) u51 51),Z5731,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2646,(R Z6801 u82 82),Z2646,Z2646⟩,⟨Z3394,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u83 Z1021 83),Z5127,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R Z1972 u98 98),Z5858,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2810 u51 51),(R Z6989 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3618,(R Z7709 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u32 Z1419 32),(R Z5375 u42 42),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2239 u105 105),(R Z6372 u82 82),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3077,(R Z7348 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R Z4652 u42 42),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42)⟩,⟨(R u96 Z1601 96),(R Z5591 u42 42),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z6588,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3226,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3226,Z3226⟩⟩,⟨⟨(R Z719 u74 74),(R Z5005 u42 42),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1850,Z5759,Z1850,Z1850⟩,⟨(R Z2675 u115 115),(R (R Z6829 u89 89) u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3439,(R (R Z7657 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5152,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2007,(R (R Z5982 u21 21) u85 85),Z2007,Z2007⟩,⟨Z2867,(R Z7092 u82 82),Z2867,Z2867⟩,⟨Z3658,(R (R Z7741 u98 98) u105 105),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R u96 Z1458 96),Z5434,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,(R (R Z7404 u82 82) u105 105),Z3108,Z3108⟩⟩,⟨⟨(R Z559 u67 67),Z4758,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1644 96),(R Z5636 u42 42),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z6652 u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3262,(R (R Z7530 u82 82) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z764,Z5059,Z764,Z764⟩,⟨Z1881,(R Z5798 u42 42),Z1881,Z1881⟩,⟨Z2744,(R Z6867 u105 105),Z2744,Z2744⟩,⟨Z3495,(R (R Z7673 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1212 32),Z5211,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2027,(R Z6064 u98 98),Z2027,Z2027⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R Z7122 u89 89),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,⟨Z3719,Z7785,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),Z6166,(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,⟨Z2999,Z7169,Z2999,Z2999⟩⟩,⟨⟨Z335,(R Z4228 u42 42),Z335,Z335⟩,⟨(R u32 Z1531 32),(R Z5492 u42 42),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,(R (R Z6488 u21 21) u85 85),Z2341,Z2341⟩,⟨(R Z3157 u117 117),(R (R Z7437 u89 89) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z628,Z4910,Z628,Z628⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2501 49),(R (R Z6767 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3328,(R Z7555 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z5095 u42 42),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1943,Z5833,Z1943,Z1943⟩,⟨(R Z2784 u117 117),(R (R Z6973 u21 21) u85 85),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3578,(R (R Z7695 u89 89) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z187,Z3847,Z187,Z187⟩,⟨(R Z1381 u19 19),Z5304,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2212,(R (R Z6302 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3044,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3044,Z3044⟩⟩,⟨⟨Z380,Z4556,Z380,Z380⟩,⟨Z1572,(R Z5552 u42 42),Z1572,Z1572⟩,⟨(R u112 Z2386 112),(R Z6552 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3191,Z7466,Z3191,Z3191⟩⟩,⟨⟨(R Z668 u69 69),(R Z4972 u42 42),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5737 u42 42),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6805 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3412,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3412,Z3412⟩⟩,⟨⟨(R u83 Z1025 83),Z5133,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1976 u98 98),Z5867,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2823,(R Z7017 u105 105),Z2823,Z2823⟩,⟨Z3633,(R (R Z7713 u89 89) u105 105),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z256,Z3870,Z256,Z256⟩,⟨(R u32 Z1426 32),Z5388,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6386 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3086,(R (R Z7355 u98 98) u105 105),Z3086,Z3086⟩⟩,⟨⟨Z519,(R Z4672 u42 42),Z519,Z519⟩,⟨(R u96 Z1605 96),Z5603,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R Z6604 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3234,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3234,Z3234⟩⟩,⟨⟨Z735,Z5012,Z735,Z735⟩,⟨Z1854,(R Z5768 u42 42),Z1854,Z1854⟩,⟨(R Z2679 u115 115),(R Z6834 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3449,(R (R Z7661 u21 21) u85 85),Z3449,Z3449⟩⟩,⟨⟨Z1148,Z5167,Z1148,Z1148⟩,⟨Z2014,(R Z6002 u105 105),Z2014,Z2014⟩,⟨Z2878,(R (R Z7110 u21 21) u85 85),Z2878,Z2878⟩,⟨Z3670,(R (R Z7750 u98 98) u105 105),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z293,Z4020,Z293,Z293⟩,⟨Z1479,Z5459,Z1479,Z1479⟩,⟨Z2305,(R (R Z6461 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3120,(R Z7408 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R Z564 u67 67),Z4773,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1648 96),Z5645,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z6672,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7536 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z5063,Z774,Z774⟩,⟨Z1891,Z5803,Z1891,Z1891⟩,⟨Z2754,(R (R Z6889 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3515,(R (R Z7678 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1221 32),(R Z5228 u42 42),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6092,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z7126 u89 89),Z2978,Z2978⟩,⟨Z3735,Z7804,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3813,Z159,Z159⟩,⟨(R u10 Z1317 10),Z5267,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),(R Z6250 u89 89),(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3018,(R (R Z7310 u82 82) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4252,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),Z5505,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,(R (R Z6492 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3165,(R Z7442 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z638,Z4916,Z638,Z638⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),Z5715,(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨(R u113 Z2518 113),(R Z6782 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5104,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1953,(R Z5842 u42 42),Z1953,Z1953⟩,⟨Z2790,(R (R Z6977 u21 21) u85 85),Z2790,Z2790⟩,⟨Z3594,(R Z7700 u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3854,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u83 Z1395 83),Z5342,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2225,(R Z6324 u105 105),Z2225,Z2225⟩,⟨(R Z3050 u115 115),(R (R Z7340 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z403,(R Z4596 u42 42),Z403,Z403⟩,⟨(R u32 Z1576 32),(R Z5567 u42 42),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),(R Z6566 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3202,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u10 Z676 10),(R Z4984 u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1821,Z5743,Z1821,Z1821⟩,⟨Z2667,(R (R Z6821 u21 21) u85 85),Z2667,Z2667⟩,⟨Z3424,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z1112,(R Z5141 u42 42),Z1112,Z1112⟩,⟨Z1990,Z5879,Z1990,Z1990⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7070 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3641,(R (R Z7717 u89 89) u105 105),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z263,Z3876,Z263,Z263⟩,⟨(R u96 Z1440 96),(R Z5402 u42 42),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z6398 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3094,Z7369,Z3094,Z3094⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4692,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1627 32),Z5619,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),Z6620,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3249,(R (R Z7522 u82 82) u98 98),Z3249,Z3249⟩⟩,⟨⟨Z739,Z5027,Z739,Z739⟩,⟨(R Z1866 u98 98),Z5779,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2692 49),(R Z6838 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3456,(R (R Z7665 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u83 Z1180 83),(R Z5177 u42 42),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2018,Z6026,Z2018,Z2018⟩,⟨Z2892,(R (R Z7114 u21 21) u85 85),Z2892,Z2892⟩,⟨Z3684,(R Z7754 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4124,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1490 u21 21),Z5473,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2311,(R (R (R Z6465 u21 21) u85 85) u105 105),Z2311,Z2311⟩,⟨Z3132,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3132,Z3132⟩⟩,⟨⟨Z600,(R Z4831 u42 42),Z600,Z600⟩,⟨(R u96 Z1652 96),(R Z5656 u42 42),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),Z6686,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7542 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1897,Z5811,Z1897,Z1897⟩,⟨Z2772,(R Z6932 u82 82),Z2772,Z2772⟩,⟨Z3534,(R (R Z7682 u21 21) u85 85),Z3534,Z3534⟩⟩,⟨⟨(R u96 Z1236 96),Z5237,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7137,Z2984,Z2984⟩,⟨Z3759,(R Z7818 u105 105),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3825,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5283,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨Z3026,(R Z7315 u82 82),Z3026,Z3026⟩⟩,⟨⟨Z353,Z4345,Z353,Z353⟩,⟨(R u96 Z1549 96),(R Z5535 u42 42),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z6516 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3176,(R Z7448 u98 98),Z3176,Z3176⟩⟩,⟨⟨Z648,(R Z4930 u42 42),Z648,Z648⟩,⟨(R Z1786 u51 51),Z5720,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2553 113),(R Z6797 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z1003,Z5117,Z1003,Z1003⟩,⟨Z1960,(R Z5851 u42 42),Z1960,Z1960⟩,⟨Z2801,(R (R Z6981 u21 21) u85 85),Z2801,Z2801⟩,⟨Z3614,(R (R Z7705 u89 89) u105 105),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3859,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1409 u89 89),Z5352,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2235,(R (R Z6357 u82 82) u89 89),Z2235,Z2235⟩,⟨Z3055,(R Z7344 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4615,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1581 32),Z5579,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R Z6574 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3210,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z695,(R Z4995 u42 42),Z695,Z695⟩,⟨Z1834,Z5748,Z1834,Z1834⟩,⟨Z2671,(R (R Z6825 u21 21) u85 85),Z2671,Z2671⟩,⟨Z3432,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3432,Z3432⟩⟩,⟨⟨Z1121,Z5145,Z1121,Z1121⟩,⟨Z1997,Z5951,Z1997,Z1997⟩,⟨Z2844,(R (R Z7085 u82 82) u98 98),Z2844,Z2844⟩,⟨Z3647,(R Z7725 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z284,Z3880,Z284,Z284⟩,⟨(R u96 Z1450 96),Z5413,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3103,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z542,Z4742,Z542,Z542⟩,⟨(R u32 Z1633 32),(R Z5632 u42 42),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R Z6632 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3254,(R (R Z7526 u82 82) u98 98),Z3254,Z3254⟩⟩,⟨⟨Z748,(R Z5040 u42 42),Z748,Z748⟩,⟨Z1873,Z5792,Z1873,Z1873⟩,⟨Z2736,(R Z6856 u105 105),Z2736,Z2736⟩,⟨Z3467,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3467,Z3467⟩⟩,⟨⟨(R u83 Z1193 83),Z5185,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2022,(R (R Z6054 u21 21) u85 85),Z2022,Z2022⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7118 u89 89) u98 98),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3703,(R Z7769 u105 105),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z304,(R Z4164 u42 42),Z304,Z304⟩,⟨(R (R Z1514 u85 85) u89 89),Z5479,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2315,(R (R Z6472 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3141,(R (R Z7428 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R Z614 u74 74),(R Z4861 u42 42),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1656 96),(R Z5665 u42 42),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),Z6701,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3319,(R (R Z7546 u82 82) u105 105),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5815,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2776,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2776,Z2776⟩,⟨Z3543,(R (R Z7686 u21 21) u85 85),Z3543,Z3543⟩⟩,⟨⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z6137,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,(R Z7145 u105 105),Z2990,Z2990⟩,⟨Z3763,(R Z7831 u105 105),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5260,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2076 112),Z6151,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,(R Z7154 u105 105),Z2996,Z2996⟩⟩,⟨⟨(R Z323 u3 3),Z4216,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1522 32),(R Z5488 u42 42),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,(R (R Z6482 u21 21) u85 85),Z2335,Z2335⟩,⟨(R Z3153 u117 117),(R (R Z7433 u21 21) u85 85),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z622,(R Z4883 u42 42),Z622,Z622⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5690 u42 42),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2484 112),(R Z6720 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3325,(R Z7552 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z894,Z5083,Z894,Z894⟩,⟨Z1934,Z5828,Z1934,Z1934⟩,⟨(R Z2781 u117 117),(R Z6956 u82 82),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3561,(R (R Z7692 u89 89) u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z183,Z3831,Z183,Z183⟩,⟨Z1363,(R Z5297 u42 42),Z1363,Z1363⟩,⟨Z2205,Z6288,Z2205,Z2205⟩,⟨Z3035,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z377,Z4520,Z377,Z377⟩,⟨(R u96 Z1560 96),(R Z5544 u42 42),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),(R Z6538 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3184,Z7460,Z3184,Z3184⟩⟩,⟨⟨Z663,Z4956,Z663,Z663⟩,⟨Z1796,(R Z5732 u42 42),Z1796,Z1796⟩,⟨Z2647,(R Z6802 u82 82),Z2647,Z2647⟩,⟨Z3395,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u83 Z1022 83),Z5128,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R Z1973 u98 98),Z5863,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2813 u51 51),(R Z6990 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3619,(R Z7710 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z249,Z3864,Z249,Z249⟩,⟨(R u32 Z1420 32),Z5382,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2241 u105 105),(R (R Z6374 u82 82) u105 105),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3078,(R Z7349 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R Z4656 u42 42),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42)⟩,⟨(R u96 Z1602 96),Z5592,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6596,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3228,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3228,Z3228⟩⟩,⟨⟨(R Z720 u74 74),Z5006,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1851,Z5762,Z1851,Z1851⟩,⟨(R Z2676 u115 115),(R Z6830 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3445,(R (R Z7658 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5158 u42 42),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2009,(R (R Z5983 u21 21) u85 85),Z2009,Z2009⟩,⟨Z2869,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2869,Z2869⟩,⟨Z3661,(R Z7747 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1466,(R Z5436 u42 42),Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,(R Z7405 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R Z560 u67 67),(R Z4761 u42 42),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1645 96),(R Z5637 u42 42),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),Z6664,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3264,(R (R Z7532 u82 82) u105 105),Z3264,Z3264⟩⟩,⟨⟨Z765,Z5060,Z765,Z765⟩,⟨Z1885,(R Z5799 u42 42),Z1885,Z1885⟩,⟨Z2748,Z6869,Z2748,Z2748⟩,⟨Z3496,(R (R Z7675 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1215 32),Z5213,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,(R Z6074 u105 105),Z2028,Z2028⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z7123 u89 89),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨Z3721,Z7790,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3794,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1312,Z5264,Z1312,Z1312⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6238 u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3005,(R (R Z7295 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z336,Z4232,Z336,Z336⟩,⟨(R u32 Z1532 32),(R Z5493 u42 42),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2342 u105 105),(R (R Z6489 u21 21) u85 85),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3158,(R Z7438 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z632,Z4911,Z632,Z632⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6768 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3333,(R Z7557 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R u83 Z967 83),Z5097,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1948,(R Z5838 u42 42),Z1948,Z1948⟩,⟨(R Z2785 u117 117),(R (R Z6974 u21 21) u85 85),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3579,(R (R Z7696 u89 89) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3848,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨Z2214,(R (R Z6304 u21 21) u85 85),Z2214,Z2214⟩,⟨(R Z3046 u115 115),(R (R Z7337 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z386,Z4560,Z386,Z386⟩,⟨(R u32 Z1573 32),Z5555,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z6556 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3192,Z7474,Z3192,Z3192⟩⟩,⟨⟨(R Z669 u69 69),Z4979,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3417,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z1041 u82 82),Z5138,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨Z2833,(R (R Z7056 u21 21) u85 85),Z2833,Z2833⟩,⟨Z3635,(R (R Z7714 u89 89) u105 105),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z257,Z3873,Z257,Z257⟩,⟨(R u32 Z1430 32),(R Z5397 u42 42),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z6392 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3088,(R Z7357 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨(R u96 Z1606 96),Z5606,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6606,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3235,(R (R Z7516 u82 82) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z736,(R Z5014 u42 42),Z736,Z736⟩,⟨Z1863,(R Z5770 u42 42),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z6835 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3451,(R (R Z7662 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1170 u19 19) u21 21),(R Z5172 u42 42),(R (R Z1170 u19 19) u21 21),(R (R Z1170 u19 19) u21 21)⟩,⟨Z2015,Z6014,Z2015,Z2015⟩,⟨Z2879,(R (R (R Z7111 u21 21) u85 85) u105 105),Z2879,Z2879⟩,⟨Z3675,(R (R Z7751 u98 98) u105 105),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4083,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1482,Z5462,Z1482,Z1482⟩,⟨Z2307,(R (R Z6462 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3121,(R Z7409 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z565,Z4775,Z565,Z565⟩,⟨(R u96 Z1649 96),Z5646,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6676,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7538 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z5064,Z775,Z775⟩,⟨Z1892,Z5805,Z1892,Z1892⟩,⟨(R Z2757 u50 50),(R Z6890 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3528,(R (R Z7679 u21 21) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R u96 Z1229 96),Z5230,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z6100,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2979,(R Z7127 u89 89),Z2979,Z2979⟩,⟨Z3755,Z7811,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3820,Z161,Z161⟩,⟨(R u10 Z1327 10),(R Z5270 u42 42),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),(R Z6254 u98 98),(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7312 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z4288 u42 42),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),Z5508,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z6494 u89 89) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3166,(R Z7443 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R Z643 u9 9),Z4924,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),Z5716,(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z6787,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3351,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5105,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1954,(R Z5845 u42 42),Z1954,Z1954⟩,⟨Z2795,(R (R Z6978 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3595,(R Z7701 u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3855,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u83 Z1403 83),Z5343,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2232,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2232,Z2232⟩,⟨(R Z3051 u115 115),(R (R Z7341 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z404,Z4604,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z5569 u42 42),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6568 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3206,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u10 Z677 10),Z4985,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1822,Z5744,Z1822,Z1822⟩,⟨Z2668,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2668,Z2668⟩,⟨Z3427,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z1113,Z5142,Z1113,Z1113⟩,⟨Z1992,Z5883,Z1992,Z1992⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7075 u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3642,(R Z7719 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z267,Z3877,Z267,Z267⟩,⟨(R u96 Z1444 96),Z5408,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z6400 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3099,Z7373,Z3099,Z3099⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4704,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),Z5621,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),Z6624,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3251,(R (R Z7523 u82 82) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z740,(R Z5029 u42 42),Z740,Z740⟩,⟨Z1869,Z5784,Z1869,Z1869⟩,⟨(R u49 Z2693 49),(R (R Z6841 u98 98) u105 105),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3460,(R (R Z7666 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u83 Z1181 83),Z5178,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2019,Z6038,Z2019,Z2019⟩,⟨(R u113 Z2921 113),(R (R Z7115 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3697,(R Z7756 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4147,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1502,(R Z5474 u42 42),Z1502,Z1502⟩,⟨Z2312,(R (R (R Z6466 u21 21) u85 85) u105 105),Z2312,Z2312⟩,⟨Z3134,(R (R Z7425 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z611,Z4834,Z611,Z611⟩,⟨(R u96 Z1653 96),Z5657,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),Z6688,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7543 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,Z5812,Z1899,Z1899⟩,⟨Z2773,(R (R Z6934 u21 21) u85 85),Z2773,Z2773⟩,⟨Z3536,(R (R Z7683 u21 21) u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u96 Z1238 96),(R Z5240 u42 42),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R Z6126 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z7139,Z2985,Z2985⟩,⟨Z3760,(R Z7819 u105 105),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z3826,Z178,Z178⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5287,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2193,Z6272,Z2193,Z2193⟩,⟨Z3028,(R Z7316 u82 82),Z3028,Z3028⟩⟩,⟨⟨Z354,Z4431,Z354,Z354⟩,⟨(R u96 Z1556 96),Z5537,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z6524 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3179,(R Z7450 u98 98),Z3179,Z3179⟩⟩,⟨⟨Z651,Z4932,Z651,Z651⟩,⟨(R Z1787 u3 3),Z5723,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2574 u82 82) u98 98),(R Z6798 u82 82),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3375,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1005,Z5118,Z1005,Z1005⟩,⟨Z1966,(R Z5852 u42 42),Z1966,Z1966⟩,⟨Z2802,(R (R Z6985 u89 89) u105 105),Z2802,Z2802⟩,⟨Z3615,(R Z7706 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3860,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R Z2236 u105 105),(R (R Z6359 u82 82) u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3056,(R Z7345 u89 89),Z3056,Z3056⟩⟩,⟨⟨(R u10 Z471 10),Z4616,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1582 32),Z5582,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R Z6576 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3211,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z705,Z4996,Z705,Z705⟩,⟨Z1839,Z5750,Z1839,Z1839⟩,⟨Z2672,(R (R Z6826 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3433,(R (R Z7654 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z1137,Z5146,Z1137,Z1137⟩,⟨Z1998,Z5954,Z1998,Z1998⟩,⟨Z2864,(R Z7086 u82 82),Z2864,Z2864⟩,⟨Z3649,(R Z7728 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R u96 Z1452 96),Z5427,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3104,(R (R Z7400 u82 82) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z548,(R Z4744 u42 42),Z548,Z548⟩,⟨(R u32 Z1634 32),(R Z5633 u42 42),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2437 112),(R Z6640 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3255,(R (R Z7527 u82 82) u98 98),Z3255,Z3255⟩⟩,⟨⟨Z749,(R Z5041 u42 42),Z749,Z749⟩,⟨Z1874,Z5794,Z1874,Z1874⟩,⟨Z2738,(R Z6863 u105 105),Z2738,Z2738⟩,⟨Z3488,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3488,Z3488⟩⟩,⟨⟨(R Z1198 u85 85),Z5186,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2023,(R (R Z6056 u21 21) u85 85),Z2023,Z2023⟩,⟨Z2946,(R Z7119 u89 89),Z2946,Z2946⟩,⟨Z3704,Z7775,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z308,Z4171,Z308,Z308⟩,⟨(R Z1515 u89 89),Z5480,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2319,(R (R Z6474 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3144,(R (R Z7429 u21 21) u85 85),Z3144,Z3144⟩⟩,⟨⟨(R Z617 u74 74),Z4863,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),(R Z5673 u42 42),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),Z6704,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3320,(R (R Z7547 u82 82) u105 105),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5816,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2777,(R (R Z6948 u82 82) u89 89),Z2777,Z2777⟩,⟨Z3553,(R (R Z7687 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1245 96),(R Z5251 u42 42),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6139,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z7146,Z2991,Z2991⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30691 ok30691)
