import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 7449468943) (lf 7822239225953552613400) (lf 7449468943) (lf 7449468943)) (node (lf 7583965201) (lf 9298276005921082507318) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014928) (lf 1071934784021938190) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 918828892453732493) (lf 711647910458277904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107986675685179542) (lf 6863008536317934354460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 141303216980001) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 15838576666) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252047979033116695) (lf 1135002771931029550) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 8043681222930297585694) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 137449758998554) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 9224434995226674561094) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843072142) (lf 8043618164838932889616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 972891882211819656) (lf 7600878309163263246382) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136904835670185) (lf 1157562558757945448) (lf 136904835670185) (lf 136904835670185)) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3162479) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 9150485864056349065240) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157846519874) (lf 8043744288718243676218) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727329169461) (lf 127552879132686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927828394321764490) (lf 83571339976728) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622761) (lf 8043735265026314502172) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 725157614727577612) (lf 5973401625) (lf 5973401625)) (node (lf 1135045111048782010) (lf 127554489745446) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10330428900450345598984) (lf 927851479636181059) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1056829) (lf 8855220874082240544808) (lf 1056829) (lf 1056829)) (node (lf 14967070935) (lf 2105394) (lf 14967070935) (lf 14967070935)) (lf 3260687)) (node (node (lf 1368103) (lf 6715326495137909162008) (lf 1368103) (lf 1368103)) (node (lf 128656686547082) (lf 8855337970971087274030) (lf 128656686547082) (lf 128656686547082)) (node (lf 62129722466349) (lf 82472499068936) (lf 62129722466349) (lf 62129722466349)) (lf 3375425))) (node (node (node (lf 1812045835) (lf 3228023) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 1080947481909264408) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045651) (lf 927851482857455688) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511255) (lf 1107967979624284182) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316511015053) (lf 927828389891956766) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451705696443) (lf 7822176178857304195102) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 141296774037518) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180253) (lf 16778215474) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10404368998033204142090) (lf 113258154016835) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1450145) (lf 7600959370658021179432) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 17248698450) (lf 663585) (lf 663585)) (lf 3473689)) (node (node (lf 11879653543) (lf 7379454317788934766616) (lf 11879653543) (lf 11879653543)) (node (lf 61028331806735) (lf 981880384734838830) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218401956012) (lf 78074720927756) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3539273))) (node (node (node (lf 42333143932933) (lf 3342715) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508503) (lf 9150296715071022415900) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 1117005965742243918) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928128694) (lf 137449020801046) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14295474329) (lf 900814488306475052) (lf 14295474329) (lf 14295474329)) (node (lf 12685107381) (lf 8043600158137004769310) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 1157552657650221078) (lf 1810525) (lf 1810525)) (node (lf 1056895) (lf 134154512400466) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870935) (lf 1135043453861691459) (lf 34636696870935) (lf 34636696870935)) (node (lf 14362935495) (lf 9297942734051098345516) (lf 14362935495) (lf 14362935495)) (node (lf 9445732885817342951584) (lf 1157554859894734918) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522847)) (node (node (lf 7315365933) (lf 7600842268271616311320) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 9297996782744185028662) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317913600174) (lf 129751768203276) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3293523)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 9297978751853001097240) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448465) (lf 7822320309438543102010) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 747675606824828942) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 43433863553039) (lf 900799095143686160) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 7527109337371195686940) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 1157502079175065608) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979451) (lf 16778215450) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100615985504407) (lf 1135007169977540662) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 918821193858514974) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 17248337958) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 270361) (lf 8043744265628499492880) (lf 270361) (lf 270361)) (node (lf 1044953874766045320) (lf 9150404811357684154414) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136355079848104) (lf 1126029660020228204) (lf 136355079848104) (lf 136355079848104)) (lf 3457327))) (node (node (node (lf 9740205152083120300036) (lf 3285391) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3288670225) (lf 918817895323631640) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 9298140900131284402234) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 135249460641806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 900805692213452828) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 88520081686540) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 137450094542886) (lf 2072701) (lf 2072701))) (node (node (lf 10268893321) (lf 1117002666804314179) (lf 10268893321) (lf 10268893321)) (node (lf 1564861) (lf 7600869298665473605672) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 141303082745906) (lf 14967038111) (lf 14967038111)) (lf 3440913)) (node (node (lf 161631833489447) (lf 7600770210677578252312) (lf 161631833489447) (lf 161631833489447)) (node (lf 1495254456089575501) (lf 9298077843139431333934) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1639371844329504812) (lf 9127215112) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506497))) (node (node (node (lf 221195) (lf 3342711) (lf 221195) (lf 221195)) (node (lf 168229171806259) (lf 6346391615862070296604) (lf 168229171806259) (lf 168229171806259)) (node (lf 1531287651155116117) (lf 1135017065716875336) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537923154006) (lf 1044917583901769750) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252850312) (lf 1080950779504255006) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16778772667) (lf 7379472335485979164702) (lf 16778772667) (lf 16778772667)) (node (lf 67626341195859) (lf 1157552657113350158) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513899808129212) (lf 1107994367903711282) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537051025421) (lf 116556688949315) (lf 33537051025421) (lf 33537051025421)) (node (lf 581699) (lf 9150485872852442087464) (lf 581699) (lf 581699)) (node (lf 1827025) (lf 15972810785) (lf 1827025) (lf 1827025)) (lf 3244315)) (node (node (lf 128104447402121) (lf 7895963151853741735960) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879407095878) (lf 9298276001523035996206) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826572574799) (lf 76969169600524) (lf 69826572574799) (lf 69826572574799)) (lf 3457357))) (node (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258007) (lf 6862945485923151052828) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 1080981566769725526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440295513) (lf 891803990382395418) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 116558702772370) (lf 1080958476085649452) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685058221) (lf 7600896314765679738910) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1157560354231730198) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 130857453863016) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431771) (lf 5829873768000938803216) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259986953) (lf 837764097147093036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1157552661676752978) (lf 1908841) (lf 1908841)) (lf 3309863)) (node (node (lf 15906250925) (lf 8855220865286147522584) (lf 15906250925) (lf 15906250925)) (node (lf 131405532684431) (lf 9150485880549023481910) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 137448349712396) (lf 62129856946281) (lf 62129856946281)) (lf 3473749)))) (node (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 855780697969049742) (lf 7896044216647034552344) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 9298059835337991585850) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 9224119712466432475150) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961593105863934074890) (lf 1080943082922860560) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639541) (lf 8855274910680699322396) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 10805641224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702429936701104186) (lf 1126035154961088538) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 118209782145171) (lf 927843783054745658) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 8855419026968287068190) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 1157554857747251238) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 1319065) (lf 6198808653873847435288) (lf 1319065) (lf 1319065)) (node (lf 15772377293) (lf 8043618181331607306286) (lf 15772377293) (lf 15772377293)) (node (lf 16846266603) (lf 1157562559160598638) (lf 16846266603) (lf 16846266603)) (lf 3309875))) (node (node (node (lf 110512261243017) (lf 3408241) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 8855364980474223640600) (lf 11879702697) (lf 11879702697)) (node (lf 133605361344659) (lf 9298276008120105762874) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641074869) (lf 9224263827654508593166) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898505) (lf 1116978477548462108) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341811) (lf 1134992876461064220) (lf 4228341811) (lf 4228341811)) (node (lf 14564384969) (lf 1157552656979132428) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 9076861025044543668262) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029859676187) (lf 1117004865827602499) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 7822239234749645635624) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 141304022384690) (lf 778321) (lf 778321)) (lf 3211543)) (node (node (lf 11678318759) (lf 8855148807692109463576) (lf 11678318759) (lf 11678318759)) (node (lf 15906513101) (lf 9150539919346505515054) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639757) (lf 115457848393736) (lf 139104127639757) (lf 139104127639757)) (lf 3227975))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 1387172460931514421) (lf 6862900449926877265948) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14832804051) (lf 1135019264740130892) (lf 14832804051) (lf 14832804051)) (node (lf 136905775538391) (lf 1125982378402398230) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161207443) (lf 783718698635870248) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 6862972508620426952734) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185242) (lf 1157560353694859278) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827243663423) (lf 129755660517446) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10478164998020239958042) (lf 117656200593475) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12027664488512367419458) (lf 8855364989270316662824) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 17248993398) (lf 1810641) (lf 1810641)) (lf 3375389)) (node (node (lf 8560118009301034123400) (lf 756688308737998872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322920488879339913230) (lf 819754096684089396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1648386740367253550) (lf 91268860657676) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3408207))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 8043555121041219354652) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1080983765792981082) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 1107976775717404698) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 900815587818102830) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 8855274911780210950174) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1318938) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431759) (lf 702640715162943504) (lf 52231030431759) (lf 52231030431759)) (node (lf 99135754527527676485877768) (lf 981879285223211052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1157560358258262098) (lf 66527500509225) (lf 66527500509225)) (lf 3506473)) (node (node (lf 1062952877965025420) (lf 6715425574329711493144) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465225) (lf 9150512902146787754038) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184944) (lf 675618012786769934) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3473751)))) (node (node (node (node (lf 40133852209157) (lf 3228009) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715618958) (lf 7822320290746845429784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 50033618231379) (lf 8855364999165921312826) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1107963581577969678) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 711652308504789016) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 8043681221830785957916) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1071945231127920648) (lf 1777753) (lf 1777753)) (node (lf 139105067229371) (lf 1098969576328544294) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 963870386017198226) (lf 1080966172667043898) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516153) (lf 1080950780444147742) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 1157562554328760358) (lf 6376054815) (lf 6376054815)) (lf 3293453)) (node (node (lf 12081004712) (lf 6198817661073102192664) (lf 12081004712) (lf 12081004712)) (node (lf 14698537099) (lf 7600959373956556062766) (lf 14698537099) (lf 14698537099)) (node (lf 2056427) (lf 1157562559697469558) (lf 2056427) (lf 2056427)) (lf 3506487))) (node (node (node (lf 109962438312073) (lf 3506545) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879686289) (lf 7896161310237346398232) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970819895442) (lf 9298077857433082495048) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1117027414004367540) (lf 747680004065935382) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82209907429036952849072140) (lf 819741998096760862) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 6715371534432717832222) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 1157507577135939598) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 15838576690) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859659787) (lf 981897974504865859) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105533) (lf 7379535391378320605224) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 17248600134) (lf 729169) (lf 729169)) (lf 3326231)) (node (node (lf 57728185999399) (lf 6420223625954293252120) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906480269) (lf 9298122879135705120814) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 134149546344456) (lf 132507057627309) (lf 132507057627309)) (lf 3408201))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443220149) (lf 7822131141761518780444) (lf 16443220149) (lf 16443220149)) (node (lf 48934106587159) (lf 981897976920883278) (lf 48934106587159) (lf 48934106587159)) (node (lf 136356019716310) (lf 129752439291926) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 12147990675) (lf 1116985074618228776) (lf 12147990675) (lf 12147990675)) (node (lf 8389107765) (lf 7379508364282998194206) (lf 8389107765) (lf 8389107765)) (node (lf 14967070931) (lf 10805755926) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634616894) (lf 137452242026566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14832607389) (lf 119855223881795) (lf 14832607389) (lf 14832607389)) (node (lf 118211393167559) (lf 9150548923247225389096) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 17249026170) (lf 2105561) (lf 2105561)) (lf 3490077)) (node (node (lf 163831125213194) (lf 6715398552731947221016) (lf 163831125213194) (lf 163831125213194)) (node (lf 131405666967751) (lf 918833288486420532) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 9395650572) (lf 132507191861423) (lf 132507191861423)) (lf 3539279))) (node (node (node (lf 774704907479523466) (lf 3473791) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135801968320663) (lf 8043564128240474112028) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1135043453995942008) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 130849266090010) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447049751) (lf 963865983540813870) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 7527172388865490616350) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 141303082745882) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 137454926381166) (lf 3260675) (lf 3260675))) (node (node (lf 855771900802154638) (lf 9297870661063897497616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128107668906183) (lf 9150395804158429397038) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 1157555961688080488) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244331)) (node (node (lf 3154436111) (lf 6863008534118911098904) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 8855401025763917086774) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 747675606019424270) (lf 132507192107241) (lf 132507192107241)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 61026049777679) (lf 7896026202248525037592) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 1116992771602710582) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014896) (lf 1098956382188814350) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1171471) (lf 774698305241579536) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8043600157037493141532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 141303619682337) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854496202495295672) (lf 15972810778) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 87421443301523) (lf 95665967882286) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243487) (lf 9150485867354883948574) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 141304022384666) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 9224444002425929318470) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 837748703984304144) (lf 1318945) (lf 1318945)) (node (lf 1044949476249747592) (lf 7822239238048180518958) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355549880520) (lf 1157555961956515948) (lf 136355549880520) (lf 136355549880520)) (lf 3440941))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 9298059816646293913624) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 9298122885732774887482) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 129751902421006) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 927837190414786698) (lf 711654507528044572) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622745) (lf 8043744272225569259548) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 1157503178955145228) (lf 5973385289) (lf 5973385289)) (node (lf 1135045110511911098) (lf 129753513033766) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10330573028833030774806) (lf 954873077803057219) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 9150368779262130241576) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 141300532297778) (lf 14967070927) (lf 14967070927)) (lf 3293455)) (node (node (lf 1324087980348211239) (lf 6862900447727854010392) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128657491853450) (lf 9150485876150976970798) (lf 128657491853450) (lf 128657491853450)) (node (lf 68726792233005) (lf 9127018504) (lf 68726792233005) (lf 68726792233005)) (lf 3408193))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 32439284441139) (lf 1116976278928293912) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230546) (lf 9150539933640156676168) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511223) (lf 1125982378402201622) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6493974569610265067656) (lf 954849988058832926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137451705696443) (lf 8043537107742221467678) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 10805690382) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 1044943972181000242) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10404369013426366930954) (lf 963886874261880899) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105521) (lf 7822320299542938452008) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 17248878696) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073)) (node (node (lf 12416524455) (lf 7527028270378879615000) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 9150666020136072118318) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135037413930401964) (lf 7305550241306580729868) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375437))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161715) (lf 9297870667660967264284) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907479) (lf 1135020364251758670) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 9224443976037650251798) (lf 2039929) (lf 2039929))) (node (node (lf 14295670937) (lf 918828887084392492) (lf 14295670937) (lf 14295670937)) (node (lf 12685107373) (lf 819742002056183838) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1157554856673509398) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 135254024044626) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915351) (lf 136347898544195) (lf 52228882915351) (lf 52228882915351)) (node (lf 14362984647) (lf 783720901618548780) (lf 14362984647) (lf 14362984647)) (node (lf 2900034) (lf 1157555959406379078) (lf 2900034) (lf 2900034)) (lf 3211559)) (node (node (lf 7315234829) (lf 7822203197156533583896) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 837769594705231926) (lf 14966972559) (lf 14966972559)) (node (lf 131957436039342) (lf 130851279847436) (lf 131957436039342) (lf 131957436039342)) (lf 3342675)))) (node (node (node (node (lf 1196170) (lf 3195235) (lf 1196170) (lf 1196170)) (node (lf 105015105872015) (lf 819738703521300504) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 7896107285733515526202) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 91268994875406) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 927820693310562320) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 7600896313666168111132) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 1157503178686709768) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727731871803) (lf 1126008766681628698) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118208171548823) (lf 100064014393398) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 8043708244528061857822) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1157533967026012198) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 270353) (lf 1080943083862753296) (lf 270353) (lf 270353)) (node (lf 14698537165) (lf 9297978763947629002798) (lf 14698537165) (lf 14698537165)) (node (lf 1117024664621220008) (lf 1157559260625666158) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195187))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 7822347312344609701912) (lf 7583703081) (lf 7583703081)) (node (lf 120410819158163) (lf 981886981804605498) (lf 120410819158163) (lf 120410819158163)) (node (lf 134706483601589) (lf 137448483930126) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9346855575561) (lf 963856087936163868) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 9298140883638609985564) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 141296639819788) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084845) (lf 8707755006783841157158) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307280507017) (lf 1135017065582231619) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 7896017203845363302440) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 141303216980018) (lf 14966972575) (lf 14966972575)) (lf 3457297)) (node (node (lf 161631833538599) (lf 7822131139562495524888) (lf 161631833538599) (lf 161631833538599)) (node (lf 1495245659191222284) (lf 918829989951537198) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1639378441399271468) (lf 1044909887320375304) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3522881))) (node (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 954875279644983372) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537923153974) (lf 1062931982679687190) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252833928) (lf 1116979577060089886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548349) (lf 8043555122140730982430) (lf 1548349) (lf 1548349)) (node (lf 67626341195803) (lf 1157554856136638478) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872510601273245884) (lf 1126008766681628722) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237069837) (lf 981902372551442499) (lf 51129237069837) (lf 51129237069837)) (node (lf 680003) (lf 9298059825442386935848) (lf 680003) (lf 680003)) (node (lf 2105567) (lf 17248927854) (lf 2105567) (lf 2105567)) (lf 3277083)) (node (node (lf 15637815465) (lf 8043537104443686584344) (lf 15637815465) (lf 15637815465)) (node (lf 12322848423588720590862) (lf 1116988373556199470) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826572574767) (lf 9395453964) (lf 69826572574767) (lf 69826572574767)) (lf 3490125))) (node (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 65425170161687) (lf 7379454319987958022172) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511432038939215151126) (lf 9298276023513268551766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 945847186716147738) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 116560313385106) (lf 1135001672419401772) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685058205) (lf 7822257243650597011486) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1125988427595989014) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 135255500439656) (lf 2105593) (lf 2105593))) (node (node (lf 34636696838159) (lf 6715317483540607893520) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101532535098593321030) (lf 918828890439909420) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 1157554860700041298) (lf 66528037642313) (lf 66528037642313)) (lf 3326247)) (node (node (lf 12684992653) (lf 9150368770466037219352) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 900819989488533558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 9224263826554996965388) (lf 62129856946257) (lf 62129856946257)) (lf 3539285)))) (node (node (node (node (lf 13745036271621) (lf 3342691) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176731410598) (lf 8043618169236979400728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027399313) (lf 900822188511789114) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 9529868302) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105864873598986) (lf 1116971880478695440) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 17248092168) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702428837122097210) (lf 11140481062) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 118209782210711) (lf 954865381221621818) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 9150566932148176764958) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 1157555957258895398) (lf 6376087583) (lf 6376087583)) (lf 3178761)) (node (node (lf 1319057) (lf 6862891440528599253016) (lf 1319057) (lf 1319057)) (node (lf 14698520715) (lf 9297996778346138517550) (lf 14698520715) (lf 14698520715)) (node (lf 1941739) (lf 1157560360539963508) (lf 1941739) (lf 1941739)) (lf 3326259))) (node (node (node (lf 92369178460297) (lf 3441009) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702673) (lf 9150512885654113337368) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954121427) (lf 1116994970625966138) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664330421) (lf 9076870019049658892302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26939175837705) (lf 85770363232284) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228341787) (lf 6346436652957855711262) (lf 4228341787) (lf 4228341787)) (node (lf 16711885015) (lf 1157554856002420748) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 13288128562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50029725442059) (lf 1135019264605519939) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548473) (lf 8043600163634562908200) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 13288128545) (lf 761945) (lf 761945)) (lf 3227927)) (node (node (lf 12215189671) (lf 9150296712871999160344) (lf 12215189671) (lf 12215189671)) (node (lf 14027432077) (lf 9298113871936450363438) (lf 14027432077) (lf 14027432077)) (node (lf 130307900154029) (lf 127552476479496) (lf 130307900154029) (lf 130307900154029)) (lf 3293511))) (node (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515701) (lf 7379409283991684235292) (lf 1515701) (lf 1515701)) (node (lf 16443416787) (lf 9150548944137946316878) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538359) (lf 108861718052886) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10537345171) (lf 837761894164414504) (lf 10537345171) (lf 10537345171)) (node (lf 8389107771) (lf 7379481342685233922078) (lf 8389107771) (lf 8389107771)) (node (lf 14832853203) (lf 1157516373765963798) (lf 14832853203) (lf 14832853203)) (node (lf 69826975227999) (lf 130855172161606) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85837127663781805736280076) (lf 1080983764853276739) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468216364308684866) (lf 9150512894450206359592) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105565) (lf 16778215457) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 3959808045) (lf 6420241640352802766872) (lf 3959808045) (lf 3959808045)) (node (lf 14027448519) (lf 8043618184630142189620) (lf 14027448519) (lf 14027448519)) (node (lf 1648379043718479918) (lf 7305658327697637818380) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3440975))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 9298276025712291807322) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 1125991174495322138) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30238650343447) (lf 918829986596020270) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 9150422816960100646942) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 2105370) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 137454792163436) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550798358) (lf 6715326490739862650896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101532535098593320968) (lf 1080958477025542188) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1621361844068098120) (lf 1126015366369067090) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522857)) (node (node (lf 1433647) (lf 7379508360984463310872) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 927841587252805686) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 82472901722126) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359067)))) (node (node (node (node (lf 40134925950981) (lf 3178861) (lf 40134925950981) (lf 40134925950981)) (node (lf 1071961176664227982) (lf 7896107267041817853976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470404365078758056002) (lf 9298086856935755857978) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727597867093) (lf 1125977980355887118) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113810124955787) (lf 837753098071392280) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639145) (lf 8043699236229295472668) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 1098966828892192776) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 1125991174495420454) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 963870386419859607) (lf 1116994970222878778) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516145) (lf 1134993975972691998) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 409633) (lf 8523604047) (lf 8523604047)) (lf 3162383)) (node (node (lf 1409192) (lf 6346391613663047041048) (lf 1409192) (lf 1409192)) (node (lf 15772278923) (lf 7822320302841473335342) (lf 15772278923) (lf 15772278923)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613)) (lf 3522871))) (node (node (node (lf 900812294652559497) (lf 3539313) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 8043744270026546003992) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954113170) (lf 918844283602698312) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135041812513849524) (lf 82466727739414) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82209907429036952849072136) (lf 837756396606275614) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 6862945487022662680606) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 88520215707662) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 15972810802) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 1080977167783411779) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 7600896320263237877800) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 14093533217) (lf 1056857) (lf 1056857)) (lf 3375385)) (node (node (lf 10920724719606218145800) (lf 6641584554839210524696) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062970472298815628) (lf 963865986225324078) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127393965) (lf 135249057988616) (lf 139104127393965) (lf 139104127393965)) (lf 3424585))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 42333143965709) (lf 42333143965709)) (node (lf 2007221) (lf 7895918118056491204636) (lf 2007221) (lf 2007221)) (node (lf 52232641470487) (lf 9150666037728258162766) (lf 52232641470487) (lf 52232641470487)) (node (lf 136356019716278) (lf 130851950936086) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 14295474323) (lf 92367432998952) (lf 14295474323) (lf 14295474323)) (node (lf 4094009373) (lf 8043591150937750011934) (lf 4094009373) (lf 4094009373)) (node (lf 16846151899) (lf 10067386390) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186097745982) (lf 127557442535506) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990895282853224588) (lf 1117024657037197379) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117661570236615) (lf 1080956278002286632) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 1157540566243360838) (lf 1777825) (lf 1777825)) (lf 3522845)) (node (node (lf 163831125229578) (lf 6862972505321892069400) (lf 163831125229578) (lf 163831125229578)) (node (lf 14966972615) (lf 1080962875072053300) (lf 14966972615) (lf 14966972615)) (node (lf 131407411798191) (lf 108861046964236) (lf 131407411798191) (lf 131407411798191)) (lf 3195219))) (node (node (node (lf 918820095555379338) (lf 3506559) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 855785096552431766) (lf 783712105525526556) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 88520082333708) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360920) (lf 13288128538) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252030385236410391) (lf 981880382318731310) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341883) (lf 7600959365160463040542) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 141303216979994) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 135256305746036) (lf 3285391) (lf 3285391))) (node (node (lf 999887088878010510) (lf 774698309201002512) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 119310502125705) (lf 810743598894448686) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 1157559260223012968) (lf 136905372803273) (lf 136905372803273)) (lf 3260715)) (node (node (lf 7449468967) (lf 7379517368183718068248) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 963870384271835190) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107217) (lf 78068681228302) (lf 132507192107217) (lf 132507192107217)) (lf 3375457))))) (node (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 91277957943850287122137102) (lf 8043600154838469885976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 1135007170112225334) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 1107963581577773070) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 25840603766799) (lf 783705504496336912) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220062870) (lf 819740902544556060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116164759) (lf 134151224172660) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 16375513114) (lf 2056315) (lf 2056315))) (node (node (lf 100615582834835) (lf 98964502765620) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341871) (lf 9298059819944828796958) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 141298384650278) (lf 16980353229) (lf 16980353229)) (lf 3391749)) (node (node (lf 270367) (lf 8043681215233716191248) (lf 270367) (lf 270367)) (node (lf 1044953874296258696) (lf 7896026214343152943150) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136355549880488) (lf 1157559260491448428) (lf 136355549880488) (lf 136355549880488)) (lf 3457325))) (node (node (node (lf 9740061028098951421956) (lf 3244399) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3288702993) (lf 900803496814116888) (lf 3288702993) (lf 3288702993)) (node (lf 133605092925651) (lf 8855419042361449857082) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407239156768820) (lf 130851414065166) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 927837191354318991) (lf 783712101566103580) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622837) (lf 9298122869240100470812) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 88520081489932) (lf 8120901717) (lf 8120901717)) (node (lf 9298289549712696230074) (lf 130853024677926) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 963880277192015939) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056825) (lf 6715425583125804515368) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 141301337702450) (lf 14967070879) (lf 14967070879)) (lf 3375377)) (node (node (lf 1324087980348211239) (lf 7379409281792660979736) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128657491869834) (lf 9298059828740921819182) (lf 128657491869834) (lf 128657491869834)) (node (lf 1639378441600868428) (lf 891787497707880456) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3440961))) (node (node (node (lf 1812062219) (lf 3277175) (lf 1812062219) (lf 1812062219)) (node (lf 168228903354419) (lf 1134990677437808664) (lf 168228903354419) (lf 168228903354419)) (node (lf 1531274456747122770) (lf 9150548940839411433544) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 66528440148023) (lf 91269531746326) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674566190327676371080) (lf 963857187447791646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9150341752166807830558) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398278171) (lf 17248141326) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 1062958370958917682) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404369013426501148682) (lf 1080980466318344259) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105505) (lf 7896107275837910876200) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 15839010924) (lf 1827037) (lf 1827037)) (lf 3522841)) (node (node (lf 11342766217) (lf 7600815246673852039192) (lf 11342766217) (lf 11342766217)) (node (lf 61028197523471) (lf 9298239972726016966702) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399170220) (lf 82472767504396) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3391821))) (node (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 711654511487467548) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1080980467258097748) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 91262820859930) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295670941) (lf 927836086473351212) (lf 14295670941) (lf 14295670941)) (node (lf 12685107357) (lf 7379535385880762466334) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1157555956185153558) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 137453047332946) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 138546921832515) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 819749698637578284) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1157559257941311558) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 11068532865974057410572) (lf 7895990173451506008088) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040714383) (lf 7822320307239519846454) (lf 16040714383) (lf 16040714383)) (node (lf 131407344681134) (lf 134149814779916) (lf 131407344681134) (lf 131407344681134)) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 131404458746023) (lf 7379535382582227583000) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 8043681238323460374586) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 8781397854696597929998) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961448981879765196810) (lf 963849490866397200) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639543) (lf 7822257242551085383708) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 725162012505718792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 1071984262045827098) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118209782161559) (lf 900822184887869498) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 8043735266125826129950) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1157540564095877158) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 1319071) (lf 1134986279391297552) (lf 1319071) (lf 1319071)) (node (lf 15772278989) (lf 819750798149206062) (lf 15772278989) (lf 15772278989)) (node (lf 1117024664621220008) (lf 1157560360137310318) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227955))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 7896134288639582126104) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 9298239979323086733370) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 8707754993589701623822) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898509) (lf 981870486714081308) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 981870489130188828) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 10805673996) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 8781541983078813581350) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7969822190145161576584) (lf 109959619084355) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564849) (lf 7379517376979811090472) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 141303619682354) (lf 778333) (lf 778333)) (lf 3490065)) (node (node (lf 100617059377319) (lf 7895918115857467949080) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285802504204) (lf 9150512897748741242926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057873101) (lf 1098953083654127624) (lf 132507057873101) (lf 132507057873101)) (lf 3547567))) (node (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 1387141674337476658) (lf 6641539521041959993372) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14564368595) (lf 1080976069211586636) (lf 14564368595) (lf 14564368595)) (node (lf 1684412239320891446) (lf 1071939182068645910) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237139) (lf 1134993975838007326) (lf 1237139) (lf 1237139)) (node (lf 4094124085) (lf 774706005782396958) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 1157555955648282638) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 115462009143366) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10478020867438799962124) (lf 1080981565829988419) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 900812292907139112) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 16375881844) (lf 1826977) (lf 1826977)) (lf 3293467)) (node (node (lf 15637881001) (lf 9150341748868272947224) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758518798) (lf 1135002772065714222) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856700463) (lf 891789696731136012) (lf 62129856700463) (lf 62129856700463)) (lf 3539277))) (node (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 8043537106642709839900) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 1135024762298269782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 1071947978161569818) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 116560313417874) (lf 94566456254508) (lf 116560313417874) (lf 116560313417874)) (node (lf 16980091061) (lf 7896044219945569435678) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1157562553255018518) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 137454523727976) (lf 2105585) (lf 2105585))) (node (node (lf 52228882882575) (lf 6862891436130552741904) (lf 52228882882575) (lf 52228882882575)) (node (lf 12101460473106039095304) (lf 927836089694666796) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528037642281) (lf 1157555960211685458) (lf 66528037642281) (lf 66528037642281)) (lf 3424553)) (node (node (lf 15906349229) (lf 9297942723055982067736) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 918834387998048310) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 675618011176157198) (lf 62129856913489) (lf 62129856913489)) (lf 3359063)))) (node (node (node (node (lf 22541129293829) (lf 3178857) (lf 22541129293829) (lf 22541129293829)) (node (lf 1071953480082833550) (lf 7527172385566955733016) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948497) (lf 8043699252721969889338) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 1071934784022134798) (lf 16846315731) (lf 16846315731))) (node (node (lf 96217938927759) (lf 1134986279256612880) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 1157552656710696968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936633724986) (lf 891803990382493734) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 819742003801809042) (lf 963872580610580538) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 860289795624386718) (lf 9298140884738121613342) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376054863) (lf 1157559255793827878) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 12148121769) (lf 7379400274593406222360) (lf 12148121769) (lf 12148121769)) (node (lf 15772262539) (lf 837765196658720814) (lf 15772262539) (lf 15772262539)) (node (lf 16846282987) (lf 1157562559563251828) (lf 16846282987) (lf 16846282987)) (lf 3391797))) (node (node (node (lf 109961364504713) (lf 3457393) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686383) (lf 9298086838244058185752) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739747986) (lf 1135009369135480890) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1135043461982863572) (lf 9224443971639603740686) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82208726765350394861289480) (lf 783713201077731358) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3959840795) (lf 6420223629252828135454) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 1098966829160628236) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 14093533234) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738724379) (lf 112158642372675) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 9150404808059149271080) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 13288874054) (lf 761937) (lf 761937)) (lf 3277079)) (node (node (lf 12215238823) (lf 9297870665461944008728) (lf 12215238823) (lf 12215238823)) (node (lf 15906611405) (lf 954858786970566702) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 129751499767816) (lf 139104396091597) (lf 139104396091597)) (lf 3342663))) (node (node (node (lf 15944059559941) (lf 3539321) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443187381) (lf 7526983236581629083676) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 963883578411368526) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 115458787917846) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147957907) (lf 900812289283219496) (lf 12147957907) (lf 12147957907)) (node (lf 4094074925) (lf 8043564129339985739806) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 141297310908438) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227967) (lf 134153707094086) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10478164998020239958028) (lf 1117012562409111619) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1468220762355195970) (lf 7896161319033439420456) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810593) (lf 16778535034) (lf 1810593) (lf 1810593)) (lf 3440925)) (node (node (lf 163831125229612) (lf 7379472332187444281368) (lf 163831125229612) (lf 163831125229612)) (node (lf 16040730831) (lf 7822320306140008218676) (lf 16040730831) (lf 16040730831)) (node (lf 1648386740299874350) (lf 8781397853597086302220) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3457359))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 774704906270769180) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1117024657439916144) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 409626) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47830836387863) (lf 927837185984978990) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 141300532297754) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 134156391448686) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550765582) (lf 6862900443329807499280) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128107132035271) (lf 1135001672554086444) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 1157562557281550418) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162411)) (node (node (lf 3288719399) (lf 7600869289869380583448) (lf 3288719399) (lf 3288719399)) (node (lf 5436465169) (lf 8855392018564662329398) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 9076473702282449567758) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391835)))) (node (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 8043681219631762702360) (lf 3288719405) (lf 3288719405)) (node (lf 1522263958689046594) (lf 927843786276061242) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727597867061) (lf 108861181181966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 927825091357073432) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 918820094346887196) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 1107974028146950152) (lf 5973401673) (lf 5973401673)) (node (lf 1135045111048913114) (lf 108862791794726) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 963870386419851410) (lf 1135009369000796218) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499769) (lf 6641611585233067819048) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 1318962) (lf 6375989279) (lf 6375989279)) (lf 3211535)) (node (node (lf 1474728) (lf 6420178589958019465240) (lf 1474728) (lf 1474728)) (node (lf 128657491869900) (lf 7896107279136445759534) (lf 128657491869900) (lf 128657491869900)) (node (lf 68727060930637) (lf 78074452492296) (lf 68727060930637) (lf 68727060930637)) (lf 3359035))) (node (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 11879653521) (lf 9150548914451132366872) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 8855365006862502707272) (lf 1744981) (lf 1744981)) (node (lf 1135043461982617780) (lf 10066542614) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849055752) (lf 900806791725080606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665754) (lf 7379454321087469649950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 141296773840910) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 16375513138) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738707979) (lf 1117005965339246659) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515681) (lf 8043618178033072422952) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 14094180434) (lf 729121) (lf 729121)) (lf 3408153)) (node (node (lf 89464347826477860678582280) (lf 6715371531134182948888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 9150566940944269787182) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 137448081276936) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3457353))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 8043492070646436053020) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 9298239990318203011150) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117028513516011702) (lf 134150485868566) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14295670931) (lf 783720897659125804) (lf 14295670931) (lf 14295670931)) (node (lf 8389107757) (lf 6863008537417445982238) (lf 8389107757) (lf 8389107757)) (node (lf 16846119123) (lf 1157533965952270358) (lf 16846119123) (lf 16846119123)) (node (lf 115457138711701987074490430) (lf 129756465823826) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1302559) (lf 1135039055815114819) (lf 1302559) (lf 1302559)) (node (lf 117661570236615) (lf 1134999473530830888) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 1157552660871446598) (lf 2105553) (lf 2105553)) (lf 3408159)) (node (node (lf 1417261) (lf 7379481339386699038744) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 7379535399074901999670) (lf 16040714439) (lf 16040714439)) (node (lf 131957436268750) (lf 115458116829196) (lf 131957436268750) (lf 131957436268750)) (lf 3227987))) (node (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974287311014) (lf 6862999529118679597084) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068499) (lf 141302814277665) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360888) (lf 14093533210) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1252047977422454807) (lf 1080959575597277230) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309039) (lf 7822320294045380313118) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 141303619682330) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 137455329034356) (lf 3293443) (lf 3293443))) (node (node (lf 999903581619609750) (lf 783705508455759888) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128106595147913) (lf 6863008546213539004462) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 1157560359734657128) (lf 136905372803241) (lf 136905372803241)) (lf 3309867)) (node (node (lf 4228243471) (lf 7527091320773662916632) (lf 4228243471) (lf 4228243471)) (node (lf 7583965257) (lf 9298140897932261146678) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107185) (lf 9529671694) (lf 132507192107185) (lf 132507192107185)) (lf 3408225))))) (node (node (node (node (node (lf 141841429250052) (lf 3539297) (lf 141841429250052) (lf 141841429250052)) (node (lf 97318524477583) (lf 9150404799263056248856) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 7600959380553625829434) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1125977980355690510) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 43432789811215) (lf 837748700024881168) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 7379535384781250838556) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 137449759055994) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 16509747226) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118207768879251) (lf 837769590745808950) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341855) (lf 8043699237328807100446) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 11141390374) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 270365) (lf 918813497277120528) (lf 270365) (lf 270365)) (node (lf 8560262142083443769480) (lf 8855256906177794457646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957033337000) (lf 1157560360003092588) (lf 131957033337000) (lf 131957033337000)) (lf 3506477))) (node (node (node (lf 9740205143287027277828) (lf 3260783) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7583703085) (lf 7600977376260437671960) (lf 7583703085) (lf 7583703085)) (node (lf 118211795902611) (lf 9150566947541339553850) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320629) (lf 134149948997646) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 927837191354310794) (lf 837755297094647836) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416524441) (lf 8855419025868775440412) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 141296639623180) (lf 5973385241) (lf 5973385241)) (node (lf 1130536563082215610) (lf 135251071254566) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10330573028833030774792) (lf 1080973869248479299) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 7379508369780556333096) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 141302814277682) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 161631296618535) (lf 7526983234382605828120) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 900815591442022446) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868396) (lf 91268592222216) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3473729))) (node (node (node (lf 122891) (lf 3309943) (lf 122891) (lf 122891)) (node (lf 168229171789875) (lf 6198817663272125448220) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544308438262711230546) (lf 1080973870188331080) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 10066739222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850316) (lf 981871586225709086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16778756283) (lf 6862963501421172195358) (lf 16778756283) (lf 16778756283)) (node (lf 67626206978075) (lf 1157533965415399438) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 1098987168514752562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 1117009263874179139) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 8043681228427855724584) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 17248911468) (lf 1827033) (lf 1827033)) (lf 3195163)) (node (node (lf 15637749927) (lf 7822176175558769311768) (lf 15637749927) (lf 15637749927)) (node (lf 61029271330831) (lf 1080959576537169966) (lf 61029271330831) (lf 61029271330831)) (node (lf 1957999) (lf 747674506507796492) (lf 1957999) (lf 1957999)) (lf 3440973))) (node (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633258023) (lf 6420223628153316507676) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 9150666042126304673878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393817) (lf 11140382746) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 98966516727954) (lf 981879282807103532) (lf 98966516727954) (lf 98966516727954)) (node (lf 16980091067) (lf 7527109338470707314718) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1157559254720086038) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 129757942218856) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 6198790635077291409424) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729796874311) (lf 8043618180232095678508) (lf 57729796874311) (lf 57729796874311)) (node (lf 1982698) (lf 1157560357452955718) (lf 1982698) (lf 1982698)) (lf 3260711)) (node (node (lf 11879686285) (lf 8043564126041450856472) (lf 11879686285) (lf 11879686285)) (node (lf 131406606491847) (lf 7896107283534492270646) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 135249326424076) (lf 1974385) (lf 1974385)) (lf 3424597)))) (node (node (node (node (lf 142937316982789) (lf 3260771) (lf 142937316982789) (lf 142937316982789)) (node (lf 131403384938639) (lf 7600896311467144855576) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 9150485882748046737466) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 9076545759876487626766) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593097067841052682) (lf 981863889644314640) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825639449) (lf 8043618171436002656284) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 141296371384328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936701104218) (lf 1108016358136594458) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 100615985488019) (lf 918836583665786938) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 8043744273325080887326) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1157552658723962918) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 1319069) (lf 5829873772398985314328) (lf 1319069) (lf 1319069)) (node (lf 13893214347) (lf 7896044228741662457902) (lf 13893214347) (lf 13893214347)) (node (lf 16040960235) (lf 1126030759531855982) (lf 16040960235) (lf 16040960235)) (lf 3277107))) (node (node (node (lf 110512261177481) (lf 3375473) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 8043708241229526974488) (lf 11879702701) (lf 11879702701)) (node (lf 133605092909203) (lf 1080966173606936634) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 8781541969884674048014) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175854089) (lf 1080949679992627228) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624059232283) (lf 1080949680932519964) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 17248124940) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 9224263840848648126502) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673631771) (lf 1080976068271767619) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 7600878305864728363048) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 141303753916466) (lf 778329) (lf 778329)) (lf 3522833)) (node (node (lf 100067236446375) (lf 8043492068447412797464) (lf 100067236446375) (lf 100067236446375)) (node (lf 12249124504285802504204) (lf 9298086850338686091310) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057873069) (lf 108860778528776) (lf 132507057873069) (lf 132507057873069)) (lf 3211591))) (node (node (node (lf 1171595) (lf 3449251) (lf 1171595) (lf 1171595)) (node (lf 11363716799950966136882) (lf 6715326497336932417564) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206611) (lf 1117004866230616140) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537855774774) (lf 1098960780235522070) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1728659) (lf 86869874860062) (lf 1728659) (lf 1728659)) (node (lf 4094124077) (lf 6715398556030482104350) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185298) (lf 1157559254183215118) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243663455) (lf 127556637229126) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10478164982626875817996) (lf 1135024762163740739) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 918826691416653864) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 17248977012) (lf 1810649) (lf 1810649)) (lf 3326235)) (node (node (lf 15637749897) (lf 9297915701458217795608) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929432590) (lf 7379517383576880857140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 747674507313201164) (lf 69826438094895) (lf 69826438094895)) (lf 3359055))) (node (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 6862963500321660567580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 9298239996915272777818) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077753) (lf 1098969576328445978) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116560313417880) (lf 837765192699297838) (lf 116560313417880) (lf 116560313417880)) (node (lf 12684992669) (lf 8043618172535514284062) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 17247387674) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 130857722298476) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431767) (lf 8043483056850111528976) (lf 52231030431767) (lf 52231030431767)) (node (lf 12101532530700077023240) (lf 9298140892434703007788) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129453998121) (lf 1157559258746617938) (lf 62129453998121) (lf 62129453998121)) (lf 3457321)) (node (node (lf 15906218125) (lf 783709906502271000) (lf 15906218125) (lf 15906218125)) (node (lf 5436465229) (lf 7896134305132256542774) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695761) (lf 6124994650483552600078) (lf 62129722695761) (lf 62129722695761)) (lf 3424599)))) (node (node (node (node (lf 40133315338245) (lf 3211625) (lf 40133315338245) (lf 40133315338245)) (node (lf 1071961176731410574) (lf 7600959361861928157208) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1728595) (lf 8043708259921224646714) (lf 1728595) (lf 1728595)) (node (lf 1126035163149394130) (lf 1098956382189010958) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 113811198713999) (lf 79173293465616) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 837755301054070812) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 1157554855733985288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067229403) (lf 945847186716246054) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 963857191877664914) (lf 981886979388497978) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516157) (lf 981871588641816606) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1157560355305472038) (lf 8523604055) (lf 8523604055)) (lf 3244301)) (node (node (lf 12081004712) (lf 8043483061248158040088) (lf 12081004712) (lf 12081004712)) (node (lf 15772377295) (lf 7527172397661583638574) (lf 15772377295) (lf 15772377295)) (node (lf 1958123) (lf 1126035157578367094) (lf 1958123) (lf 1958123)) (lf 3424565))) (node (node (node (lf 109962438246537) (lf 3482023) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686313) (lf 927825094578389016) (lf 11879686313) (lf 11879686313)) (node (lf 1089988771796639890) (lf 8855355999663247949896) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135043461982863540) (lf 9224480000436622770190) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 82209907356971112272592904) (lf 810734798842003486) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8254873651) (lf 6641584558137745408030) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 1125988426924900364) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 15570108466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 32437673615371) (lf 963883575726948419) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548449) (lf 819747499614322728) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 13288611910) (lf 1056861) (lf 1056861)) (lf 3293463)) (node (node (lf 1384489) (lf 711652312464211992) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 9150548926545760272430) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091565) (lf 130851011411976) (lf 139104396091565) (lf 139104396091565)) (lf 3375433))) (node (node (node (lf 42332338626565) (lf 3187075) (lf 42332338626565) (lf 42332338626565)) (node (lf 1548469) (lf 7600770212876601507868) (lf 1548469) (lf 1548469)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 127553416003606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295441555) (lf 1080956277062393896) (lf 14295441555) (lf 14295441555)) (node (lf 4094074909) (lf 6862999530218191224862) (lf 4094074909) (lf 4094074909)) (node (lf 16846135515) (lf 10066599958) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634747966) (lf 135253218738246) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14832345229) (lf 1135026961187029059) (lf 14832345229) (lf 14832345229)) (node (lf 1468220762757849154) (lf 8043744278822639026216) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777873) (lf 16778272890) (lf 1777873) (lf 1777873)) (lf 3473693)) (node (node (lf 163830319906826) (lf 6641611576436974796824) (lf 163830319906826) (lf 163830319906826)) (node (lf 14027448463) (lf 7896107282434980642868) (lf 14027448463) (lf 14027448463)) (node (lf 132507192090799) (lf 9076545758776975998988) (lf 132507192090799) (lf 132507192090799)) (lf 3490127))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 6862972507520915324956) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1135039055949430896) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 108856349179930) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47832447000599) (lf 954858784151855150) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 837756400565698590) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 141302814277658) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 135255903092846) (lf 3252619) (lf 3252619))) (node (node (lf 122606218043535) (lf 8043492064049366286352) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614601) (lf 7379508373079091216430) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 1157554862176436328) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195179)) (node (node (lf 4228243495) (lf 7896017195049270280216) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 954863185017077814) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279994892218925104) (lf 9224047654872394416142) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3490139)))) (node (node (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 8855337958876459368472) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157712302146) (lf 8043735281518988918842) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528305913909) (lf 115458251046926) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206245908618) (lf 1116976278525206552) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622839) (lf 8043708243428550230044) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1125988426656464904) (lf 8120901719) (lf 8120901719)) (node (lf 1135045111048913082) (lf 115459861659686) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1253401) (lf 102263037648954) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 7379481348182792060968) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 1056818) (lf 8523603999) (lf 8523603999)) (lf 3244303)) (node (node (lf 1474732) (lf 6641539518842936737816) (lf 1474732) (lf 1474732)) (node (lf 119860593524874) (lf 8043681231726390607918) (lf 119860593524874) (lf 119860593524874)) (node (lf 68727060930605) (lf 675614714251886600) (lf 68727060930605) (lf 68727060930605)) (lf 3350935))) (node (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 963853891597418520) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610195) (lf 9150512912042392404040) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 1071939182068449302) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 918821190502998046) (lf 79724190736521) (lf 79724190736521)) (node (lf 12752224443) (lf 7527028273677414498334) (lf 12752224443) (lf 12752224443)) (node (lf 14564270233) (lf 1157516373229092878) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 16509747250) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404224882845128286218) (lf 1135020364117164099) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105529) (lf 7527172394363048755240) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 14093918290) (lf 1056849) (lf 1056849)) (lf 3424537)) (node (node (lf 10920940896786848227336) (lf 6862945483724127797272) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 44535523106831) (lf 9298140893534214635566) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399415980) (lf 639588114645499916) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490121))) (node (node (node (lf 24740957888517) (lf 3309947) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339772796951) (lf 8855148809891132719132) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 1080977168723214414) (lf 47834326425623) (lf 47834326425623)) (node (lf 136356019486902) (lf 135249997512726) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 12147990681) (lf 837764093187670060) (lf 12147990681) (lf 12147990681)) (node (lf 8389107741) (lf 7527091324072197799966) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 1157540563022135318) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105473) (lf 130855977467986) (lf 2105473) (lf 2105473))) (node (node (lf 17044242358287) (lf 131949851967555) (lf 17044242358287) (lf 17044242358287)) (node (lf 13826064583) (lf 8855220876281263800364) (lf 13826064583) (lf 13826064583)) (node (lf 1712289) (lf 1062958374515998790) (lf 1712289) (lf 1712289)) (lf 3490079)) (node (node (lf 7315267629) (lf 7527055291976643887128) (lf 7315267629) (lf 7315267629)) (node (lf 13893165199) (lf 8043618185729653817398) (lf 13893165199) (lf 13893165199)) (node (lf 131957436268718) (lf 127552744914956) (lf 131957436268718) (lf 131957436268718)) (lf 3277139))) (node (node (node (lf 918828892453707914) (lf 702640711203520528) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107989974287310998) (lf 8043591149838238384156) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631447) (lf 141303082745889) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812229816) (lf 15570108442) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252047979033067543) (lf 1116988373153112110) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 7896107270340352737310) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 141303753916442) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 137455463252086) (lf 3318163) (lf 3318163))) (node (node (lf 999903581619609742) (lf 819734305474789392) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1044953874766045382) (lf 7379517380278345973806) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 132506789159081) (lf 1126027460996972648) (lf 132506789159081) (lf 132506789159081)) (lf 3326251)) (node (node (lf 7449600047) (lf 7600878297068635340824) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 1080963974583681078) (lf 5436416017) (lf 5436416017)) (node (lf 132507191877809) (lf 1044913185855062030) (lf 132507191877809) (lf 132507191877809)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p31085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb4194859103e11166008800d031602c400a8013002e3dcc34c80f11f7a32a4198815f08b226644d2814701ce03a425b825b1ba2071c34189b31bca0e141c48ddf0aa21014332845506c612046f34459828e03c47cb8499097612fc26084b501da2af457f8afd160613bc372819515920b6c22c4ca982be03c40418dcf1f9a26646548cab033d32a67e689a5010606544cf82d7195e32a417889b50dc613d40aa87590e1a21b435c86190c4218744d589b3096e3f1e2c086829b9f051c0788fc31332039c655c25719533eb46558dcf195207041a34ca9856a32a26e7c2b51b9d32ae15a8caa9f87051c0788f971f86126425d84bf098212d45648aff15fa2c0c16d84ef0dca11660aa87530eaa1c1c38487fd0fce116422246999ee6057c078801700260054057818b010600340088fab1f8e1a6229bc2d70a6d1a660548147001201ec03c818b01063ef47e88fcd133226941988329028e033c7eb8195028e267c07786991f9e268a7ebc1951fab102c07784b709fe0e2422a85810c6e159c2dd85990d913f367cb8fcd01aa12fc16b8ad89fa706447cb8559068d3f460a38fb305a23f344cc8fd113493f3e2058fce9fa3065420580ef1f9f12dc1c481c71f513f367cb80d501ae12fc2608ad915fa2c0c14884ef0c3e3f2e0aa82510eaa213c3cb4fc98c22159a7dec083031a3ef40bc4fc7850e0cac1998fbb057e3ec41688fc513320a8414d899f0a6e268234cc2d706520bd416383090d3226844da82891f113ef67db81351f793f16168828705460a9c14e8ab7157214de12182f70a6e09327e1c1911f2e156425d84bf01da2af47e0c2e9046e0d1a7d9cfbb1f5a0b8c7d94fbf809a01e27dec32f010605ec18985470a4a14ac7cb89e7011228ba7ddc18d02f13ee62c885669f6f0cbc041817b061a0c4c2a3852b1f2e3ed6507808913b53eb615f8fad02f23ece4d18f9915c93ec655d82a713453ebe3ac83270e1a1ea27d6c18d0322268a5a5c5050d95273e4e78f9916953eae026800a9f530ad47494fa786120afa129c2531f4b070c0ce4f9b81ce3e6c0764fa395a63e644ce4fa18e963e7e414877a9f3b07740eb4f9b89763e5a7ccc191097e04b27cbc19102593e560c6830d02f13e4e16f8f889f23024c3b286dd90861c7a22dc6e10a2e1b7222cc45b08b2150a7c7c0cf00151cd613687349f1b1b8428d86dc9f171b8436e4f898dc613d419381550f463e1e43387529f0b0c9c41a88370f4d3e0e309843a8e6b03ec39a86fb0ece06a27c0c86710613dfe421885a9efb21cc3f64f7b905e1f3e43987ce9ef3169c3bac7751037215c40d4f779e5e075a7bac25b033d3dce00a81f900063dc63b181a69017202c2b145378f2a1e5c38387090f461d54193853702a9068e0d180fb1edf1d9c62ec8290e692ea637686e918c6172c62e4b5f8dd22d7c5d44f6d86860cc42cb82129ebf1fe43d946f58dea001a7a3c04703f2076a381c7030efd30063be880f800e1bf637f86fc8ed71c0c3b547af901e16540d086ed0dd61ba460086110d3a1a7c7a385dd0cb2196c26182ad077a115c12e83dd1ebe09247ab878b1ab61bcc1a487af06ad3d7e6928d230fb70d2c3ed471d90b21c727acc4830239300640785950dda30042ee4f339e8a06aa600c331101e165437483391e6630027a7c3490dda1bac2c1858506ca06dc1a981a70f661fe43b44f33877a3ccc40784dd07ba3d3c6a883490b2a1bb413385df03e606ac3b486ff0f660d5c22e8d409e9f356c6b38f5f19e93d2e1a58f4a9e67203c2ca86e906720cc47998d250c2a3d62799cd2f101e3dac79984c31e9d3dae2ca8f698dda17727a7c34b077a0f746918f4b88ba1f6e1ab84210f5e21643ed4f33901e1654374833906623002407c6e906720cc42cc880f18030afc35146ef8dde001a5c6cf1303a9203e6008f4f098616640d08343066234941098f4b1a560d2c0d086eb067e0cc43088d2f04fa158c0fd880f171a1bec3ef8f330841107e1a5841e9ecf0d2c30e861b048e3d5420f4f658ff21f827b1c8290fbd30067a78f5b0c1a18446a08c0119fa364c7afc34b056a3d22600cf5f03420cc419f827d0986300437d880f0696158a600c34b0dd61ba43c787df048a300420f4b8d86961bac0fd8563171a2e2440786410df61f7c21047638ac61d8c42c880a9ec303340054f5f84ce35427aec7df0df63cfa7adc5991e971ba47a54f59857e1a7a7abc34b084209247aac7e10ff21e427a9c0cd02393d4610181aa9e9f16647a6c6e90c2a3d2e792869e9e93099c79cc5631e7209227a3c6eb067e0cc432c865b090a09ea600c61f0c4230027a2c7630de61e2c1244f43848a1e2c379876303513d061328ce89e7f203c2b14f3d8dd61ba422986349e77158c1238f39901e3cde414878e9e6b210c37a4f338c8a3cc63238bca96c319146304b5f8dda1ba45b08b5e9e5f1ddc3798763034d3cb637584810cb13cae02580bf01453ca66c682671a552d8637686e90b42168c5e24b5f96c216745af4f278096002a792c33906620afa791c04903b53c864058f1f90b21eba78ec5631e22076a3bcc8430ef13c6e37b8f19901a158a78bc5651e2b120c21d4f138ac63c463bc8f0f90862032786c1fb1e0e06ac785c7771e1321643b14ce583f63392783c04903f6076a782cd6d03f6343220dc34b0835) (ReplayFast.packedGroup 6 0x9ea5f2c9fb13e60bdc506478781e2020c008878717ab0cac7dd4ac18366084255fc7091099053e0a78ab38a861d4c43387fc8f0f06340788f970a8e05ea3c2cc4317aa2f9437282428e8f303c3728c0918163034135c4e304d51cc67d7814c8de7219c3c0445989c213f428189af135609ae2868fde81f7062c05880af002a004c0af845901f6020c078832b1f7609ac4cc82a913660a844cf829b13421b9417b8fb106660afa17bc2f704850c5606d800a84d70ccc143800105460a9c14e82ab148e2ae455b8ac501c22b0430f84a502f20b541668ab3027e05043a38abf0de613ac398846301f905e637282510f2a1c1c3d1884b064e09ac33840fb81f61e14198832d0652057c0098011001a062c05880af002a005c22c81fd02f2263c0c789a5133203944d5819513360c544d3878705ba3f0c4da850902b51e1e2758fc5136210442bf86090b361e1a7e1c0a9062a00440098017031602c4057801502be11640fe8179133203ec0ca8321809a01f218ac15f002600440c580b1015e005400b845903fa05e44c78785065203ec06c818f1f8505060c7850700ee056a07dc011031602c405780150026005c0af845903fa05e44cf819f0f0a0ca40af8013002200340c580b1015e005400b845903fa05e44c7818f1fa226ac07d815b09c213f42838509135e269c4da83210dc618847eb868b0d7221ac38587c9075503ee0af801302f200440c580b1015e005400b845903fa3f444d589a501e21e147e68fa3011226a42028331131e063c000815700ee269c27583211fae0ab44db83150dc2097407d87310de61d1c0a085111fbe26b425885270ac13f7e24d84191fbb150c2228fdb8ffa3f6643387e49faf0bd400089a3027e0c243a389a1136e1bcc14486e10e620c9c07e87a90936145c401c70d1006150a7e6c30b1f9a268a190c4eb02f20044006818b016202bc00a8013002e057c22c81fd00020c84166813f0e8e26dc379873101fa126c28b85430ffa1c1c3e283aa9fa31e14194815f002600440c580b1015e005400b845903fa05e44c7818f0a06036c0ad806b00153f3617a830f134226dc7d6c6e104851e160af8013002200340c580b1015e005400b845903fa05e44c7878505d6063c4cc808301b203944d5819513361e0c1a3823f13623eb47e289a71f87141c7e1815a9f8b13ac2d087869f8701b40054fad8022004c00b80f1002a26644c782eb032a266c1678fac8f071ba437586ed136a26cc4d884ed05ba186c252859f089207943f3884f0f051e160af80130022062c05880af002a005c22c81fd02f2263c3c28cab85de067a3e5c499096212f425b89ad136626ac148861f09da118a3c3c1e5075e1e1c40287ca8f0b062c057801302be1164008800d0162005400b81fd02f2267c655898f031e26944cc80f101520d1c11b823f0462266c4d88fa305aa1b9c04489a91f863dcc0ad84e10a06141c28489ab134e26d431085a303ca1af43c2883710d53dce0c781571ee53f0e37382d50002142c29389b7135a0c142e58fc301f61cc4379874703a604fa7e1c2890c8e3ef61938f8b1f6f1e847d4c87310e13dce202899f0ac2126425884bd096e26b44d980eb13560a44004861f08c601f4271838b135d32ae00086df0dd21bac4db89b513660b6430e829104a21e5438387a3064e0bec180813f01f632a63a38b0590b21cc2581c6df0dd21bac4db89b513660c1457fc2d90522093630e869882f300440c580b1015e0054009801702be11640fe80f1010606340bc817b06220c4c7db82f50a8e1524294852b15b22be4370824315921cd412689b90112271239ac9dd0112285a126c331049914de32186471479093600980150022096c7e38389038e197c7d4873504ca3afa121c2cd0512090c193853704992bf6433879495f327bc0448a3695b3276404489fe9593275c04489f483fb03c404181911f2e12642a3854f0ab212ec25f84c1096a05ec55e8aff15fa2c0c52986e501be2b6430f829103fa118c27584ed15f22c14179834702b60bd403b8ac905aa1a6612883270a6f1e5443387a288c71b9422487e50e0e1ff4425854308c619c20fec23704622b247d182d504a21e5438387a303fa0c9a22cc15f01e2004c00a80af0316020c00684590d0a1a64143832b06663eec654899905420a6c4cf89a10a6e0b147d84ca986660cac1538fc5058a2aea34cc4591ee6057c078801700260054058818b010600340088fbd0d322664654800d195637646e882b91346373e184830b036932ae0068011195600446e74fb3828a1f743a4c8430e91373e0cf82bb1f6532a6008801301e23ef40af8017001a062c058801508b21a646e783290d0a0b1c6544dcf8022004c7de8fc31b9e0b846544dcf8d0a373a7e1c0130d0a067c0f58dcf858a32a615d89a28d3303c47cb8fcd097e3f0c1948685058e0aec57244599ee6057c0788013002a020c006869908b20cac7dd8b4b1332070c6e84b4b85460a9c0ce44598d323dcc0af80f1002e004c00a80af0162062c00680111f7a32a4194832d066211647e68999134a373c4cd819f05b603744d584ef02aa1d5c38587850f92079412d8dd1038e2d2c1d589a69697166c2058b4b0c1226c42cf89b49b9f06540af80f11f9a26940a380cf01de12dc6f48dd11b9e071c1c485511f9f159c30684549b9f)) (q (ReplayFast.packedGroup 6 0x5340c7817b002602bc0c580010dca0a4417b86991346024c172871f068e1bdc3748733136a03f416c861d093e05e23e5c2310f0f06b4108469985221b940c782f713460b941a386e90dda26dc4da89b10602190c16c85c90e6a3e3222cc18f0dd632ac1a3424381e2062c05481a304863e8a17ec6d90d7221c443988628487267c581818f048626cc14882fd0932151c2a784b1096e1f2c4d689ab136a187c179815b08c63dcc0a0c4eb0282269a17ec18f133e2c0c12189b30dca101425d89ad05fa1a6422c85608d330a44372850b0a4626bc4db8641060a1a6439889a30f0b0b3434687868e63063c1728309068d1a6618282910dca08dc11f899b13620b542e58fbc897710145f342fd933e063c581824313661b944d082f713460a4420289ad093e0bf44d5861f08c609ac2708af9135d0bf606d82e50a06063c0ad800b00d6067a121c405097a07f62c08388829f03c40c58f971f32037c0708499098212d40a7808502d607f4118869909760bf4121828905222fa225dc30f1811090e17e84bb04861b9462280f917d11a66172830b1fa5090e1218785059a2fa430f869889772f7407c8c0a85fb2f3c07c8bd683fb062c5698b9b173a2ddc5d1861f05221b94231826b09d62e7c1c58b96829f051c0fe414d82f603ec00b8013002a02bc0c5800d029a0a1c0a782fd13822af453582a3055605ac59384bb16910bf614382a1054e0aa44f989a5132a2674510414f829a0cec195828702f603ec0098015015e062c041800d029e0bf44cc8991010a05ac4dc8ab50e620b5c4dd829915812ad637089d085fb0a1c04182a3053a0aac17e833b06562b02533c33306560afa17ec18b05fa02140b58b1d14ce12ec59142fd948e2adc5628ab9156a0b5c37282fd0e6126760b584bb85ae1b9439842bd8112021c4ce414f829a0a9c14d82a106760cac0bd80fb002602a4041800d0022039c0778009029e01ec6e48ac9039b070c108414f896e102c0e68388829b05ec07d80f1002e004c00a80b103160034008814d057a270455e8a6b1f2e05b424c84bb09822d0c5a484ef0dca053a15ec14d02f603ec0788013002a02a400680111f322664042808713720af44e24cf386160d1a653c60d0acd0af60788f9913320af46e54c0f845e07c215ec0f11f320af4202830f137a03e44e484b117cf0d641c042bd9f56002403c822f05792be629185608347068c4f04ad98a421582304c6ed082218221aec6ed0c11068e04480871f4505361ae817b01f6005c00980af031602a4006814d0012068c4d2808513ba2b640cf8af915f70c2c1878c0e95f308c415e41a38346053400480fb0152003456c4ac98f3a09940da8dc693c326a404289e093b31e8c19341a381f600340d18dca8e8f158c78881d683470d7407784b7029a033c05480fb0012067c3a38331065e0ca40788013002a004403d840b09fe3f542b08e7507120e0422a860b038e399c14081f907b6068a3a3c14d00120d740bd80fb002602a4006874713b2065403c8ca501e22be24eccac9194d1d1e00680fb033e08dc15eccf31b9633c43a3414d86ba05ec07d8017002602bc0c5800d029a0bd4194833113b2269404289dd06160c3c15e8c0e834709940d1808713fd276657d814d06ba03ec00980a9001a00445f38dcb080a03a425b8331065e0cb404189d907120e040ca81c70102085427f83e70ac1276620280e9096e0cc419780f107120e040ca825b038e0d640408e751cce13fc0fc826508aa15844ec85231f060a025f3c35d15f6053407d800d00222f9c6e54fb58b2e17725f3c0e9096e0cc419780a9032a096c040840b09fe15841c0845517ab11ec1b14afb86ba039a4eac5e90ba5072e07c89fe829b0d740bd80fb002e004c057818b010600340e589a5132a02140b5816d13ba039c0a68261832a27520a6c23105b605343a887530e221c1c43887a30422085c0d685c713f628943708f8b04c20c9a0e5c35d02f603ec009800d0022039c07880a901d2072c6528ca715f3095c1a38dc9046207046e3827b04ca1e764d0808513b1072e6798195010212dc205838919e2095c0e583468e8f07ac1a3435d82f603ec0788017016200340088f970a9e156425d84bf098212d43ce8af9065203c40c580a915b23e6c0cf80cf1cea372c73e807b03de0d741c5838d15f60c243a382b71d121a9c351860d0d952bee32f8e8704d211845f3435d95a60d741878e7b0cbe117c743826917cd1e7600880f101f60034054879c95f301346e54ad99b962b260ca80788f3b3e5c25d855903222b243ce4ad395b202240438ad295b32bec0428b98959303540cf82371fa607ac6e5479d81da3f047df8dca82f703c40418bd502f51e1e36c87359f6e0c9a0bdc787031a03c4009801501063f0c189817b137202243ce89c482f7063407880830f3a3f0c1898311061a0cc43c380fb002e004c057818b15b21cd457c8fb50dc20bdc564817b0a8e14a431385371fbf197c743417b831a03c4041817a8f3b14ac0bd42bd932a289450689fb0dc20b440a687510ea61c44383879d0f460c9c146825f14420af4342868d0d122874511862f09f61b1a607cc0f14493f5e0c6817a9fa30fac2cb85de9f8703c40418fba8c4f16047e386810c4e19827d7c6110cb1290e37086e51485310e3878806981f1b845f24c09835a) (ReplayFast.packedGroup 6 0x50614d80fb057a1e744f08141010a03e44ee89e5096212ea0a0c0fb057a278414d879d05520a8419f8333050e062c4d2899f13661b940a789ab094a187c0bc82d51336065c25889ad0282118a0cbc405097609344d6826b135d053e28182a10666063c0ad819f00d60c5207dc18b05460a9c14e82ab01f605b4043814f164e2cb45a486e505ee299c59c414f85560a7415382a3067e0a1c25f80e1029e1014126819709762cac5ac8b5516ae1b94252861f09c61cc20cbc0f916662c945988b3509c6129430f8462829f2d4c5948b2f0dca0bdc5338b3a81f70aac14e82a705462adc55c8ac50dca0bdc5338fb0815305340bd80f1002e004c00a80af0162062c054801101f6053c4cc89c1010a05ac0b68087137227140cb81fd0dbe1ba437589cf139a039417e89c683fb0bac0c78ab501ca271c0d1854f0962272407c826b137a272c1878347045e063c0ad8399071601f20cbc0f11376065c36f86e90dd6273c57f89cc832f26ec4e08ab5032e271c0d18499096212f44e489cd04d60a4430f89cb0397118c275838b1385068e4e38405049a12ec4e5826b1391065e4e084b7138210140c785030ac2149c4e480f9137a0c3c0d18347045e065a0d1c2ef032d053e078818b1f2e3e6406f80e10932130425a8abd164e2d0c5a48b45010e187c372829104d62d042318b4709d60e2c59f40fb829a063c0bd80fb002e004c00a80af0162062c041800d0022053c0d189a5010a05ac0b6808713ba285c11881cb05d6090c1a381fd061e28944fd80f9143612cc51086430aae151c73a8e8704ca11dc733820d07d5090e36f86e90dd6288c51080e505fa28620fec2eb0462063c1a3830b061e289450689fb03fa288432180e5143212944d38a1d049a101c2018a1f142a090c13041fd83fa27ea121c2cf1f8907f612d86831cea071c1328e66839708c40c789f315f6072c1a386df0dd21bac5118aff1441072e57d823105ca0bcc51186e30f0e2f920d1c011001a02c405780150026005c0bd814d029e03ec07881fd05d6090c144808702da05ac078818b0106068c0e586df0dd21bac07282cb0e6628cc51a8a2b05fb12943e542cb8f0a1bac32f82cb140628fc29b8cfe85971bac07c8a0b140e190474341cb84620bac0c780f1068e0c2c18782cb1486072c3998a37141e27fc5198643051a039451584a5134e28bc27e85210ac2102c2088a27146213ac2a187fb0ffa1ffc38887070e1221c43e2884d1f161bdc1d741cb85d6063c118834701e20c2c18782cb1486072c202824d01ca0bf45018a3d147e284451c8a3b094a14dc4d342fd81f228041358a04859716047e386310c4e1a0430c862f0e6618fc51a8a37141e28ac37182fc834705b404280f10316068c25d89e501ca278c24d82cb0dbe1ba437589ed13d61f2e30d84ed0e63150c7ed84488597101412689e704d61b8c37289ed13d618bc7e3424385d6062c041873104860a262a780d9031e3eac0ad42438f0a26843e589a90e6626b412189b30c8a0b2c14489ac8f971e144d089910dbe1ba437586ed136e26d44d989b10a360c0414686430b923e2c43887110f420c9c16e87ca93231e144d0823105d6063c1a382f5061626dc4d1851b132a26744d9864301ca26ac2528991134e26bc27e8ad8934f1b84271868d0f07150c3c186d8933b1b842c08fc70c621a0430c862f135618fc4da82fd85a61a2427682fc932b26dc3c289a1135a191c3138fde9323146c370840b0822269c4d884eb0b92150c7c587839f521fea398c18b03461cc425884bd096e26b44d989ab0dca09ac4d780d90732002a398c405097626b439889b30dca03944d5826b135e09343c187cb832a266a398c4050dd63f1c318824d0c5e26ac4d789b50dc609aa165c65f19fd0a264d986e5080a09344d7826b01ca26aa126c18f1339090e375862683fb004400680b1015e0054009801702f605340a780fb0316020c121816b02da021c0fe824d0932156425884bd096e1f2c0e587850462063c3988a03147a28e414486e50c3e0bdc0bc8a11059633ca398c0f9140e280437282910c3e09ac2318a0509d60e2c4fe41cb945a1e140e5424d846203c44c8824d080a1cc43998785031e26545018a3d0dca0bdc50882e506160d1c32f8a3f0c8633fa4cac0f9140e26544e98a0b0cbe190467f49d3831e0d1c1858a0b13f2190434c8a05133b13f457c499585221b9416582f3064e28243d1861d08b31c1c3ca8250849b08c40c7878513fe0a244ca845914661b9417b8a0f05ca0d1c374824d146926561858a371f5a283a4c8c0f113ea1ccc3e5c9f701f227c43c2c30f0f951cce202852706b2123c24a83eb0c26176c2b3473184621bac2c08fc708b212ec340860b061e19820fec08501e2062c0d189d703fa126425884bd096e27944f589e30dca0a4430f826b08c6279c275838b13bd07f6202808502da05ac0c581fd13d61b9414884bb13ca03e43ce87330e621ba44f6824d85b20932398c18f0e621582399c4fd0a06279c13589e28e63127c14886e50a46279c4f786410d32276c3988237047e274c4f482d5064e1e843d187a50e221c1c38488710f0221347c581e50def17a4339469985221b943c241fd880a07f2121c011016202bc00a8013002e05ec0a6814f0316020c4cf824303e608c47e687cb13421a6422c89b28d33))) (q (q (ReplayFast.packedGroup 6 0x2fb42ce85f1002209842ae83450686002402580a919f203246658ae312fe057c0438ce317e60d6408e49958be200442ac855d071215a43768bff0dd230143ce8bed0b3a1bac601800b132a037430e8bd09337096c31e479d8f3a09846a349958dd6300c3748c050dbe265400580dd01b62f4454282910ded1e762f8801104c21bac60186ed17fe1ba4602855d0ab2154c2cf879d16ca1c4c4bf83bb0712013402880770ad22a143f28bf7132a1e1430e8bd11333037400549958dd6300c2568a0b01ae002a3c2c6e9180a0b7c27a86ed17fe1004116818b0dd6300c36f83450f091f963748c0505be13d43768bff080208b40c586eb18061b7c1a2861b094a1e1633a884b109a1c1c38487530e521ffc0a980b90a86059c04180a915c517c62ae85590be215a41c486ed17fe1bac60185f10ada2cdc3748c050fca00c40178a0b12fe0624200878517da13c42ce887100a202f439389918e0e1f141d648718dda2ffc3748c050b3a09841a18339196601740f88b648f0b1bb45ff86eb180617c42b68b37005e25fc0188a0b0f0a1f94130855d0aa60eec3768bff08021bac60184ad03120144339c0bd0e521c2439f812682df03c43748c050dbe152c1a2833109ea0b7c2a1832702de05f457145f184c21bb45ff86e9180a15742a985f10b3e16745b28bed0776014403a807712fe2a140c5822d09ea0b7c33987270e0e1d4c0aa479d8dda2ffc3748c050b3e2d943758c03052a0a4459b819517a11cce037800a8ce7014403a897f03161cca2f8c2610dd6300c3768bff0dd2301436f8c971aee0df43f285f110661c2442687850ce62fdc30d84a50ce919ce3758c0304c2325c3c28d7706fa1bb45ff87e50be220cc384876d0ce612b45058031037e2cda3c2c295052e2cdc0188a0a8ce7098464b8d7706fa1bb45ff87e50be220cc384884d0e7e31fc3758c030dd2301436f86750ce618743c28bd1024a1e722f8c2610dda2ffc36f855d0aa6152c2fb85f107f20fcc20085c717da2fcc4bf83bb017e0faa3f2c22b045a2cdc017897e8f0b03c431f82610ab2152c6bb837d1ac212542328bfa8e67100405e42f78d0a0b12130c2610b26166c3758c030dda2ffc3748c050dbe15642a9854b0b7e16f417b87330a6614e424f84a5095a2fec5fb8a0b08aa186407080e3150a18dc16f860b0d7a124443281290e0e1c4c418897f045a17da399c2f70dd21bac6018c050ab2154c39986190c3611545fb473384c2166c3758c030dda2ffc3748c050dbe15741a283430e662a140c384f505be1bdc35e8323052a0a5c432886d166e282c383870d10621d642fb815507fa10040288beb12fe00c406547338dda1ba42c985bd0b7e09842cd86eb18062ffc36f87330cea212c42688530e0e1c24386886510661d0c3c28a0b0312049c008871312fe1f2e11684010bed1e163748c050dbe038406f8bf717a213b43a2c2d90d791cce14b82911416037c5e846f785be13d433a86bd10961506433886485ef1bac60182f7166e0a5420b86ed0dd2164c2de85bf04c2301436f86f717ee1ccc3a286750c3a2f442a087850e2625fc00e879d81c6282a389c55d068a0d0c38947858dda1bac2c28c948a831bb45ff822b0dd6300c14a82610b361b7c00881bf0eda1dbc384870b10661d042fb854107fa10040938beb12fe00b450547458dbe1ba460286eb1806098420b82f7166e0a5437b8bf70b26127c5fd84250acd1cce3768bff04561bac60182950dd2164c2de85bf04c2166c36f855d068a0d0c42688510e121c2c419876f0bee06fc200801112fe1c4e03a80ca8def186c25284ed0cea111c7ec884a8d331bac37685848977183c79e42f78dda1ba42c985bf0dd6300c6028339066218ac2b38615032a2f4430e82bd05ed09862c984bb04c218ae307856684c312ec3768bff0dd6300c2b68b370b261ba460285bf032a2f4430e856704c2185415e8be28a6f1c3c3a244bb89761bb45ff86eb180615b459b85930dd216fc2de81950a6d189e43487090fce112229bc6eb18061bb45ff856b17d615b459b85690aba15642a98455071200c40778077051112ee2c9859b0ace1bac60186ed17fe15ac5f5856d166e15742b48559071200c450584ad052e00bc4bf8401045a062c00886190dd2301436f8553068a0ce425d862b17a20b64093873d0e7e1c1c38488650e521af405e84f500a2056c54244bb8dd6300c2568297031618643748c0517ee13b409384638e7a1c1c3f284488677349c15b8d80862b1bac37482fd84b618da17bc2c117c50b5609a868b1a050b2e27a8154857b365415b8d2c8513154c1a2833902b50a1e066817c84d70ce419887af0585098619c83310c2a0b02126cd8303f63442121c2b71ead07f621080070fbe20a437c41cd90ae1c4a0e5c7630355068e1328f32832f120c1b1417b89fa056a0bcc57d0d0505b60b682d3059e29ca0b6ca6f05ba2a520a7cabf0f490536205838082832acc0aa40fb8a963f42054c3310a9605fa00ac0170026005405780b1031600440bd814d01520a1c19f80fb028226644e0816b02da021c4e28ab5029e271c0d18499096212f44e489cd01f209ac4de89cb053226ec30f81ca829f101419f818f0a0612dc2b0824d0a4e272c4e889c901f226f414f8299139a26ec3208699137e0ccc7d341418106050419d832b0399) (ReplayFast.packedGroup 6 0xa34086816e93af01344e9c6ed0aba154c1a2834306720e4c027838f18e2031c0ad80a918be262c5578b19010e04c465e49d18b360eea4e7c2970ce2049c42989cd900a1d0a4e5cd0b03f6358a4e4cd4b03f634224e3c04f001527162c785dc93870b7c0aa49c1819e10da3a2c61d0e8926fe6498d3906d2350a438c70d03121d0c09348338dda20cc2b5887090671bb44198c46937b150c4ddc73f109e1ffa4dcc04b01511cae385872a936f163c2ef49b5824e1ef40aa49b38c9e1e2c41fc859107d266e37486eb133526c60e2819c935b3d5412246f98df2001a4d5c6eb067e0cc413d827d0c16122c32c49a982521cbe066811885fb1e1417e44598dda1ba422c872f18ed0bf637586e905fa096c307860d0aca0d0c19c89a903e2067a4d4c04d0aa6152c26f83a2934f133412149a58aca18d24cfcd291b0e0cfc198899e930f096c0ce48718ae22d6a419c56d1699037e37586e901c2037c31e47e58c8a31a23efc6eb0dd231e43228c6c8e5f16845ba44598dda116237dc6ed0dd6162c63a8a4116b6311c2b88023192917c66978f411a2d11662ce85a316e50d4637586e901b6036431e416b8e1e1cba0b2c16502d6066a128c35103ff3c842b1416b83fe096c0b541ff82d617c40ee824b0dd6313c3768c4d02ca2d3c2b6822b052a01443c289350dd23144128861b189611646bb8c7d0d561acc6c081ff17561e5c2ca85670c2218546938d7d1ad203943ef8a9d0df63e243bd82b103a91e5e1a1833110e2085a0ffc6eb189e1bb46268165169e15b40f981ff0b2a35e40fd81b11a1d07fe0f986eb189e1bb46268165169e15b463e816b04560a542f880510dd231442ef8d7903fe03947c48a9c88b31bac37681650b0909463758c4f0dda31340b2883282d706740b2c5f100a21bac62786e918a21bb462686df02ca30ec25483fd0ad605ac5b5819517b2187422c416b844e167c16e81e50bee3e043c041658be201443748c510dda31340b28011005e261c0c5822d080202f439387070f0205ac5ec819516d6167c16e81e482d705940188a29005e261c3758c4f0dd2314430e816a82cb17c43758c4f0dd231440b2861d0c362f64625819501ca15741a28343010201fc02580c882cb17c402886eb189e1ba4628855d068a0d0c0b289870192012c1288a9d00fe13d416f819517b20a44165c1871f9509462f887850dd231443768c4d00e21f920b2c7850dd231443768c4d02ca06545b5859f04b636120b2c6ed189a1004116818b0be201443758c4f0dd2314436f8bd905b20a440b58a2904a21e543cb87070e121c9c3d1875501720c9c0b282cb1539059604186eb0dd20d1407080a90c7a2c240b28cfc82d71bac62784ad05221ba462882d90dda3134200822d031617c402886df0a960d1419882510f2a1c1c393873d0f4602e40918327010603c40b58181161117c63c28343067207c42f84851895a049a2f8c5f10dda31343c286e918a21f965b5859f1eea36122f8c6eb189e1bb462688510ad630ec2b68b4f12fe261c3c286e918a2187430d8bd9189606545b585f10fc925fe2ae8345068600bc06548518f0a1bac62786e918a21bb4626885117b226944d3819512fe2dac54e859f1b0a039430d8c4a934f1e141a1833903e2066a4d2c85104b62f624bfc85117b225fc3c286e918a21bb4626855d068a0d0c0ca81cf16d6032c2f8898693431bb437581c70b0921464bf87850dd6313c3748c510dda0cfc198824b0c3a21446c286371a52182c2c28d87038e267e4cf8d1090a31ba462887850dda31341a1833910a1267e13e899d84ce05ba4bfc3390f0a0d0c3768c4d0dd231446bb88518b3e07c45b547df8f1e1f7c122864508392026404856290672d3c2b685851af51f960728a9c8f7b1d4c433873c8f3b1c2c41a47858dd21bb42c985bc8be3051c0ee859f00b20204659458d839e162a130c8370f7905be3768bff0be22fac1fe86eb180615ac3748c050b1a2d942cf86df044e17dc41a870b10021e9c41987090e7e1e141308d850c3a2f443f28a0b052e06243ce84a901ca048c0b78a848b1b1bb45ff86eb180617c45f5856b04c21ba460288510c3a2f444bf8bed0b3a35dc37686eb032a16324bfc97f0dd6300c3748c0510a218745e887e514160a5c3768bff0be22fac2b584a907fa06541b98b370f8208ac0df870f0ee521463758c030fca282c14b87850dda2ffc2f88beb0ad612a41fe82610dd2301436f8d850cea16744288bed0e161ef41b9897f8fca282c2f88beb0022007c389897e8fcb1e743768bff0dd6300c2f88beb0ad612a43748c050dbe1f940718bd108b30b64148867508b2212a3f2c79d0dd6300c3748c050c3a1f923c2c6ed0dd617c42c186190f3a1bb45ff86eb180617c45f5856b095209843748c050aba154c6bb859f0b3a2d945f683bb00a201d403b897f150a1e1414b829114161f960718bd08f3b2fdc2f889950aa6157413086e9180a1bb45ff85f117d61e745f683bb00a201343758c030ad635dc2cf8b6500ea01dc4bf8a850fca0a5c1488a0b17a2035400549958dda1bac2c1479d8b3a351a2f8c2610dd6300c3768bff0dd230143ce8bed0b3a17c45fb861b13363612438c0dd1e4d17c63ce8bed0be200442ae834506862654065887112fd26562f880110ab215741c089950dda2ffc3748c050f3a)) (q (ReplayFast.packedGroup 6 0x1b418c828d02de04240948b190a32150c0ba80b1015a3222036c84b0dda01a45ed86eb18ea02d4634849f00da1e8c3748c7705be061c36f833906620c9c08186710c8a05bc0848b1905f20352036c6ed00d902d6376806917b61e8c3748c7705be061c01586eb18ea1b7c2ae83450686042c0868b1902de0a3417f83270252032c4c5806d845208945ad819516e501a637586ed18ea1cf40348a4100da1ba43768c770dd631d430e824b0056036c673863d05fa035c05a40db8dda00ac2ae8345068604a406680cb1316016c0b280b593a6002a036c6eb0dda31d414886e918ee187416f84f5059501a61488187095a048a015c6e90dda31dc3758c7500a200ac5208189095a0a5c05a86ff016a1ba43768c770dd631d40348bdb0c3a01b400580cd06a2339a05ac6e90dda31dc3758c7500d22f6c30e814f163200ac5208297095a014436f833f066203c4079816f04fe18fc338884b0e0e1d4c06980b5155d034e0c484f5138502d637586ed18ea00ac5208297095a1b7c3748c7700d22f6c30e80f1029e2c64079816f067e0cc413f863f0ce2212c38388650f2a0b6419c824f00da002c1a880db19fa319427686b90d0a0ae4082406d8dd21bb463b86eb18ea01a45ed861d00d601b45b985c502ca0bf40b840698dda1bac10e8585043a034c3768b5b016a15742ac8389002206cc03486190375088e0c489b483771bac3768c750056290425681890dbe0cfc19882dd139e18fc13f40698dda08745ad814f163202d40d086eb18ea00ac5208297095a062416e81270f361d04034870b16e61dbc11181ba81a700ac01c86fa80d302d437681b30c7e26840a78b190dd631d40158a41095a06243748c770dbe15742ac81ef01a603d463486570ace01a4632861b1af6273c4198011071101a605a86ed03622d6c3758c750056290414b84ad00a203743cb800b0bb601a40378c5f131605941f7801d045209aa069c6e90dda31dc67380d30d62338a16ec6ed029e2c643758c750056290414b84ad03121ba463b86df06720cc407880cd0246002c39f8709057e1e9461782d305f20c9c1148223131601a45b9421d8dda053c58c80b50dd631d40158a41052e12b40c486e918ee1b7c0ca8b7305ba1e0407880cd0246045439f81ad0e122f1c3d28303043a0c9a3c0c25b032a02d40e289a10f011e6e19f833104fe05bc0798ce719c2199467447818dda2dcc3748c770dd631d42ae85590aa60cfc19883890f02311c30d89bf18ca0d841af84550f36120413f47e58dd61bb463a85590a9633a424887e48f031ba43768c7716e60b740a78b19016a1bac63a802b14820a5c256818900a21b7c2ae8559067e0cc41c48c47137e0d7c1b0879b035a2f1c181821d064e1e8c3d287070e121e0442681e50ce2116431f816504fe275c088800a8f371ba43768c7705ba053c58c80b50dd631d40158a41052e12b40c486df02de06d407982ff0f36262c112801f13730c9c09287a50f67213c39f479b8aba0d141a180970191053e0fa814f00151bfe55784f513861ef409146738f4a0c9a0fac3451371053e2a5834506620a1a082c2c3185d02d605a80b7809a3d8205ac6ed0056290405a86ed0a960d1419f833102fa09ec58c80f302dd02d605a8cd30dda02dc65c8105178e33941f485e2820b334c05b8cb90dda0d0c198821307d2053a05bc6ed06860cc404180b6816b334c3768343066202d465c80b7842219ca05accd319ba00ac05a81f3020a020c37586ed18ea00ac5208297095a0624028895f002202fc092898b006600d439f81b706ca1c240d387290ed202dc37f83f50f660d4a082c3310686084c0f98cd319ba1bb40828f4f077a053e7b685dc816b334c37586ed18ea00ac5208297095a06243748c770dbe2f1c05a81050ad233940fb81f50bbe163c2ca8ce319da1aac3578675029e0c9a05ac0830dd61bb463a802b14820a5c256818900a2004405f812513161cfc10f87090e5202d2339c1f9178d03ee376855d01f6178a135c1890ce5041e39f884f0e5104162ae855906860cfc0e883870df5034e37586ed18ea00ac5208297095a062402886e918ee339c091861b0c3a1cf46328bdb0e0e03943a989c3155d00ae01580d31f55040e37486ed18ee1bac63a861b0c3a31940718bda81a703c437686e918ee1bac63a86df0206034c083810501a22c645578c6902de197c24f8645051a0bfc67f8d711a5e04c40978f67185e19c4135885504de1c3c3cd40df8402344a06ac2bf185d00ae1a1833f06720cc47e980510056002c1a286e90dda31dc3758c750dbe154c2a58331019e035c06a80d302fa31945ed863d155e2c64276861b05b2320c4e18cfd0eb204c43868c7110da137c34286b880570d1437486ed18ee1bac63a854b0662012c0c08b1900562abc07080df00da01ac63281650b8a2dcc30d81718b463612015c18500a21ba43768c770dd631d436f833909ea0b7c4e187530e0e1e8c4ed8b7300562d6c14a8223064e0bfc17c816f1f4e30ba015c6eb0dda31d4018802b188e262c112817093b71ba43768c7709ea061402889c30ea61c1c393804b00220d0c198806900de262c0b283fb017a087c1148bc716b6071410841718dda1ba463b84f507fe1b7c25481870ffa150c28c8c690f461c9c16f8559067e02f405c8011003e05c452083271f2e) (ReplayFast.packedGroup 6 0xcc41818d0e86a3171c181c20306050a1e4ca86e9189200ac37486eb18f215ac6a1414f8c263cb207dc6e90aba0d0c1a2814f019226342ac8331050e0e1c4d08351042203ea143c2870dd215741a18345029e03244c686eb18f200ac624856b132a332464a80ab19610a1e7d5828700561ba43758c79189215ac37680cd0b060eaa143c55d029e15641c0414f8dd200ac3758c79029e15ac624855d0ab215a41bf414f8dd21bac63c814f050e053c22c86e9094a26340c58011097620143a186eb18f214e45ae803110a2291229cc1b70d3112ee37484a5131a053c22c8073088e00443758c7900561b7c3b888390bea171c1a881a103922d7414a81bc894b053c22380110dd21bac63c802f005a2d74522849f852a062425681270e8620143b881be80e7004437486eb18f200ac1a2855d068614e429a840107f2263462880c7005e00b403a807300a22d745228b7515620a5416d822288b3053c2ae855906fd111e01586e9045608b45ae802f1319053e374844708b2053a1a8c55d0a960d0c198835088b3111c08f83450aba0d0c06680350016013406344478dda1bac2c683aa885702141088bcc87571ba42a58331068a060458d8cc919c2057c67b435187d6086417f430384322f3217fc6e918c600ac5e685cd0dd2318c3768bcd0bc6022466642fd900a1cb217bc22d080202e216ec4e507550b566ae8ce108be35a2143c295052e2d740188a44829f04a4522406f9eea01bc17e86e90dd60d142ae85530a960cc44cd8453077616cc0a782dd0c160b541438b1a85ab3d84165414f8dd20d142a9854b06720cc40278393057e05fc0ad8c350d46053c5584287850e002a037c2fd0dd20d142a5833100de002c06780cd02fa0b5216ec637133218d216acb1b0596182c18a42cb8dd21bac63c85590a960cfc198849104fe31b40b7864501f233a2148c4f513860a4435e40d78dda1ba406b8164852321b4084c8050eb10376305856681533c9405440db81b62ab454b813b14c9036e0848af7026230aa054c55301b61bac374854b01520a4426f860f01ba18d2148c6e90c1a06ee2cc869e81bb10ac00540a981521ba430686a08153154c19c834502b615741a18331037604146158291018e02a44c18af7026232f40438085183a03741ee82168523036c2ae855307be0e7c10ec3a50b260eea0b8c0d10c1e3c52082c105057605c20ddc6e915622ab454b868b020a05c615a8d3081b7013c06d41518e1e1d820a7c109020b340c15b8cee81b7154c19c834502b61bb4374855d06860cc4063810501b60e4c1c783951ed2085c0a885bf029d05462a98339068a056c01586e902a22ac42cf8a7482a30d14054855d0686031c01586e902a2167c4c68bcd18c601640448ca282a300ac5b68b63159a2dc42e6813119f5053e1a18331042e15741a280c71966332c6c1820112fa29ec02c8b6281b71bb437481650b8a116406d410b9f0a17da084c135025e2c5a082c6ed0dd215742ac834306720cc40f885930b7a0e3c7b48217020a26841af81b1038a0e22082c33906860cc415f81f10b261bb437485bd07261a8c1c78f69042e154c1a2815b1392037606e8a7a82070aec0ec40dd8dd22f345e082d51729036e1a18339196607c406d897100c625ea06dc05b00ba29d2034cd0f1afa099c693402b8dda154c1a28339005601a40ad8aae81af171422c8cb281ab0ce419882c080d31bb406a8c710dda0cc42a5806901e20d140be8b190a2604c43748c7705be13d40c3833902a21d4438887f309a21a14345810481ab1ba43768c7705be13d40c3802b0dbe15742a980d701aa2904081815119fa1d6417e870d10da274435e40d581ae1bb4198854b00d203c41a2817d16321ba463b86eb18ea15642a980f501e631a40b780d501b6319421184df0922166432b869e81b70a5c25682df09ea061c36f833f0662186c0a88753021609fa06ac0690dda0cc42a580f1068a05f458c80f301ea1bac63a84ad01ae130c3748c7705be13d40c382ad01b60354632861b02a21d5467787091eae1f9c22340d78dda0cc42a5806901e20d140be8b19067204bc61780d718ca0bdc08440d78dda0cc42a5806901e20d140be8b19025e30bc06d80d51482057c08180d7009e0e4c17e8cce81af035c00540d58dda0cc42a5806901e20d140be8b190ab203d40798c6902de108c06a849081af1bb4198854b00d203c41a2817d163204bc61786e918ee0b7c27a86eb18ea1b7c2ac833905861a1426e810918ca037406b8bdb1482187414884ad01ea1ae463488650922042e383863f109619c2084c6e90dda31dc16f84f50dd631d436f861b094a189c35c40db86720cc42cc82c481ab195c2b340698dda1ba463b82df00d21c1c43284f50dbe03542cd86bb0d0a1d4c0c3833906620b040a882bb185d0356015855d0aa60eec37686e918ee01a438381650ea613d40c3802b06860ce44e1806303e22dca05ac2df09ea01b60c3815480d31bb40c386eb18ea1cf40348a41095a0a5c09140698dda01a45ed884b0dd631d4374833f066201b408180e319ce319425280b5051a05bc13f860b0c6902d619f810319ce0cc437586ed18ea1b7c338863f04fe05bc25d87e480db00ac376855d068a0d0c036898b0252032a036c6eb0dda31d405a8c69093e1ff43ae86e918ee13d40c3802b0dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x1efa3afc8050ebd001e3cf80068f271e7c3c9474f8f3e1d3a39cc79f0e711d363fc874c8e6f1fe439b47198ff21c623eac8370fa91f2641b87c88f1320dc3c447ef909e1fba3f3c84f0fcd1eee42787ba801f219c00747f590ce1fd23e2c8670f891fce43987f28e9720a43a548079086207238bc8430e2d200642c88168e2b216438a47ff90ae20f23fec8571029158e40885628a87201c2a147fb9002150a3d4c7ff0a851e9e3fe85428e0b1fec2a143278f520c9a380c7a7064d003e382800e800f1c0400346f18de2001a3bfc6e30a221a1c273877e883b0d2c20e4421869610820b9c18502e502ee0c580ba86af0d241ab4175830a05d2215c3fd08550d1637483448757064c1d5485d85c6303a17bc18b05ed1f2e37387ca829b12dc0a6417b831e05ea42dc58d1751032e0c980ca818b064c06240c38326030a064c1930191031e0c980c682b7063c0ad4181831a06020bec18d02f9181e37686068c0b1bb430246038dda180a300c6ed0c011b2e37486ca8d071bac34146818dd61a0233fc6eb0cfd19f6375867c8cf71bac33d485181a23c5a0bfc18d02fd1b2637486c88d8f1ba436346c58dd21b121c1c19307051db6427876c909b09243c781d88f570c9c2a18c430f55212e2f385e08f431e841934825864e1eb43d5480d8492076c3c7cf9f0f1d1f861f483628cdb158c79c8811101a1fe442187e110b619b4210421b8ac63c3c4124215842a0cb410d449f808a127a0b7c16f0b1a0e1a39fcf291a2505be0b786eb0e7d1d861a481fe8beb1b343b040d78dd2035a2edc5db0c4e17d2422c6ab1af517d637485f4906b1b3401548338c4231aa411cf9103551c8e3fc87228ebb1d7468c416f8dd6208c5b0816e904719043238bf09027358c2f48d608fef199432646ff8dda1bfc3fb85710ada30f23fbc6ed0dd6316c2b78c3e8fdb186c5da47e5905221123efc82910b91cfe39f8c548f4b1e5c6c647118dd61c4237fc6ed0dd61bfa38fcd5d1afa11746b447118e221c7c591856b163d037e0fc80de8f470d241ab879b9e3e1dda3cbcd6308ba35b21a9c34906a51e1e1a48d388c5318a431387868f2b133461547878dd205bc314868917f91e1637686e9005631bc3448c248f030d241ab85d30ede1ec23bfc4cf0db21fdc402887a8ee71aac2b186931efe2032252c6ed09491dbe42188248ec31a5478d885a8e231bb437587108dfb001c37e87688ebb34c41328cec8eb31a2479947538ac6001c37e88108e8731845d685cb18b51cfe5f7864318a51c1e37686eb18ce190c5fc45f18e0e334c2f882691a091cb634387088e3f15b42b78ba28e232f0c590857117411c3e2c686ed1832172c60e470d84ba3ce2385c77f0d2a1e7c43047099eba1082383c5f104ce09b466a46ff96a22d4c2b58b408df7099479c469f8d9a17521c3c6eb070e1a7c321864117091a7e375838702de19145dd46999802076a338c859104519be6c681fb1a2d19b632386948c531ba40b78bdf0d0e2f82313c68d0d1600b22fac5db18b21a2462b45db8dd2305c60e8687183517165b3868916dd16362e785cd005514e667d82bb1b2112ee2b18f2106a512965cc8c410b9630f224fc15f0126001c79a871e88db061c149812688b3007c112805904d5111e314856688571b9c115856f0bed0eae11c80c6870f2e247988bb6870b3c2c0ea4383882a090406443518706155c1c2434585e61b22181c40b09f2158217fc6e70be90b2e37482a50c5e19fa14ac2df0d750a262c785e4850f128c1b64283894203d409141558316016c279815483eb061c16d805902a906ee03b82ef181d04b630780cf08a610e207dc297095a150c4dd812280df01341cf402d80de00b402586e9068a152c19c83310016033406782bf02fa30d458d8105059618440dd406f8aa6157403783bb0b2600b402786e9068a152c19c83310016033406782bf02fa30d458d81050596035e308869e80df1ba41a2855306860ce4628878503e22dd406b806302b62ac2016c6e90dd631e401583450aba0d0c01680c9131a0a1c03780cd001603ec62489950ad63324055804d196103ee66280fb0dd201bc066800b050e15741a18345005a03244c68331015632bc0fa842b163503ee2ae802d0ab226841c4406f850e1ba42ae8343068a00b4064898d031603ec1a685590a960cfc198812d0302291458d801f003a31245ae806f06b2318c17f8087197203cc3c38c0480df1ba43758c79095a0a5c037833f066231b407a851919ce048c39d88730fda11b431f86650fbe338460289a105050a1e0168c9280e7204c2b1402d8dd21bac63c802b00220a1c2238073005e00b45ae8a450ada127a039c28700e6111c008806f0dd21bac63c802b0dbe0d0c198898d03160a542b68b5d0062071452283031a2a0a5c256812704d6333c3a18289100a20e41a885f286071ba414386eb18f200ac14a856d16ba00c452281c5131a062c039844700221b7c1a183310cde19b4093826b0e861cfc402884f10721ca405d82890be6171c10c820117990a2602886e90aba154c2cd828907762ac402d8c50852b1ba44c6818b050e01cc22380110dd631e401586df0606171c2fa8835107620dc3d687410ee60a545ae8031148a0a5c4284295852a06fa181c0fb050e0df41a183310606071410b81b0860735e466486e90686) (ReplayFast.packedGroup 6 0x10646a886cd0eba35645e4861508aa06545d8862116f110666a786e90ab2154c0a786110cae350422a8d591a420d8c1c58b2b0d0e2ee420c8bb28ebb1cb46a786651342350a396c60d0c161d646ac40a9894a106c0d886ed0dd215942df85bd0dd600b45e5872d1a9e0ee4054472d8c3a06545bd441b894a1bac2ac8553083600b45e5872d029e182c3ae472d9aa2106c396475d9a9e11543f6472d9a120cfc198827d133a348220dcb2f0dda1bac37485590aa60cfc198841b0c1a1854308827d1a1234846a884551a9e099c59d8b890c362e2a20dc6e90dda15942de84a5067e0cc420d825d13562c9c13e814f06c635646848d211a82353c1c58b2b0c4e3cca2f8c689177d106e25286e908361d7422b848b09061cb45c585f11ab11d7637583870cbe3542396cb2f094a122c39687598d9a3542396cd191b32099c69845f1965e2cd41a5872c88372cbc37486ed0aca16f425286eb0be2053c305865f0eb22cfc3ae841b178a2f0c5948d2088371d7422b86ed0dd61ba42e4841b17922ebc1ac8583174a15ac6878ce104ca349a20dc5c90dd61a1c20d8bbd07162eb259fcd2d19ce099468a441b8d0e186c5948d2506963d7420d4b298d0e2ca466f82651a191d6637686eb0dd22e245c38b8b0b922e041ac858316fe15ac6c08d691af6349c3438b288be31ba42f88b8b0eb21b346ac47598be2366469787591a2d2cee5fa85cb17052ce615f86a0966f34b415a8cfc80cf00fc0334b278cae2c9c241861692ff013c1ef80a312fe0d7a38bc03f0e2d2cd66b886cd1ae92cce6c086cd1af92cc615b804310992cbe4db8d4a965b3d5420f4b2b8dd61ba45e08bbd177e2ca63448f66964f0cfc198827e964b199440588010af12c8e10081fb197d2c86006880e963b130c15686a096371ca4438c7b3024d1c4e43883268b1b163437686eb178617245e547118b22329a37fc593009a0ee41d044a596361c4c2ac855d06fe164c4db86ed0dd216fc2de81dd077212946a586ff036227243a38cb08dff1c442c686fe894b07742ac855d06fe2c744df8d4b0dda12942c68ba10b922e9a58ec1c5036e2c723a3c7870e8d2c7e02181d696371bb4375855d0ab2160c2c281cf07011c4e37686e90b2616fc2de83b90a9615744db83eb009e2c6c00581dd036e0cc458e81b5038a1c4c04f810f821e05f23a3c0430e8d2c764e48caf1a12010c7bb4b1b936e352c58e8d430ab215741bf8b1a963b06c46844b1b83f61c424dbc6ed136d2c6614f86809613062c3fd87a90e561ecc05d8323024d2c0e06380c5047a00e2175c15b05d603aa57fc2ef03e12bee11a860495f3085410b823103652b8e189817e95b312dc257835a95a7330c6628560959b19942ba4ac98466032a562c1f313292b061c48abd8a92124253dc1f303a629ea55cc45d06ad2ade0d9819d05320c3c13f4ab5833a0ba460749e7856a279a559c6b9156315044ec4aaf838e06ca556c1b303e62a7612e880c950b099c0d44a7b8e1a06d253ac26d035129ce295817e93a307744e84a6b838a06c2533cf3714cb09a41244a458b2a2802521c17d014d2906174822f068d28fe0e2819a834b099c0d24a3d84ce091251cc1d703ba066c0db81a6946f10341ae4a3584761812519c24b033927f613381a9036e27f2518c1cf033928be3318588945b1f943b349fd93fa0672515c129006928a622e8354944f1814512c40706bd288e0e381b08e6b1cd436d43ab881e0eaa510c36508ae0d8250fc7031059287675a82b51cf9286e75d8a19856a3a0a50bc6a70d3a0b9c3654a1585da1b2a508c29f0cfd1e3e0ec82858f1e091a140c28506560a02507c1b71ee1283606784510871282e13087fa9413033c21c4a0790362022502ce9f03f2387a501c0cf0875280630a856693ff185421d49fd849609124fdc4070c0918f6125863c93f33d7c1aa49f7856a3aca4fac5e90aed27ce04689f18e461df24f7c43d083d1a8e14b87aa8d431a8c2b286a093db08040eb49eb84da06aa4f4cb050201279e133880c93cb1d7c19349e383f206aa4f0c7d50ff5277e261842093bb07e40eb49db8c9a19243708301109e1b6a4ebc36906a9274e12d89b093a306dc0cd49cf838a0662414c8290ac5270e14d827e84ab09547d249bb881e03224dac257033d26b610481c10361019e05580669337092c31c4999880e08fc1ae499584ba06d241bc457106d263610781b0931726b420e497d84ba076c0f981b492f70d941de835e8e2f02ac00686f50e2e019a4b8c2b5108521ce3328867901620fc32648658b2a329a42cc2e303e1215e09480e8909f200c43d4843848e0764125883d83ba067a41bc3bd06c520a67b2841c903b1bc478f8354902f17cc40ac79d0ff5204627c84de8283061c0a0445987fe116207dc18901f50a460c382908def1b8c37b4805830e3e223fcc1871f2511b6253846c8e0f1c1c015428787ee0a1a141c18905050a5637182948e8b1b943a241798dd605e23ebc29b18111eb63758fc68ceb1b9433a4153830e054a36cc6e10db11b6e37086da8daf1b8436b46b78dc61ada1aac34906a902f60c580bc8173062c05c45f78dce17da093c189024d048e0c481228243062409041258312049235cc6e30d711af637186bc8d6b1b8c35a46bb8dc61aea2f9c6e70be51d6e3d6875a8f7f20143eb479f900a)) (q (ReplayFast.packedGroup 6 0x1bac618863f0ab2152c32f8be1091e0a34078826f02ea1d7c3cc443186720cc40a782430582182c0b78d5901521bac3748d831b1634ac35582b7057b30c41a586eb1e7201cc12e87930cbe091c22b861f1051090e0b78d59057a363421882430bb510c629c86eb0dd20ce419882c1086230c229cc2bd0a71176e1a586410e1110c615e816f1ab21a1c33642bd9ab21b340b784170f0a33fa0b7c14f1ab202a415e816f0c1e184c2ed84311b061b346c345db9652364a218c2bd029e05bc3098d590bb60adc19c833105821bb437586e90d5630c461684310e6636343328d788e6717a459945db906a34aa218c3390662053c0b782c10c260af437686e906860cfc61689a1042609f45c98be10b961cfa0b7c2bd1ab202a40a786ed0dd20d0c19c83311ad635b43ca860b1ade0b0469286ab056e24740b78c2d0ac6130c2e585c910b63d7c2ed8b931ad2085c1ef8b231ab50af60a78d59015200b415e860b0c2635bc3558d6a857b00b40158d5901520ce41988b35057a35ac2cf82c11a4a0adc48f80730e06268478281d4857b02a415e89a1133d0af619c8331029e0b04307802d00563564054834302ca167c35582bd1b262da4218873303e12cd60a78d5901522cd46bb8d791ad2183c4224b3586720cc4160802b029e356405486eb10b6183c59a8d291b0a361c15b866518652cd6016802b0bd22a763558d8a90b702a45a88d6a906b1b346974795966a35b23accb65162919b61a58d8d0cda34aa314c131152910c60a78d59067e0ce4198860f086203446968ce704fe0b0c1348628829f053c387c5970acd189e0548cf91ab2154c2a58d6b09be1e5220dc9d103a9053e20d80a9029e360c6ac8339066234a416082b70e1e189c0248cf88c4f02a40a78d591a520adc19c833105821bac0ed87790c4e196c6c386cd123e3c62313cd59056e2a7220dc0a9029e360c6ac8339066234a416082b70836189c0f9820119960f7c6b081b504ba2de2313c0a9029e0ef43138cf88b1b16345c946278152053c6ac82b70dd60124791880d0eee0974338865b0d3e361a2c6cb950d0e2e4220dc0a91b061ba41a18331042609345ca8b930d0e159c1cb858c8487133467d414f829e159c2cb8d4a829f159c6ac814f0c4e0ce419882430d0e00ac0b2859f071a0b04387891f1719090e6ac814f0c4e171c374834306621d6420d8213048624041c68b5f03ba2e3220dc7591ab2053c31386ed0dd2216c41a841a90b735640a786270dda1bac37483390662196c12e82c1172630b448e81ad0bd2161479c8d26906b00b42f489a116651d666ac802d029e189c37686e90b96106e06a8c2c8487216c20d414f9ab2053c19c8331058204140b7c6ab0dd224743b9414f86720cc41608d590dd61ba40a78659048618dc125816f1a5e0adc3ac8f3a82df1bac32c85c706860cfc19888350d9a05945bd827d042605bc5bfc38d0acd2dee2b3839118560adc4d08d26829f0ce419882c10dd61ba40a782430c6e092c6ac8d21056e2dec3acc759123d2dee6ac85f500e634bc18ac793048d090e19c8331058235646c982bd0d9a247c2fa414f88ae3564375865b04ba0c5415e8d2d048635bc0a78d6516f30d2479c4b77838a06ca5bac3df07492c9e1d2836309862c9a5b9c1e3163d1e0e28f83070f052b2e405880113e92b1e54d8b07025e3052524ca49159604d45634b7182a60bdc395875696a317a46b6416596a2059241ac5e910692dbe15d81da96471bb4375858306ca0d4a06fcb2301bd2db638181d896d719942f4895a96cb30a40978aaa8ebb01143ae4b63856e20325b0c5df03e62d760238f1c96b71c740484b59857633e210dc21b0d3d2d5e79f8f3704892d56023809096a70ef44ea441b805a1bb4374841b175d2d46015859d00592116015802d0bd221125a7c34b0e112d361ef8b49809e029a324cca9020118f6054834b0dd61ba4366880b00e63cfc016883f0f263d8c3248421083a186c313843d1b0a18f41234b478ec63d423c2c0490696154c2a5833906621a1426682bb09be0b1461587850b963c725a2c723012527c64f8809296872bb456e80f713452d063438af6967f301c2e48c1296770ef425d4b2f8dda1ba461b859f18711e966b687a5105109463208250965b0adc79c40df81be3332433c26910cd2cae37480731e7e1c0c7b181db163b2c742104b298d9a362a593c4570841281e50385aa95a734543d78d9494672cb412349b7836e28ca4d5c58f0acd267637586e918e61a24613497f86860cc40d982128e8f1bb41a18331042608441f285dc822307740ea40d786720cc415f80d6815304442c980a903e61bb437485bd0b7e0ee40ee8747195d1fb633286488ebb057c04941118152164c3a1855d0ab2152c1a183310eba159c10b8213009e0f7c4d0835f06c60e240e281b30016195c08884908ebb02a42c9874306860cc42b38217009e0f7c1b1842d07491d0e37683dd0bb91c2e38581da8153164c05485668e5b07ec0d3458d8dd21e142e5858d172117c62a087a68b1b172c2f844a58b1a1bb43758742839707ec0e5441b8b922f1220cc64b0fca3cfa054c4a5083206c40548b2f0dda1ba42b285bd0aba15642a9854b077225fc1008ad2883302a44db89c88153129420d81b503622cbc37686e90aca16fc2de86eb0ab2154c054872d1a9e) (ReplayFast.packedGroup 6 0xd1e2088600868714a47eb433f895e0cee29380688673177c2f2899903610cc626e83a28607013c2cc83a285ab28443298fb88593195450842c789661a0215ec5330a7614f434482fb15650a3606884850c2610da137c2a90f59098e27a85411f0e1aec15d8152844f089c2f9424d814a090e2948113062205f20eac2f10b761b220d2c241019505be25884bf023105962d785d70c09055e302814f8d92165465386ca82231ef4091410589ba18541d180090871037e27c84ff0871035e2a7815708a203b407482a31f2d035638e8b05012620dc080402b80562902054c02b060501a60158560806f00ac1a3402d858e0ca4164402b805a00dc3068069005602a46bd402b805a1ba419c8331167204141a5802d0b32035c0a785631eca00dc306811100d2362c2f4802b1a5a364c2618421166e191c79c40a98d0a26845694069820a0d2c016859901ae0cfc198806904ba09f44d080d5015234bc79c82b519fd0356082834b1a4e3ce415a8cf6815301a412e81050696053c79f8f37101620fc400811101521fdc332845708ba03542f488131a560d841b28245136e15e206ac10500d209741a5880b107e1fdc22e84570cca20042b9836506c2348c79c82b519e901a6082834b029e202c40081110dda1bac03480df02de199406a85e9159a2f0c0db897e81ab037c0a7816f0cca0354082834b005a16647a680d70ac63d94405883f02221a142ac854b1902059424687a50f2e10fc22087070fda10842f7851113b503560a78111005a166406b86ed0dd61d1c5e180d5171105be082834b029e00b42cc80d7101619c40888d8d13aa05bc3d78d1682df0ef4082802d0b32035c0888d8d0696053c2b18f65101620040b28d67078a334402783a50366130c0db8421069e27d206fc1f301be06d40b740df83e606d433281f3022200b406f81a507be12943d78d12834b04141a5814f005a16647a680d7101620fc08885590a9612344e5845d0e0e1fdc06ac5e90e7d01a606a8069022227220b7c111005a166406b866e80d30354082834b005a166406b86ed0dd601a468b8d7d141e161206ac105069600b42cc8f4d01ae158c7b28f3f0dd215642a589a11a4e0594246871f163a03520b2c111020a00b42cc8343066206d410b804f07be2c9a034c02d0b32035c082834b1e7e3cdc2b18f650dd21d1c1c3845702ca349c6878069083a28f43108b8a82cb04141a5880b1e121bb43758585036e34840d28d08829f02a40a781051a5204441a58f3f1e323ce479b877904ba091c126824b107a07520a7c0a91a520ad467c4111805a3dac1de83e50b321d0c082834b01ae202c78f8111198e2ae46684111820a0d2c016859901ae3c643bc86ed0bbe07cc7b583bd0e861ba402381db055a1a8426181111a463d2c6974111805a166437685df03e604141a580d71e321de40ed8743056a2cac67f845d19e9041601685991e9a350206ac6eb0dd23cdc7b18247083a187c41940379eb600b60a785650dda00b42ef8747134200dc6ac82b7029e1594376802d0bbe1d1c0f98f6907ca0ef43a18d271a4633041a4804710163c6478f877906a6075c1b481dd147e323a01bc037020a053c2b286ed005a177c0f98f6907ca1d0c78c877901aa076c0238cc6820b1bb419c83310582246206ac0d50692053c2b2802d16763da206ac0d50692053c2b286ed005a177c3a381f31ed20f9437583650b0633241b48f1919161de40888a3e81ab0d240a785650dda2d8401640778f360d4a01bc14f0aca1bb401685df03e63da41f28743015200dc6b08ccb06922d7201bc14f0aca1bb401685df0e8e26843a1855d0ab201dc0ee859f0b420dfc01b8b2f147e26fa01bc5590aba053c2b286ed005a177c3a389a10e860dfc05486e90aa60eec01b89bf01aa304201bca3f038a01d401b4077829e159401687430f0e1bb42ef81f3171900b60a78d5901521bac36f834306720cc40b7834b020a00ac01682430c160b0403b8d831902363469581650b3e1abc35682b71e9230cc5b48d1303e201d44d089831af208b42008f390cda19a4335826309921eaa03bc105005609bc2f4828d00ee0cec6ac89a103f60adc68240779ab202a40b7834b020a00b4015826f1e323dfc14686ad0d5e167c0b2833906620b041a18b690d2a07c403a8077099a0804028898316e22a5a137c14f0486182c0b7834b0152361c039879304dd0a360a782430c1605bc1a580a91e3201cc3bc8793051a09bc6c3428d820a00b40158d590b3e075415b8d2084df0ce419882c1020a05bc6ac80a90dd634a415b863d04921914619424386720cc41628242849b02a40f981b50499090e6a78d59020a00b4137824301521aac5ac426f81522a746c14243820a356405483430662090c6c288451342084c68a81fb1729090e082802d02de105c6ac86ab0c4d04160b78d590152053c37586e906720cc4121860b058204146948d85056e0af405481051ab2053c1218d29056e05bc3058d8506720cc416084170aa6152c3438f6709be2672082c16f06963d740b7814f0486182c6ac81050d5634b4343868906961bac21084570e1a197a082c1051ab210c436886cf06720cc40a78243058205bc20b86ed0dd61ba41a18c2d0b9617242f48b931836084c10b81a101060f7c04e8af504de195c0d682791846161416a426f8dd2))) (q (q (ReplayFast.packedGroup 6 0x125e0c6818f025e036c0c9897708020b442ad833d03060b2c3408a110b8a2c5435085690c32365c35c886b10da1e7440186d3092d059615986b1025e2b340c9818d12ee09440c1818f066e157c2aa83410c3a089410f822d14922b5458881650c0a2c242e385d916022c2c06d863d07fe146c36486db0b8a213a30ec6b1025e2b340c9818d12ee0b442c682510ab6060c412867310de1ecc5698b010f4a2b6c30e8b1304de186431785c50c671ae458a461d8d6204bc0c687a515b616340c9897703062b3416886730f662b4c5808b09162220943f5886f066e155430e86cb0c3218cc58684ef0891187635882d1025e09440c6818f0b8a2c5414a86b90c3a167c56d819514912c262af83410afe0d72569c01f024d2b360c686e70dca2c4451e8b128f4b1ac40c6812f049609442ad85550f4a2c346aa85990ace329c30a84548f4b063c0c887a49567117c2104aab8c5e18b40774713803a08a438946b1831e1ac45558aa98aaa0cdc36bc6c90d9618342cc86a68d6306340c78a5d05f2163435482d30dae2aa414b84ad0d421ac254fc16302451ac6371818f032625bc0c68a5d04a2060c2af83411b12036c28f86b10ad20d74553822d0bd21cd2358c18d031e297428f86e3032625bc0c18a9f154e08b420088250f5621543588674953f06340c78a5d0a3e1b8c0c9896f0306157c1a086050b8e1b6c43b887b10fa2afc4128675043e1ac453c88030bb20fd454f46d785a61b8c354818d031e297417c819312de1634128855b067a060c2af83410d42036c6c48ab306ba1a043418d7f154e18fc30c85e9045a1b5c43a887d0a82209435c828f09da29fc3188aa0956709440c7819312de216c64f801f003a2a642c08a6c90b7064c0c8885b0b0200ca54ec03b003a327a235c7a90fde11aa54bc193031a25d41168af0948306340c78af302622a4a314c18d031e18a24c9c18d031e06444c9813113452796554812f1625171609784f5162916360c6818f032226bc097899684a3155419b86850d92064c0c6818f0abe0d040c880db0dc2289450b8aef130230a45478a130a3e13d44f28251044a08b4114821f0b8a309459e858d146a0d742be857f0bb2309c6068c17095a007c1ff8087161109460c78a8f0aaa0cdc34286c9185213d416f818d15de147c18381911426064c4c086e10306157c1a08a41064e209443e88551f1618fc54b8c2506ba15a41288c270af630341ff84ab0f5509460c78a8f0aaa0cdc34286c9185213d40c68aef0a3e064450981931302245c37081830c8212b461088030cea0ffc1fa86ab181a094460b83591abd2a5e0c188251076064450981931302156c19e8401092e1eac2b484ad0d02309a520c18d15de147c18381911426064c4c086e10ab60cf40c1829305160a5c1478b3d17be309c5e98a3d184a10045208681054a18fc32a8c1f1f16308424d884e948315a42c082ff181a20e42558802947b157c1a0857d06b927962aa83370d0a1b240c6818f01b6289450b8a8f18520b7c577851f060e064c4c086e10abe0d042e38605184a172c11684010b1a0644509819313020634577818306820cbc1098217010605d45ef81ad167a007414980bb0e561c020bac0f3051627940ba4a25831a063c34686890eb1285e0c6818f0d0e18a63148af4941f07ec4f34a078ebe01a24ffc34b1b6127c61a58eda8cd7272433549dd808e27724e5c2010ba50a9615286310d0508e611c80ca800f011400349c986c210141b149bf8c22164435349a193e2076a4cfc3a308060e92352c5910c1a1afc352499d8b32285a19fc4030c2a037c30a89ff067e10e24ccc48106c5260e2cb83a492ff3c643b789d480f7064c0c7807a90b7064c0c88034908b117c1328f56906f064c0c680a0906b064c0c6883387be0282409c193031a063c40947f7832606340c7803d008e1fdc0248043194a204e03d838b01411fde0248cba8fb7184c33047bd8d56281a3d7c193031a027a18bc1230f6619ca088c3170632044403647ad85be1ae23d2c43d01dd1916204864485430a8414c81b28f3707bc0cf4799899a10823cbc37d06bd1e5614c819c892f08b420082fe820f0a5c2568125020e02ea249c4970a8e124a3c3c3fb09d61ea23c2c29b046206b40e8475f896e12bc1b041e983da07a401b41e783ce07ac01b4747849a0d8a3a1c0d900fd1cfe02783df07411cce2df8a250c0d18263048a2506b91c7e1af836309620e22386c23506a616fc1af47098b2e0f941d04707896619ea376c1cd00511bae13a81b48da3071c3688383018a104c2c346e9838e1b440cd838303ce161c20980c88dbf103457d4601880e1802368c1c51446067451f866f83660c3c14c802a8cdb2d14415429d853a06ca335c38906c119a627d86c88caf071c14f81b28c8b08cc04b80c68c7b1a84353860d0d95189e2ee85e50bdf08d41ae45df86be0d8c054c5210151176e2948ae28baf17c435c45bf8822181a2d7c1c505d115e610781b485d3066c174819c8ac3122c08c455d8cb6198425986828ab313744ff40a9896202a22a9cb190ca6159a089c311022614a40c0454b8a561792171c23705c600da29ec1c70b1114e60e3819a8993064c0c881c5006512967ba8454891b011c003443188be1f6a20ec193032200ca1c3c5bf0b820bb428286c686a7101c2ec82350c0d) (ReplayFast.packedGroup 6 0x6fc15e85c701b61e0c17d86c90db6298c43a88791f52139c16985410f3a1c1435c82ff095a18642b4868314c1112643887a8857b06fc0c7816501a604ec0c9818d026a25a40a78a5f080208b43738191131e09442ad833d066e155415e86cb14c6139c16980db0d420bec6c48d8f0b3a172452a8a57089212842568a5b14c219fc3288b7e889306340c8818f131e156c0c187050f563ea414582970db2293c530863f14210af60df818f02ca034c09d8193031a04d44b4814f14be100411686e70322263c12881830c322aa453184e705a61ae44368803094e12b452c8a610c62293406d828f057906fe0b28157831e0634358414f82ca06340c786b102ca034c09d8135037e055c0c6818f0abe0d04302814f14c6139c371819312d206444c782510306150c29b844914a6007c2988a61147a00ec3508c9e8a6306340c8818f131e0a5c0934449837e06340c7819312d206444c78449161229845238297003a049a0dfc18d0322063c4c784ab095a294c2248a6082af034c0c68165027604d40c7855f068218140a78a6305a61b8c2e3819312d206444c78251030614c41fa83ff14ae294c2ec844901b6292c53082fb043e0a5c39a40d382ca09440c9818d0306063c19b855f0aaa0d044c981bf14a225d430e80d314820a5c2eb853108020fd45788ae90c0a17640ab85c701b62b443148305043e0b7c39a45d7831a064c0df897502ca264c0c78a5101a6290414b84ad0c3a13a40c180db0a22150c2eb8013026622ec3a946b380261d4a2ebc537024d0b662cc856681a718740c681bf02ca063c2eb82d901a61ac628880da85b306340df818f14a205944c9855b067a129c25084ab15d62bb457280db08922a5c35886b30d021a0c15286550c5a2b5c56e862905b20a3c18088048d67112454b818d15e2175c0c9897506820cbc2b485811576007414980bd0e520bf43b68839037a0bfc0d085c70b96084c56846b1831a064c4ba818f14a2157c2aa805100b60eec57344498abe0d0422445d7831a064c4ba855f068210041ff8af115ca11262bd835c81a705940c6818f037e2944274819312ea264c0c1855f0682200c3d3854310da3e1c7ec853701a62bc41ae8a3d0af62aec572829315a5034e0b2818d031e06fc52884e91326094419b855f0aaa112430c86cb0c520a542ce8ae701a601441dd4449831a063c52883370aaa1eb457a86cb0c5a112457541bf8aaa0cdc36b86b10326063c0b2813112da175c5488401045a063406d86e1037e144c4c98251030618a435084e71b12363c2f48d7f0fd6290414b84ad0f56200c35988530ce91fae0c9818f12da216c64f801f003a2a1c2c08a688d63064c0c78165026225b42eb8a91080208b40c680db0dc206fc289899304a2156c19e8183066e15542e386db10f221ec3ce82ff0ad21e0c364862909ce200c2568a410d621a0a3c1c3370aaa165431e46b18c3221d42a0887b0306063c27386b910060b642538a7d0c622a322ebc18d031e036c37081bf03260594098896d0a26264c128855f06820644302835d0b8e15a40a786db0c521a8443b887b10fa139c6c48abf0bae290451e857b153a29a22ebc193031e25b40c18297095a19d440186b307ea2094545821f0bb229da28dc19514f906fe0c7818d109d05960c6818f02ca2bbc427818f02ca2a3c0c68aef0abe0d0428d8c250c0a053c5b282df09ea171c0c88a13037e309c25682970c3a064c4c082510306036c28f86db10f621f4401882507ea087c60b85d91721053e19b8555029d146e0c88165142606fc61384ad052e18740c78a8f032626040c68aef030608b42008a9f02d20b5c16d814917a62d9c13582f7803a065459e416982d2100411687ab064e052c17e89cd05ee057c0914169845a05a218bc22d095a0a5c16f851b02d305a40b183168a370b7c27a8401045a12b414b87ab02c203ea0dfc61d02ca0644509818f151e064c4c0818d15de09442ad833d03060cdc2aa851b037e0a4c1478b3d17a628f461280db0802147c2eb86cb0cfe09bc5b2863f181a13d425587828baf0644509818f151e063457781830c3218c43178c1f16ca13bc25385d68c3b06340c7846d8dc2036a0dfc165153e146c30e81911426063c54781931302063457782510ab60cf40c1832713b219cc4e685410eda1fac59e801d08da307c35886830ad206fa3f5c165153e146c30e81931302094451e87eb0802309254fc18d15de063c427c30701b5146e0c78165151e063457783370aaa0b5c16f8bd30a362d923f5c1911426063c547819313020634577855b03060c9c4ec89cd0a821e94606826f0d62307c27784a7153e1eaa3d2c9cd09562b4a358c6190c5a2d9427a86b88c3b064c4c08229045a2cf451e8c2482cb09440c9818d0306063c2c686b1025e0b444bb81650a5e14ec29984a7095612b45868b011626187406d86330e262094114822d15862c2458847138ab60634149828f15862b6c318826e8c67156c19e818d10fa21bc36c863f0cfe186431686328c3b06340c782fb01b505960c686b1025e063c0b28ac301b616341498193031a04bc4bb82d103061b8417d871282cb0634358812f032625dc2c682510306063c19b8555159a059418c828b052e0a3c5708b1315b628f4588840101b6125c31f8655161e145c36c887b1006171428dc62f0d95)) (q (ReplayFast.packedGroup 6 0x1e744378f87139a1e945808111017205243d585c509e62b1c09385b5002221e41c4856902150526678806d025e063458082d101a6166c29681690be621e40a48193031a33c4036812f12ee034c0c785b703ea29220b4c083031a33c4036812f0a9a063c2af85c7078e2c2c1f58359161e145c06d40b9830601b416889d90222209443787010e56064c0c68cf1025e25dc069859b031e0af405c852d00b2016c5248ac70b7605263ac814f0d7504460c9818d19e201b4097897705a2034c2cd818f07f6100456388790b6a16e43ac8a4900b2098a036ccf101a60cf40c9818d0306063c2af8341065e06445778a1313020524036811105221eb437284ad04d6036c183851f02d2309415285690c0e171c2c782d5182e0d4c5c880dd043e021438081750f121e0c10281a104f90b560c18cf1031a2bbc0c989810322284c14887ad0dca12b40888149031e034c06d830702d2309428f806d0b360fd404382bd044a2d9c2db875909ea200c43686bc857b1c043d5872b029602e2135c19114260a443d684ad0dca04440a48193130206345778cf10306063c1358c25109e05a2135c18d15de33c40c7884f05221eb4372811100da05240c9898101a6166c0c1818f04d6209415e886f16ce016465a80810b6a1d6427a86bc84d7064450982910f5a12b4372806d0292064c4c0818d15de33c4069859b0306063c1128b6704d616e43ac8c1501b613d435e83fb0a3e17c2152c6e50b361bdc33a8c2910aa16dc412822516cd0a46088806d0292064c4c08191142633c4069859b0ab60cf40c18a9f052232143418569021630940bc857b167a00ec00e8c9a852333c454f811100da05240c989810322284c0c68aef01a6166c0c1818f01b61b841488c25045a05a44128533094e21bc60f86bd0c5a30a2148c18d031e33c406986a510b6036a088c06d0292064c4c08191142606345778cf101a6166c0c1818f064a0a5c14787ad17a6036c28f81110c5e18c43ac8c1f09ea129c35e829110da016402d880316ce2b1c20085b9184904460c88a13052e1eb4145878305262cf419180d30ab60cf419b855502f20b5461286c7054a1d62036c1911426034c2ad83370aaa18640888c290d8e01b414582970f060b543d6406d832626040368b67044a0524678818305ae14ec29981f502122a7c19342d781a60cdc2aa8619022230a436385910ab60b5c2778c1f1402115216bc19313020644509806d16ce11646068059044a18640a4818d15de33c42ad818303ea088c3aa8109003a1ecc59e812304de05843d686e5064d04460c9898100da2d9c02c82250322284c0c68aef19e213d416b87ad095a0a5c3fc816102210b5e30c8193130201b45b38225054a309437181490322284c678855b067a060c3418a9f02f215ec59e8c0d05261e94193406d8c3205240c989810322284c0c68aef19e2034c2ad833d04d61d6437184f5057a0c8c114822d167a30940bc85b90f5a305425683fb00b601b40a0875502c61ecc09142bd84d61d6427a81931302034c2cd82a5184a16e460a83fb00b60af40c9898101a609ac3ac82a5184a16e460a81490eae0552152c4f50dc6064c4c08191142606345778cf101a6166c2ad833d0306063c18b84010f5a1a0c54f85690f9620e441d879d05fa21c459e826f181a036c255851f0ff509ae0a481931302034c2db85bb184a305402d84f304d61d5c036426b8326260420080d30b360af20a4ccf101a60c7418f82db02920b5c16f8b6717a630a42db8c2505ee064c4c084010322284c069859b0ab602f413582fd094e12b441c8c1f0f5a17dc2b482a485ef2d9c5e981931302064417b8a12947b1af41fd85f0821708b4200810a93cb063c0c9896f151e33c40698225045a29c42db8878932316d450b4815880220543e5485387f6016c4c887a68d6b33c435b80d30d4a18642cd818d031e064406d8aab031a063c52883070a26064c4b689930ab60cf40c88629142e139c35a886310d63ea43ce86d90db618fc2e386810ad21f2c548857d0af6214c53446b781a61a9430c8cf10b36156c19e8193031a063c0c88135027625a44c780db0d1a144417d898514c60b4c35b886310d63ea43ce86d90db618fc2e386810ad21f2c52f857d0af6214c52349858322063c555424f831a063c67880db14ba0be42c6861903060abc51282b90c5e29fc14789d915fa093a43cc18d031e2a9c0978b10902f06340c78cf101b6156c19e86810b1a034c0c981910bf215f42bd803b10ea205c00e8023130921d60c6818f14da04bc561485b900a216a438c01d052602f40a4882490b7156c19e8681032626040c88a1301a617e42be857b167a214e01d801d102f327c64e86cd193120162af83410c1619dc4d586068f5b33c43d68c268eb333c40c6818f0eb11fae17d86d88f5b06340c789e48f0733c40c6818f17be2b740988a808edb01341d1475186fe00d2052c1f301491cd6309848108751b5e4d582128d730f944c146a3845a100440b461d895a1a8a2ebc6cd0c9d14c62c98566875b164c02683b907450af63e483ac84a31fcc3a840d381a633c20e7c4e70d1613420dfc1cf033501ee026807a82cb19dc2c1414f829e2d04577414f8d161a2458b40d38ab60cf40c9818d0306063c19b8555032209440b280d3027604d44c78969029e297c373822d0802) (ReplayFast.packedGroup 6 0x4c40c68af3130a18a416f84e901a6166c35e886f10da063c06d86e10172060c412810706021e0a083c6e1031a06444d1819312ea156c19e818306820cbc3d2882515ca0c142c08ad10d0206b430586d6817301b4678803b0262063409a8af30322268c0c9897501a6063c55d801d01721a944c280db142e107464f40b999e201b401d81350322063409889a3032625d400e822915e6034c2cd855b067a063c33f8683016602e405e805900b6292457385bb0b66159c31486530ca218440a78b43023633aa05cc18d032625d419e855b0d0602cc2b481911346007411482930e520bf43d988390bee2bc42bd812315c902ce20083ff15e215ec572403b80da33c4069859b0ab60cf40c9818f020e1ad405c8683016604444c9896d0076048420083ff152215ec54341218326063c4b68a69003a08a409780ba8077064c0c7896d14d20074149818d14a20cf42ad86830ad2166c041815f010e2a2c01d8a910f9620e44e68120807715340c9855f032215ec2fc803b07d6323409bc48b06c104be0c9818f12da29a400e822905260cf42ad86830ad21ca417e87b3107217dc548857b150e048e255812682230cf42ad806d0d6a1a0c2b480b90c7e33c40698193031a063c0c8813b12d2263c0888a47052608a400e812314be15ec2fc803b14a6326425583ff025e1dc40de8137163602ea09bc1a1031a063c1a0832f0106080c10c8a4a825f063c0c9818d12d20ffc0c8898f095615342af82fd0f3e02ec1b88083069a0f141f58a56824706340c78cf100da04ec0c9896901a6166c3e5882f1f52036c34687ea816733c40368107067a156c35a86830ad2034c2cd80b304de04bc0c9818f132625b45488123150d04be19e855b00da1ad4341856919e2034c2cd8193031a063c0c8813b12d2263c52f8a53024710043e584ab003e20e43cf8372822301b40ab8cf0820f06340c78a410276298205cc06d0ab60cf435a867e816701b42ad833d031e02cc54986b502f102ce0368cf10ab60cf40c6818f0276298435b817880db33c4069855b067a064c0c7806d151e25bc0838229045a29b443c80b30f5a05e42be88050d0102ce069806d020e33c40c78a8f032625bc1168879016608a4536821f14f20c8c0c68a5d0322265c19784ad0172049407880f30fae2a0a05cc06d020e27943ac818f032625bc1128a7101a633c4547822d10f216e454d84f1063e166c39e854101721aea084c15f02ce26f409240b3831e064c4b7822914da087c53c822514e206444cb833d0abe0d04008801f016602bc54c857f03a2181c0f7820f1941041e0c6818f00da29740c88997151e33c4097810702be04dc18e82cd14fe04443d684ad0246034c0c7806d025e041c041818d14ba064c4b7808514f22a3c09b82cd14fe04443d68cf1059e29c42db887901b607d40b3810905f2166c39d87411f521e7410285f70ada21d209bc18d031e33c4036812f020e297406d86e103ea059c0af8a8f05f206444cb855b067a060c09b81690f5a05d43d086731f521ecc36c81250c7e129c33f862d154105a62568297137104de0c7806d031a29740c9896f19e22a3c09b819102d2265a102c18f06820cbc36c86db0c86171c54181ad043107d60c7819300da25bc0c68a5d020e33c40af812f151e04dc17c8191132e22b40c183370aaa1a1415786c701b61b8412787ad095a0a5c33987b30d660492083c12f0212063c0368a8f19e2063452e813705f206444cb819312de22b40c183370aaa041c34282af0d8e036c370824f0f5a0a5c380872b0d6602ea083c191031e01b44cb819312de041c5478cf1031a297409b8169915a004c407818f00da22b42b14107825e04240c7806d151e063452e82f9032625bc069855b067a060c05d82fd02d2041c3d6867f02ea0b2c3528a7f190e0b341934107831e064c036896f0212063452e8191132e0cf4197810701e203cc13f8a8282d3063c0c9806d12de042405d87251f520bf4547818d14ba0be40c8899719e218fc0b487ad020e058c36c80da82d304bc0c7806d151e063452e82f9030605d40fa8327059a05a20fac18f19e2063423641758322063c0368997051e05a60888a7e825f04bc3508d54825f063c0368a8f057633c205cc18d031e33c43ac806d01722a3a084c18f00da2a3c0c68a5d05f206444cb819312de33c4069859b0ab6060c29f853507f6100456388790b7216b42da875902da042435d886f104a0a4c145829714da2a0c3d6857d0aa50426678818d031e02e634480da80db33c40368109025e0acc05c4149835a084a097c193031a33c4036812f12ee034c0c786e70dc621e458a85b50b6e2c1c040805b18f504260c9818d19e201b40978977045a21e4069818f044a29242dc8b070b6e17143ac82d10b36053c14a886d0212055205cc18d19e201b409782d10b1a060c0c783370aaa02e42978533094e12b42558b0d0f5a2c0438980db104a18cc3428a250c5a1b1a05cc18d19e201b4097858d01a6166c0c780b905160a5c1478ae10f5a2b6c06d81110eb217143508a25052a21b44318fa90292145c5878655102e125c43c414983260634678806d025e25dc0c1880308021b6443c863f102d0446069855b066e1554165862f137e1b1a05cc193031a33c4036812f12ee0b442c680d30b36156c0c1818f0abe1c0441289d9064e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc61a484ba864f09a44d9432584f206ca191c79310c10ace00482b2863f117c1ab42b3817e3cac050817d862605f20e4c45f06a904263cb81c9036206cc08482b2863b120c1b0431b809a086403483d307410c661d283a10a42204218bc3db043101e603c89bb00fd0c1e15184b51f2d0bfe0c7819300f10bf6355869284330ecc10c42fb87b62f5217cc1b5138606c217bc1c903650b76332886685af01cc79c870312f90b561d2899f06750b4e2928fd685a30c4c0c042cd87b217ec2f142c98322063c07342b386b20acc16442cb84660322164c3590b16101c2ec8604857b11c41bc8360856708d42c542af83f627aa152c2bb1e0d0a561bc847906c10a4e22f8178852313dc27f83a284fb0f741b1426b87ba098e1d285df0741093e02683d507660e82114c357044b0ef44ef83a48447033c2ac422189ba044419f83a4843f0df41b04219876e01a2102c4df002507d605483a483ab2b6422a41bd9f2e3e640d2c4b506b5062e02489708307062430e4179869620a202ec4a700b905d60c586a282db011c4d041698092279a0b0c049141d055e0c58786829f1b440c986e8803b088400e413d85361e5209dc009102504e602687ae80cf003403341338b2a3f22097c3ef05b904962ca85dc8247013c419412181a23c52088c599066104162cc81048217013c41a410989660b22083c415034903ee28281d481b714241a240d38812031a05cc2f10a021b22059c5f90b0901b6232835480b309e40da403b89f61b1a00ec5cd05fd004e0c6818f19e2036c01d8cf100da004c09a818d0322063c09d898f052e12b40c989690dca034c2cd81830d1a144417d801d14c6139c16986bb10da21bc401882507f610041128a5514be16e4524401d80260bec03685110d1a00ec6788135031a06440c7813b131e0a5c0c989690dca034c2cd855b0306157c00e84e514aa16d42dd8a5f149208b4167810b104a15a42b5887d14a61b6c36c85c90c820dfc52b835914b500760698cf100da004c09a813b003a0bec288868d007606340c8818f131e0a5c25688a3032625a409e86e5067a060c19787050a863ea429b86d90c7e190c52786b3024a03c413f401d831e064c0c6896907f6100452a85b514bd004e036818d031e33c406980130262036c288819312ea13a401d8993095a1b942cd818310a601b46788013026206340c780d301b614440c98975026613a401d8993052e12b43728ae7003a01640c6819312ea060c5788401089101762318126803b063445d81930d6625d2009c06d19e206340c78a51032625b44c9801d002604e44538752803b06340c78cf101a6007406d806d14a2144c0c9896d0c3200ec4c98297095a1b942cd818300ba02cc54880b9063e089453785b90b6e2a2451e86288173063c0c18993032625b40c68a510a2602cc548830701f60fec05c8991151102ce116840101f5017667880d3003a1a9403684c7098a04b46b9401d831e01b467880b30262034c19b8555003a139c27284c50c522a2436385b10ace185469e401d8326063c0368cf1016604c44b6801d1522100411688a70a2604e401d8993052e12b437281830a8605ac3598109017500760c7806d19e202cc09885130076264c25686e501a6166c0c681830242007453481070ff6200c3e4886d025e29bc02e8a890b6a04440918628825f04840c7859b0b6e18a43a2851a80bb064c0c7896d00ba0eba088c1210b36063c2dc85b502da1aec314410780da33c40598131031e064c4b6803b13260a5c37280d3031a0fec54485b914de089406d8307020e02e200ec0d319e201b409881210326063c4b685130076264c14b84ad0dca06340c1811107f62a242da8629003a048e34380da803b04c40c7819312da060c4c98513024204441fd8a890b6a18a42dc816d003a08a42cd80b90d76058443487b3024904860c784e709ca18a42da8a888223007411480fb8212150c0b580ba8173064c0c7896d0b36060c29a83fb151216e42da816d0c52209443786ba816700ec678806d13260a5c25680d3032606340c7897514a213a40598abb003a03ec1fd840115ce2bc402cc5b914920b6c02c8222816706340c9897519e2034c0c780b3152e089452485b915ce0fec07d40b380da06340c78a5109d2064c4ba803b19e2264c14b84ad0dca034c2cd818301b6144405c8ae50166041c07d83fb08020fd45738af115d216e42da8353149218a456882db0d760c1455840fb99e201b40c6818f01b6041c2888a5109d200ec4c984ad0dca034c2cd855b0a9a0cf40c183370aaa0cbc0c8880310da0a5431486c70b2226fc353861501f603c413f84911685041e19b85550d0a1b1c50b40b3831a064c4ba81830ad215fc05940b9803e0ffc22440b3902a2bc201dc06d19e2034c2cd855b067a064c0c68183031e064401d813109d204d44ba89a315e602e4083826f0d0605e4572856901662bc425586e70f9620e43588802820f02e40368cf1007604c40c6813515e613a4069859b031e157c1a08619130a036c3148511142e0b7c35e88631f52041c18d8a970db615f42e38606820f186401d8cf100da04d4098818d15e6261431482df09d2034c2cd86bd10d61e744318fa9031e036c50b85110172064c4ba855b067a041c18c86d90c7e1a042b4857d016617dc57841078c3200ec678806d026a) (ReplayFast.packedGroup 6 0x77443c8193031a0cdc1978431192200546788d1d057e057c15a89748863064c0c884c90066341c181c1b700f707e479789dc80bf1fdc1a5875280af015c03d8cac80af0cdc197883310f2017c67883031986057c0c680570696231c26e8d3c80af21e467883031986057c08a833d031a0cbc68e8431001a32442648d0704f6099402b8ade88630c0c67882b50a810c0e02f8879009e042c41b8303022234d41de84c3086234f24b4c0f903551c260278708906f013c41b469984021a6242accf105763552160c3491a6908160af80618d9a233a02bc193031e018402b896a80bf34741028337065e0b0402f807b196e329415b801312d23c8c0f9896d0ca5017e68e82050aaa0cdc42a86c7065e0b0400987f7098635346788d5510fa017c17e8d450b260b242e1824b03ba0a12102c0cf0409215642a820492db130c43c8193031a1d343588ca1009e027a4b4c8790026130c3be874d0d62271c6504855819e215202fc85f10c21d34381814303b2018c02f890f101d22b615a83d890fb0ad415b8d0090f3045466c4833898620ca2a0c11519e2330c2a08cd88ff301143fc486f8c1e10da37ec6fd034d216e4378f46822b045468e4835866e0cbc26e8832903b0d2440e4115906a0454068818d031e064442d4875856a33c208acd3d031e064406680e9059210f4125818d0322045408b825d08ae262a102c54d040921c6100821a90df3c2c4f1486d898620d2435c6151f7121a61348b3090b7045c21180e886af0f141ab485584b60b22429c1950065213e0af8ad09077004c19b832f058920d619b832f10670afc00948298552074611b81d0904f149c2484681902a06d41898036858f1a0416384b9086d205e3f38444902b06cc11881b4902708f40654811832a18ea402c4af0a0201a2401c31102323f5a3fac2ed0d8d13463d387f509a1113e22787a0850b0ad4142833e8ff30d2c40747e18d3e1b343f047eb841a1baa2c6c58d03ad0ebe1a5800d075d1fa607380eb0a06056a358c0450d611f8e50383ea8f2b0a443ca4407880e176457d47e18d2a1f7c41347d78b7228d23e4c6710d3d1ebe15181148f5b124c24887ab89620d7a3d2c129022d1e86307843887cf0f9c2ee479d8b8216f417885010d8d1e5625782d48f1313dc257852100d11e1e0af808c88b30d2c22c4675880a19d2373c349101d0176277805c83fb0d2c0fe41758dce05d20fac04f03e908862cc822081af033c06b401d87e60072127c597049d069625f81a48d6f013413545e3833e1adc0cd434584d20d12126c5e3131a09343c0c23f0c111afe35f869c81fb1e0407e4783877a0e723c0c11f01d11dd62cc8ca68ee33e5c2a7815a8eb3092c07647578986260a2dbc5b71c211d561ef83628a13013c28447458bf2160a35ec0090d791d0e3b589fc8e830cb415f4345868a2992395c64d06ca28ba394c7791e6e210a20dc3850496091c3c5878d1e121de420d81a6870b06740cf81b703ba0e140d34725833a067c0e181e68e2709dc10581b48e03162437bc23f0c091ba62c980dc8db7182c38746d78c1619dc31a45c59e6e1f7c12385c50d25040e02481028d1f164c2cb860487d31b3434742cd847a0322126c3e90fc2083c126835f09620b341c446d18d9a1c2a2c3c5f90b0d0c8e19186948d7b07bc3cd83b90e851ade12581b71e8514de15a85368407057c1018ace8d6b0d0c7eb83db06c51ace1338f508a6f099c29b40d582be0352358c15f02891aa61538f968d4f08040ed451b84ca0adc28d4205865e155419b82c304091a960248b6e8be709a42f945b39eca16ca344c04502be1a2437c467986f219e42c14541808a057c2a086f882cb19dc0b28589047e27ea157c80b1e120aba351c66313351a2662e81008d0716641d246538efa194a33ac5510a92102c339c4df073d16be26485ae82a3054443e466f8b323f220fac10b07be07d439f466d83f628e2329c7910315194633b819f0c7218ce05c86368c630dd430245af8b5e29ac0e28a3f03660674117830f054200da317c42f0acd18b651181c7033a19bc0cd462988161c7a015c2a1005518763b1861c8bc70fa410785e28c3b09945ab89b703510c6e2cc831a84d7165c13545f79e3201cc3bc8793031517ce72082651ce1171635485c48be3166450045c5849618ea2dbc2b504ca3c322d9c4570f3116c638e80928b5b057c15a820102d916363ba85a8883b1074124453f8ec6278a1d7c047101e0eba0e9c1d302890c6e29f84db09ae0c6a2a9c66d13a90426084821e8a870adc124424d8fc20fa41078579131a0934017835e8a831d2c0a2453f874a0c5c1d1453b8cca1184433441f9f66107a284c10b0a1114de0fc8f328a673c4c15a833f14f63c8a296c9e10791146e0fd8f328a270e2c2ef45098e7e0f7c1af81f506c513c63e487fa898b03340678e548977033c76e44a7819e39aa24bc2610fd111b615b81da867f012419f446383c60762069c23d01a5116626682b90ee511261a48562883b05143a6879087ff1e4412343fb94d6071455641a383f2068a1f7c3490ea50f661e2820102be05b21e3c5e913950ebe3be89dc86fb08041e2878086e73a2415a8ec086e30f141a4820112fd0d164f4878a800f0d2400343418ec20c7a19fc2b503b10cee0228752851703f4080828b024d08a63da87e30451)) (q (ReplayFast.packedGroup 6 0x1c0c4f648798e1a06c243bc2691d4d21d60f986a490e313ac505836a90db149c2f248558a4e1772429c1fb1c492126258841300a90a1e2518286908b11dc02a483b8762015241bc3d50bb920d671c82671c8108461858211057d20ce27c852100a920a627784ed15491d063a08606904f148c26b83d300a9019e0f18066902b0d241e28870900b12041ad480393f2112213bc137091609e419285810cbd09ce13b8273006d0c8e1918a648fef166426e839c861323ec447840f0611035602280d48faf10343eb47f5809e02d23e4c5ff04021f243bb446d808e080423647e3809a1af400547bd84b603b2198c36906610526118830f0291177e3968f0b0bbd05f6050817d01451e9630989aa8f3b08044f68a1f13a91d8627587608e773df439d43018c8e0c02063c3b9018d1e561a783f107911e3e26f839c8ec30fdc1d4445b8ec201b2180c30108b51a6e34d86688e8b12c425987448d7f16641ce40c98192025c11e81b08b2318342c886be8f130e740f4836285c3096c7ba8987105218e2150c2e11b9e20541504751809e04e2150c2a1006d1ce62b286388e4f0f5c1d0472586c2209c1af412b81a211d409581188e17184c4e040978812025a36cc7391091157613b855c85af0ad4001800105ad1b2e10586ea8d73094c0c88257006d1ade00082b70f1d098e13682628a4b149457146a782ba115c08e4681809e2dd233fc4810876062621b83631392148c27b875f00a9039e0c480e68277013409d46318e0a18b67be84688c3312f433f45898b1218c42c24335809a04e2108c329066a08422ffc0470d4d17e63098439086e134c239805480ef27b41e28076812f025c16545df83f62c7a061c23d018504962ca81250c4e17fc51b45bf8fde21da2dec50701d105be0b7866a8abf01346e642eb85d603a21e7c4dd087100ee01d87f505e603b200ec3f30b9a00747bd83ce8ab7155c259836107d515561948335042d1536607822f0652085a184c233018d015e18480568a83183c22989c08a2708fc2bf85be89930d3c1e5448f8b261e72218c2b71db1107e1ef839e861b14940bf42ab855613047cb428782ae1eec1434181861a06021c9c4ff067b102c02a4035881e00d219bc4c1055619fa05dc40101750cbe170830b006d0c9e2f489f50b52201c40c431b836206cc0ce819b062f0c3c00942ff8bf227120ffc34903fe28a2171c40910250b564cf8483016a0f7c1ed84350522079a164c32714c90a260ed81f305110b1625e840500a90b066d482b19d6e05ce1b48eb282a30ac428f82b5056e05cc0a886d884f70dd402a426b886e148421c422d900605fa094c22f0425039e25087a6817708b405d406b801204a4073806b05de1fa2131c1ab1ede040212fc0cd0f4908e615d870a805716642844013802600aa110c01310090866009879483fb004c16a41e980261e220f3c0130fc5064e00986808323004c392418f802618b20c6c0130a25053e00982628277004c18d41398026088208ac0130431042e0098316817b004c35b40b5802609aa054c0130bbd029600981e680d3004c0f4405f802602a202ec013029d015e00982e280ab004c0344037802600da029c01307b60f7403485010b7a170c11d85be8083013c35c403580ea08e2019c5990ab2137400483a4802721b40198d3d106a20ec0098cc302160b040198d3d19e200d465680410fee137409c880f1aaa07cc3be86a4802701040198d3d10f2020c0098cf08083014c661804119e1014e02b8035195a012c17f83b91a8a077400180331a7a0e9c0c78191019e03a42298d4d0f7a20d46aa404190f2057c01a8cad00ae0ee46a28083000600cc69e8879032606340c783370aaa064406780e908a63534365804119220054218897909ba1aac6aa4041806634f40c880cf059200d4656804d05fe064c4294035806634f443c8115067a064c0c6818f065e33c401a800d1a3a324406789c70992330c683827b02be0994527805512e500d60198d3d19e221e401a8d350216330c009c15f00821504156885509ba004a020c0331a7a063419b832f118e137442a82c5117500d61a48cf10082203c3be80331a7a33c402b8193031a0cdc1978d1d057e20d443e80131aaa15041c580a50d4900ce43c8033006a042c69a845f19e201040fe8cf1006600d40858d3510f2003402e8d1d192213244228d06806b00d443a8d1c806b21e46618cf102be015c1d3803503ba00cc1a58717192200fc68e84c9083a0994683403580ae014c0048393006a004a029c0570066105c08a855b0a9a064c0c6805f021634d424780b5014221e422f8193031e0e2c0fe8aa300a6262205ac55f0216156c0c98191001a32440df875080bf00cc43c805f001a347464884c91a0e09942f1405f869633c42a0805d856a347201ac2ad031e064416480e9049610f45198d1c806732b44198c910276330c02f8013055a015c1dc8879032606340c783370aaa064401a8033161220dc4d7897714ba2c44200822d017a1c9c7c380b519e22c5402286cb0c32347420e841f04be017241bc13b198621e40af8cf0906704ec02f834b0863330c00982ad10f2064c0c68cf10a82057c00a89768277017c00982ad082e21e408a855b0a9a06340c8810b1a6a123c22f8a3b161e03cc7ab8d1c80bf017c2188cc302763c9a218c04d05fe) (ReplayFast.packedGroup 6 0x394c1698e1d02be0bfc0308ed285ff151c2a78289034a0d241a58ecd085a26aa144c3491cf60d2c76684731dae11d472984af096612c424c85470b360bfc14483070e8a0f9476782d31c3a057c46188bf119622f427587610cca1f1c3f38442860f0d241a58ecd095e041476c84731dae12c424c8ed30d9a24d44a4892d0ec213ac40b87c68513151c14442ff87160a2614483e506923b4c1a58ecd08e63b5c25782ff0c2a3b64150802d0d9a247a17fc349069628247664289869239ec1a58ecd08ea394c2398ed70966155c70e83eb1fae057c3a288cb1d9e199476a827d8c1e26aa0d2c3ad0b260e941ce8009054612bc4c941258e7e13e4340410d8aa20f7c02784830912102c0158672817b27244d78360816b165c1ee835f017a02d418383dd01fa0d8c23c848906be02d42088055034a165c17f83b5073a1e2427e8857071103f605e8067034a0f742cb8125073a0d7c13e84b1081603f417f83b505460e2442a85b9082e12940cd803105d503f6033859707ba0434092898304fa115c1ce835f08160e9c01e841706961fd41dd85450f5a1b6c07e833d1d0a372c74081e30d5616ac40f87030542076207ecde91c563bcc0f1871701fa36f2092c4c300ce105c08683dd0b2e09f422b83190a4200f426f8551024a1e5c31384210fba1de41508288824b0434033841704fa148426f84f709fa06941ee80ed024a03a219ec7990fba1de443a85e4860f0c1c197c57f0f010c1e0cd82e913410a6e30b8566816b0f747da40a983c60cfa033c0a900ce0a6c1ee80b506be0f742cb89b8816b02d41ee81970b2e38f40868e61034a1fd421a839d0f4211ec2388343005a0a841518e5d00aa396435585070a0a2bd454a81311851056626c888e816b0f7426c84d300aa11c41b14067815204340d283dd0b2e019c1ce835f04fa12c4290878f0aa213f427b80b505fe0e2442b8e54816b0f742cb8067073a04341d0827d0a421e3c27b84fd009a069476e8ddd1cfa078c076824b050a3ad2033c159074e04341ee85970fea0d7c05a80bd081600f476e8e1f1dca377473e81e3057607643be871900ce03f46d8415981520f741da8e5506c611e419e40a984fa1fd40548307065e0f741d882ff01e2115c1b982a3090e0d7c0ac85af07110dce1ee87aa865f02a4183810d07ba165c3fa83a1073a00f42618e7d1c3e3b940af82bb028a1d2c3bd8288860f0f742cb835f04fa12c423d82a3073a134c4dd42a3876a20ea14dc3dd0b2e0d7c13e847b08460e4c1ce40a981520f742cb829b07420e7402684d306be09f425889b903790a6e13e83dd06be11ec23881150b2e0f740d2840b07260eec283829a85430dcc15d82b71ce90a6e07880e901da049407ec7970c4d02a608681a507ba1fd476e829b0152260c01e804d06be09f420584571cfa387c77283bb1bba057c15d850709fe078c0ec8777160a03f20d1c2b7034502a61ee80a905373b7408683dd0b2e1fd41d0839d007a01342618e7d1c3e3b946ee815f0576078c0a28fa103b104360d2810c842309b410889ea84c709b453a8211945a193a0dec055077614841ce41a5801202d2086c3dd0b2e04341ce84db09ae0d7c13e84b1137504367d5810c82b3395470f8ee31cfa3a7c5028262824b0a8c0de410d821a04940ac83dd04fa164418385bd05d504360ac83dd0b2e1fd41b18479067a02f405485910a0e1414074810d0d4217941508210824b05641ee85970f2e02f41af827d015212c42058591034a01541da8124834b151414d886d05d60eec2fe85b50d420a8c197415987ba26cc4db80eb01da0b941798159034a02a4350433d86be0d8c244833c834b0f740d28597073a136c1af89bb80aa26e620885dc936726cc4dbc3dd15b204ec13e85970b221fdc1ce84f71f9d16461af8ad9081602a41c984ff08f60eec2c8845493670f742cb80eb01da069409d815b02f6141c1ce42ff87ba0bfa4d7c37900a9268660781f1047617824cfc1c1038600da4cdc1c10386064412c8036932f2c9451088728d6f066c0ce81dd04961ada4caca0d00a9264e25a82ea932310441af498f8e061e4c122824b1f3a273a224c4491eca1e623d1c3c50f4617fa42dc267056e216a131c15f04c5263622e82288c63117c08042bf8616155415f421d89fe08721d5c40f106501d603a83aa869f14541a7849d0c61262e0418045011a1b7437a888115c622124c4c40f01891d5e1de87568dfb011c0fc86fc8833199420c40d5840217fc06a8776930b267c1d183b500a926061f1805492fb0aec3e4497b836606d40db81f312f50a9e1de879c853b0a9c14e497b92fe25ec56549798bd2057c4644977868e18041af478d9efa119a380c7010f1925ce15d816c92e33b740688e5892df19c42e9496d819e3b322a1c9950a8525ae13288768e031de42ff45838e02160a429c8c710a6382a463c1f904023a92447c4d300a9043e188810e8137026c53944ef869e12741b64187830e13bc382483581fe3dbc0d5411d84f2047201dc4fb00750b5606882d48a770d2c29d45f38be620d23cec0470f39156e25e855a8473012411c417382e636a2264c515099117ce07885f28f2b0d2459045958a2a1e5203bc04700ed0f3e30a83ce87cf011c4f6429b8b2a0f9a02bc29b00ad1a6e173869a872712dc1c942cd882600bc166487d80e6))) (q (q (ReplayFast.packedGroup 6 0x3f42c9834b08ae02b415183b1106611ec24483370d0239f470f8e5502be061c75a40ad80ca03f42c9834b0e7e069418380ad020a3f5c0898ae31cfa387c24581b51dc63a7c29b8eb4815b164c0d280fd0e7e0184032813b016a00141a58307020a05a476f8ddd1c3e0fb41e080ad0402015404884d70d821c743508777055a17fa183c593034a019407e83070fee185426e83d304421a72183c06101fa01942c9873f016a0d2c76f8e7d1c3e115410084d70d82140c1ce86a1077a0ab415f816d11f604c4452416981fa0184032834b020a39f4337834b020a02d476f85930e7e387c1008ee10b36001477183071db63ad40b482b507b90c1e34280b5069615a433283070cf624c446589470a3e23fc275870d0752256c3e185c90fe624f4267882712a9019603080fd079e164c23d82a300ca10bc1ce440982be38921fbc20105350c663668307040a3972032c06101fa0f3c23d84090012120c2c982a30e7e0d0c05a848100ca15a42cd83bd07a60d641cc805509c2113c33d831909aa0fdc77b8e5b1c4a12bc77a44d59dfe3bf47308e2b095f19940af88ca87ef0fdc3668e291cbe0804254c15f12e50fde49a88cf125a25644b183f7030a132c37284a906890c667438e891d060c6474244098546164c4c2840907410f3e1a58ee501fa02d476f83cf0d9a39f423fc2bb07d300b448f43cf869603f405a8edf0b26018419b8ee30546122c39f8e551c3e080473e82bb02be0a6c0b684c30f050a6e15d86a51f421ac2032c59300ca0a6c06e83ce85370a6c1a580fd0b26142470f80b51dbe08040028eb51dca0adc406825d0d9a216c48f89031d3e373c57c429b80ca164c31540658b260fa4032829b08fe159c08f83ad0b2603f4030847b05461cfc1ce8359130a0f4c581800909060d0c1a48425054200b40b1890d1226247c48788870a3e1b8400f8286894b3bb4710897d1cfd11fe14d8593085f10b42b3440987a6056214dc3e90c7e164c14d43e981fa02d42c9806106960cdc151873f079e122c2408edf1dca3b6c72a8e1f1d6a00141a581a304020adc1eece9f101a097455743cf8b2603f4030833705461cfc1a58ee31c52120c72f83430ace3a1c217842502be058a19bc0fd0696121c23d8ee280cb164c31f829b00ca03f405a863f0b260184241847b19b6398472e8e5b05461b3439f83370686159c33383ce80cb03f405a863f0b26018422b80f107d211ec151873f068608141ee806504d20cdc1f5cec10d9a3aea19bc8a1066e258a1eec0f107d21b9433383dc840b3a1477a8efd040a389a1f4c0fd016a18fc2c9806106963b7c7728edb09221b341ed8529034a233c28486ff0f2e25044c48e1f010e225a1eec0f101fa164c030847b05461cfc1a18567079f164c03080fd08f60a8c1a4842f084a10b41ce835902c60a840168185121a244c48f890f07ee147c4384373805a23ba1a2c4f107510cf630a84d514190c6636683078ad2199433d896285ff0adc3e440fd81fa0bb61a4834b1d9906962908527073903f61a4859301fa0ec411381a51c390b46487888700b6229a113c04f0e4d06961a48e7b044e394c4fb8349090a3b5c07e85490aa2001416883ad034a376c1de840508120f5476982010bfe1ddc38e8091145602ac6d742d1869203f473d84c3085a137476c82d1077a0f544be8ed285a3164c1a482d10ef61f7c34a86cd1da617ec2ee42d1869217fc4d58ed2844f020c1a480fd1cf60ec4078815f0686089c45d82890fee00b2144c349077a0f540b682011da5089e1a489f681fb164c030834902b203f41da82a303fa11f423f804f1ca638741a484571dae39ec0af8eb3030f0ad41a24163879e00b415088ba81fb0d2403081590b260e8c1ce8009009e149c70e83eb00aa114408285f91db23acc76b849510b63a743f5831b038601a44cf85c305da067a032c0ff0db21932030c0fd00ca018423884790b2612bc25985470a9e137c0b185090685058e1a587111dc2164c46188cb0c36233434b856681fb01941a5806108e211e407e8edf0b26395423b8ee30966151c2a78457034a1a041de8e1f02c6232c73e8201077a1d743908c5d119e190c08041638696387c07e8e55000a0b4408981b51d3e214c136882281e70d2c1d186811c3e3b7c100830880cb0d2c030847108f2395403283df1c3e057c73e40658f56018625a84af096612c424c85470a9e166c1a5834908ae3b342c9847508e6394c76b8e7b05120694261842d09ba0184041804f07420bfc2e387451d9e0c1c18c816300ca24a449189210cca0f4476a87d10f9e18d47ec882f0b6a16ec221892711c214d41134065869239ec0b183a70dfe376c69b800500060cf4332889f128e24f407983d107e219343e987cf108e1eec0c3871906da007c032433d86921bfc6ed8e7b1a6e34cc76a86350b6a1b0c0bd833d0ad60ff44a3893d11620f343e78186867b22bc49d894502960fc439843198692232c45e86650ad63b5446485b50c690c1e1a48e7b1ca600140ae82430af23a7475982a104da107217fc3491db20d2c76684731dae11d47298d371a6612d425784b10932115c76986cd1282252449688a107e20bfc4678243121609a475942ff8692147407983cb0bae1f3c42087051efe13b41f4406186920d2c76685470a9e0a240d284dd1db239ec2398ed708ea) (ReplayFast.packedGroup 6 0x18402bc5c706923b4402b81dd03c6376c0e381c1009a0454767860300fe17a406d892f0b46257202bc3491db2032c2e3834b1d9a184c76881b7000a07643bb8801038e070476786030bd215d448c88e90cc6015c32d40cb86920cda03dc02f06920d2c02d8ecd08e611f409d8ed900c23b440db80cb1bb601ec1838ed280f706dc02d834900c23b4409d8ed9005e0d2c766847d08e6032c6ed8e7b0b2e0d240f182bb00f6040c70e877b00821f7c06e84c305fa3b52065c349009a04541d0859700fb39ec03e8ed280b700bc0db813b069612040338edf1dca016c74f8e7d00fb1cb40fd83c080b7071402d807d038e1c7a03ec34b027600bc2408ee500ce3b7c00283df1c3e01f40da825d0402025e5b18eb480fb0d2c017848107be387c1de8477090e032c08a804d00ce3b7c0308edd012e071c76d807d03ba1e72065c0610696016c017848708ee01542408edd036e032c74f834b1bba019c76f812f1c3e013c1ef81250aca16bc1af88130e3e028c2c081490cb504be0f1834b038a071c76d82a70e3d032e1a58ddd00ce3b7c1838edc80b70f4c1a58067005e120476f80611dba06dc0658ddd03c60d7c1b2832f06ea104c02d8eda819704ec01784870aa2120423b811507a6137c037402f81e204ec030834b0692032c76b8eff1dc6019c23d8ef7005e15441e9812f030601bc2618e8702fa0fdc71441839de20d2476b81b71bce078c1af8365065e0dd42098eeb00b717a4193889111d2016c11b8aff115d04be1a48ed702030f4c205835e805f04ec1a5834901963b5c771847b08e201847788eff06963b8c0ac83491dae019c77b802f0202379c08a806f077a0f7c71484a91d0d04061a48ed7036e078c5b985df0eee3a9c33881c5038e1c7c5a98eea805f07cc0fd82011d4e38a401781b4819706dc09d806106960d2422b80cb1db23bcc772806708e211ec77c8101037a01540ac84e1025e3aa40c181f3040206d4715802f809e0f7c0178746830704ec22b81b700c23bcc1a48ed906963b94238847b00ce04040ac805509c204bc7548ef9030637a45b987770ce207140e3871f16a63bb20c1c34902763b641a58ee508f611c403380f1009a04541cf83df1c560d0c1ee80fd1d1104be1a583491db2019c77c8d531aae001453a826304da07ec3b287670da61b5441a87790ede1f940eb8b730c9a07840ef8de9052e060c41281150bd61f3449785d3025e254a0dec3491db206dc1e9835f06923b641e9834b00ce3be4002836508160dd42098eed0bd227d44af893b1032173c3bc81d716e607741908de882030d2476c823f0201032e0788061019608fc1088221092a15142a485210a4e1a3c0fe804d0379088607880cb0422124c11f813b00c2153c2ab84b109661a3c1ae853d01e20d2474e826d0ace0d24768860f0d8a3b5414086ab1211084611f80610696019c080c513144d032e0db834b08ae04040658edf0d9a098c74f834b00c23b744af85e9038e3b6a102c5cd1205032e1e7813b020203c423d820501960e5c2698210819711ec078813b019615441e98211842205f6027817d10920d7a065c47b08e203c4110804f07be05f4017c39f06be08f4017811501950886078813b06860a8401688bb0812247a102c101079e11ec238813b0a1211141de83d30c5e0f740ac8055089e04ec0788343040a08843668319120612940e38852844303c41a180611dde3a0c71286ab02be058c11088cc88ab0e8c28282a1005a247c48e8687122d111628480f1027608461a183dd04220b341af43dd8462052410b82151b9e0a8448f890704d20faa108c3dd04221b34217c95f0b9a2502108ce8304223892204c6cd08123a0a1eec8f5110a240c45a86cd010e38921e7c101036e01841a484571da23b4c366826312be3a742f481c71d9d0cde15b8eb282030d2403080b51da203c42498597036e04ec22b8fb50a4e0f9424a8e1d0a9e12cc0808e9d0c56071c3628ed5066e3b3a080c0b514ea09b43b487370202057c73d43c18eca1de435243778f723f64222427b84f6230a19ec3490a590cde355866512c10c1e0f185de85b30b644ad89290ade236216cc2d911aa15ac46b42d98ae215b4493427b9196186c466421182be23044408089116904ee3ba8061042204ec30a84dd13390756243884482770d2c09d866f1dc504ee0d285990a12075431f834b05b239f41088599034a018470f827b1caa0d0c0af88cb096604ec55e81bc84f7075431f82d906960694108848908f204ec02a8ddd06be06943ba834b10920ddc1ba8db10e0e02ac44941d586960b6473e87751dc208442cc81a50cca3b6c28481d51c3e0c1c72a848908f209ec1af430780c203c40af83431186187c30d88b7142a233216cc34b0eea3b840d2806700c2084429383d306b2015425984771dc6160c1a58edf1dba18045b58eda842306941a5877500c215142a782d90c2a184424880f11dc63ad4084c54f02760d2c6ee8599024a387c0338edf1dba135c0f183e70eee3c2435984c51d3e04241de86bf1cfa13fc2838759050904261a58edd03c60f9c3bb871d04021e745aa8edb015604244ff41a5834a0cf417641a585da18543ba8061133a1374176418783f608420b4c00503c63de40ec406582fa032c564832d14850186032871100c103f60af88b4815b0ad475a406180c2)) (q (ReplayFast.packedGroup 6 0xf6c1c6838b0806004c03a82e502b63eac1a58e7d1c3e019c76f80bd00ae27c203ac6a105e6056c1d6863c80af0d2c172815b019a0eb426284bb0e8206044bc4041802600d402084bd06c1010603d801307160d2c7728faf00ae3b8c0208075026239f2020c041114501ee009838b006a153c1a58ee507b605741b082c51f5e015c771804100eb22ac45986411161015e4ac894b069625547d786411dc501061ef834b1c3e34fc69d80671dbe00d424c83db08060ef40098005000613a41b0820106f20dec04989f113fe1c8c2a9882b1dba17542e983b90a2217b46ee80c509a202ac4c540358696004c1c5838d07b6100c02a84ff003a0f7c70f8ee50a0a0a8c1a580671dbe1a7435086110c1a3ad47718109055a1c04532401d819e10d2009c34b0276004c00e806700ea015c1ed838b071e0e341ef8219006a01f47728e2b01e212042388eff00aa0fac28282690c5e113c77e8e891fae057c13d8a11117100d601a801d0696019c03a805707b60e2c1c683df00f60d6400980d300c21b3403f8ee308ee0754020810b0a0a030c34386ab12a63b842f481651db5030e475895d12ae172c346890110ba247203fc48108e2120c71480551cbe1414317844f1df601fc743407b82760d2c03d8ef91dbe3894078847100aa1414317844f1dea3a0c03fcfd70d56057c466405786960074033801301a604ec02b807b1df23b7c23d848108e2045477b8de310d20faa02bc0750696007400980d30276037c2f3805702023b943668ee308ee03ec419807f0185040600980df0b92172c47a80d3003a179c02b813b00c211ec238811510ba0a8448840df86960074033801301a6037c2e788e50fae24ea06fc0d3006a0e9c002858c80eb040400ec0130dc200d4069813b06960d246998ed91d9a007476986cd0d9e3b5c23e861308e6010403a83ed0806102c02b80fb01be1aac356807f1daa108c36b8ecf0bd2249c4a284a30e61015e474805711c901fe343807f12a5037e061895c80eb0d241a58ecd10662652020c40d0fae20cc02a88e70a0a1a1c475401d869200d4069802f074e001400e80750bce10342d4858d1066207c0f980410e0638744ee80dd83623a7203ac597106e0d2400e88330b2e04ec76c85dd10aa0e3c22a805480cb102c1bf401d805e0d2425884b3003a179c16c858b1d9d007609d803501a60e9c1a48ed90b52207c38181031cf5004e01a80d302760d2c1a488ed01f62594009895f081a08ec3eb868f00ce3b6476686ab0c563b52009c13b01a623b407d8965006a0d2c1a480131db23b343558ed5003a04b202fc04d0775007609d80d311da03ec4b280350692004c76c86ad0d560d2c766802f11b60e2c02f8423128224b44a483f30ade128c1b584970885004e0c680130276034c47680fb12ca00bc46d806106960d24340895900ea139c44b8401003a0d641c7892d043200842b7894906de128c1bb401d8d020d2c03383a5009a15340d888531205004e1a58067005e236c115813b01a623b407d89650dc600d40308349071a0e444a089590a1e0fcc00981b100ca240c7528ef91a920f24463801d03ee1abc3ec81b91049004e4ac80fb12ca06ec11788b3156a014406e891f0616084c009819081bb0b7c2738135039e09440a9403581a604ec030834b06923bcc7688edd00ce11ec24084711dde3bc408a86cd11da03ec3eb896512be00d41c6839112822564032868b10ba247a01ac06102763bcc1a583491da2019c7778edd09023bc436680d311da1f5c4af802f11b611ec2388115006a004406e892d06b207d44a0854d00c903761a4856f08560ff441c879f06dd00d6069834b00c20d24768806702763b742408ef31dde3bc436688ed005e236c23d8471022a37846da8035112e02ac0108e2303ea24b2069c1dd005e066a061c9650b9224fa03fc6870b9224e2032c5c90409016e2ce88e880af1724476402f80c20d2c017805700ce01ec03e807f00ca39542458ee30d9a030c70f8201120608c410a81c71db6182402d40c3805e015c1a5806700f601f40328e5509163b8c366848908f201fc03083df018604341af40c387be013c1a580670dee01544af81250bd23b6c1af8581018624d41cf859d09f62592061c34b0a0a0e4c4d289650d563b82032c02f00ae01fc03e834b00ce01ec238847b0902120c72f82110d9a257c2f48e5701860f7c1af879706ea013c0ac839f022a0192061cdf30402240c0a48aaf042901fe030834b1dba120c72c407d82760d2c77284831cc101ee1a58edf0906396a02dc5e912bd015e1a4834b1d9a00bc72980d10276018476880571f56376c0f1834906963b340688ed91cf60aec7d58ddb038a36bc0e089c71c3a030c055888710b2220a02bc349005e394c09d8ed9036e3a7402b807b00b639ea03dc34906963b3423a81f303f23874027870900820f941d580a280b70f040d3405786923a741a58ecd005e394c2428ed701a204ec76c8ed30d9a07ec48189c7042900be0db813b0692016c76c807b005e3a7403e8349077a0f9470e8e7b03f212a2017c02f00f60d241a5805b1d9a11cc309847d02763b6403080cb00ae3b4c2cb83e507aa18bc02a81590bf2037c3b685031bb6034c01682d080f700bc1a4834b00b63b34309807b0e1e3b4a03dc34900b601ec74e802f06963b34239847d0276) (ReplayFast.packedGroup 6 0x1494020888102be394c06881168083004c01a805f016202f41a48e1d0126007c0a680570a4a01f473d80331db23acc15c840b070212fc06180df0692097407b811b1ca5007e02f80b1069202f46d780350026024c0198ed91cf634dc699834b0082151c26c807b005a244448b8915121a221c1fa84c70042007c1a788d3113603c4354404180be02c405e83491c3a36bc009803515c601f402081151bb601d4055849d11110106020803515c6017c05880bd069238746d784c100ca030c00f8921010e22f2061c899010e2272058c40f0595010657180bd0692387402f80410596004c01a8093017a0d2470e8ae3008202ec24c805f1b5e00cc76c8e7b00fa01d437f80650162030c75982b9005a22ea061c34b0692059c043815f08d2248449e87f104c20dac2b4856b0bde24ea032c0bd069200d424c80750dfe3b440098e1d00fa153c04980331db239ec69b8d3306962224445888107e214540af8469069e1fc435687d5112a165403286c880eb004c01a80bd0692387403e805f1b5e024c0198ed91cf634dc69981f30696376c0558889111622041f8851502be11a41a787f1098e052c3ea830910fe16540bd80658b8e1552020c05f069202f46d78013006a39ec1a583ed081a103c1d9807d1bb602ac444888b1102010424e836b0a2a057c31687b680bf00d4009836300be102c03281f3006a004c0498033069239ec76c8ed300ea03842a78547096e12fc02b8eb301ca0ae437f80df0186097470e8ae30256394c0af80f71131038601a8013012600cc002834902b2260c03d8eb3001220347c1825d13523b5c1348e5280eb0d2401a8013012600cc76c8e7b1d660ae4016891480bf004c01a809300ea00441ad806506923b4c02f80bb00663b6473d8eb30572037c12e812b1ca609a43ed8ed681bf07cc002880c8177056402a84ff00ad017e04980350a8a151c26c80e100be260a03ac0650692004c01a835b1da6024c0198ed91cf634dc699801107da1524206840f049e0ec46ed8ed100ea037c29783c90fb205ac079849d124e222405d8083010e2b8c45e40f3929a223407980ba81bf0d2406f892506da1edc3e783cd01e7020c571807c81bf0d2428a833d07921ab40a587d30f7603ec49580db115101d61a58349126e248449d888b093a0db43db87c11efa05ac05d808315c623040b3815f08d1019600880350026024c019834900ca0d6c73d8ed901be0fb42a4840d07623b4407989371242127403a40f386960d24080810b093a13bc28a87b70f9e3df408440df8b8e00d4009809300660d246998d371cf63b640798ed10dbe04340ac80df00f600b42f58911122e245448684ef0996131c24e8a0a821b0d2c1a48547093201d408083f106da1edc3e78f7d02161454084c4c908d20424041815f0d9a2b8c467410b92a217244a6410986960d2428a8466820324b42e4892681f70fc4277407586960d244a08937124224ec36786cd0bd601d2079c0350026024c01983491db239ec69b8d3303e6038424c844d00ae3acc26182b901e61f843858ed681e703cc016890c81e70d241f8836d0f6e09847be80f312a2250c48a86cf06160b0c3fd82e505ce20a2079c34b0692145423484670d9a0c8a03ac07506d9038601a8013012600cc1a48ed91cf634dc69982a302b2142c03d802d121a244448b8915093a0fc41b684c7141501962e381f3006a004c0498033000a0d24205836301c23b441dc83b501ca015c10e807b1d6612dc027880d00ca085412e82f681cb024c20584d902b20e4c25f80cf05d503862cd85c70dbe004c01a809306c600cc1a480df00f600b448885c9123d037e01980d3854203160168918818713e426c83bb1e4e034415940bd806a004c1b14093869600d4009834906c63b3203fc5c9010e233a03ec88d126e021c462407b80f60ad415d8eca80f739dc15b8e8a80af10d421980090aca0e9201ac0570a560f8428580350716004c1a48ed306920d2c76680cf1f063b5c03d85590d9a3b6203dc34906963b34067843512b22544467807b116604c473d407b86960d2407280e1120a228414780f509420a0c39d846880af00d41c5801306960d24766807d054601ec02b407d869200d41a58ecd019e00d41a48ed106963b341c58403002615647c1843b086a3b6476b860f09fe3b5436280550d5612e44a789610c82259203dc349069625b202bc44d086900d61c5803500260f6c1b08393003900d601a83df07b60d2c033838b00260e9c1b08edf1c3e080403e89f100f60dec15180571db901ee1ed801306c201f44f8834b00ce3b7c1ef8e1f04020d9401a838b08060ef400280030cd627fc2ad807b0772377406280ab110a024444983530e3622440e6856d005101f61a5806707b6004c1c7838d07be387c01a838b0806087c05e89ff076e14146ee80c5015603cc44a8687112d01ee1a58edf08060e9c76e80571db6087c1bc89ff00f61bdc36f8383110a23c401088d080f70d2c76d83791dba3b7c24c854f0d0a0d2433c8ee10d8a1aac4ab894f1256257428683fd12ca0dac36680758f1a1eda02bc3bd0ad227542f486011042254c40d85a50d0e257a020c891111215ac449403587be0f6c1a58067071a0e3c1c58013006a010416a85f1057a156c3af8eed0866184c3078e891fae1352020c03506963b94020854f07be)))) (q (q (q (ReplayFast.packedGroup 6 0x1a943bd87df0eee19c415d80031da201941de803b01a20a3476b869f1da6165c01384c302b20bf423a886f1da9009e1a4805f1db239ec15d8003005a009a032c3bd0076017c1a483d507ae3b6473d8ed31c3a0aec4be82891dae057c1468e528077017c1a48ed9066e0d240018ed100be3b64012800503b61dec3ef803b09860bf42298ed48077000c02f802d000a00940ed87770ce20d247688ed9002623bc48b80270b2e3b4c01d89190ba2101c343806f02d2376a01dc013121e16842ce88df01722472013c917004a23bc1a48ed900260e743b686451bb6247c168868701b62472001c05f004a004c1a485931db239ec35282bb0eee19c401d806500fa23bc0018429091e0e742f385d9077a01d2001c34900be3b6400985931cf60aec03e890f00c2245401288ef00761a943bd87df0efa1d343bb87151a6e34cc2cd80050006033c226843b02b2130c1f682270472050c3498e1d0a4a145c27a82df05360ea472987cd0f8a097c3ad80e70f4e36bc0aa849d004d01f602f802c80eb174c769403b86923b640128e7b0d4a1dec15d8061005a3acc01d860f0866130c2e2403b86923b6415d80250d4a1dec79b8eb3048e244c76a8621123a033c01d843480cb01842a04029802600a4032859f0b4624ba032c013126616844ae40638572091a02dc8f31202167447e403587ae2602014c01311d6016c4714025804a171c0f98349005200d403181fb009e3a740d8823f00ca164c34789fb082a028a032c23f0a26004c11386070afa14f201ac029004a171c0f98013006a214c027873f07be1d542c9835f014600bc1a382410af6162201ac029004a171c0f981b1005e144c1b04029804a00a42e585cf127600d41ef80650be2034a01ac0250052172c1a583491d9a017c76c80cb018900a61a58349005200d42b280130e7e019430a8074805300a403285f100eb0a841f44065804a0d2c1008e1e80c700941a482011c3900a6009800506960d2402780650e7e089c1d18d371d9a0564261805f093239ec76c893512be0aec1fc8695123e217c43080290e9a1c0c03081450286040c4a8851909e60b6c031814080cb00940f9834b0692164c0328ecd1da207ec74e81b1005e16642c98025002601d449a895f128216842ce839711da259405c843280cb00941ef842e806b3b3402f8ed908fe39ea014c013126a0d2434d8ed10b3a2592012c34b069200947698edf0052136426980331c4a00d4463404181a23d6201ac349004a3b4c1a58edf005213642698033006a0f4c0ac84711c4a3a0c26e8ef9098607cc00281b1036a0d8412e82cd05763aec016841d010a221a01ac02503e6214c0d8802f06c500ce1ef8755032e05f2014c349004a3b4c00980291c4a013c20f4029804a07cc4638ebb14320d2c76f83491da606c40178ebb06c20d944e481b504ba06dc009800304921e2c38a8a6b144636dc1c480290ebe02ac2198de30aca1db2012c1f300260d2c1a4870900ce387401281f914d63a72012c03500ca0d2c03383491b5e004c7668e7b00be1c2470e81f3000a000c75982a100fa3a7401980d103621bac0db81b504ba09243c587910e2a1d3402084c3061a051408b8085023e0092020c34b00ce0d246d780130b2e3b3473d805f1db21c2470e876d073a00b46ed82e301560102019c3490696019c75980130b2e3b3473d805f0e123874729815f00660e7401683e11fae22ea019c3491c3a39ec729815f06963b3400284c308520b4c019841d118a3b5c12e80f70cba0aac44c407d8696019c1a480130e1207e470e40358026165c0f98065006a0e841ea83a30a460d2c03383491d9a017c1508e7b1db21c2470e802d03f23a740648041010a22ec0bf87eb05a500d61a4834b00ce3b346d780131cf6017c76c87091c3a00240268435086e376c016839901560104083803480cb004c1a4834b00ce1c2470e81f3005e07e406e405f8026069402bc1110012156201ac5650bc100ce002815f04d2107200fc34b069238747158067100a389471486cd1205004e00f80350026024c019805f00ae0a84016806480eb173c2e6895e80cb0d2445d88ef1222022c1b18e1c80af017c00f80350026024c0198057005a0a8406880f10692247c477891100ca173c4838311061a065c21d8ed30aca1792032c34b0692247c4778911122a173c3238515060216fc237405780be004c01a8093003e00cc1a582d31fae3eec7ca80570a8a152417a8329065a0c441508907123e245c4778911122a191c3bf8089123a221c06386c880bf007c01a804f0146013c00f8035081e029c041801f006a004c049803300ae03c40bb80bb093200b41a58349054223bc48889150a2a11a43f887d507a2173c48f4057869200b415088ef123e244448a83050b9e14541e887bf10f63e2c180863f0c82241c48d8311053e09fa00fc0350026024c0198349017a39ec76c801f009e015c04a8eb3057201d406f8915117603e400580d11ca5015e032801f009e020c01a8013012600cc1a480bd1db239ec69b8d3300be07cc0028eb300ea0ae448889150a2a0fd41e587cf01420574352877d0e9a051426184c700ae1c140a6849d121901d6019802c80cb00d4009809300660d2405e8ed91cf600b4020c2bb110d007e01a801301260d2405e8e7b00be3874058801f081605341c08057097e) (ReplayFast.packedGroup 6 0x1ca088c801012d043678f809682172db40394109812a0ffa083c70300e504167b189ef0b89040615080e48007000c4cb40fd80061bf207dc003083103e6001897a81ef000c3b140f580060b72079c00310f903b6001877281cf000c59240e580063c72070c003168d037e00186fa81bb000c2fb40db800614ca06ac003055d034e00186888197000c19d40c9800625fa063c003091903160018aca8187000c43340c18006086a05fc0030be902f600186f08177000c37740b980061bd2058c0030df102b600188088147000c78c40a18006158a04bc00310150256001880e8127000c24f408980063ce2043c0031e91021600187528107120c09080d1031101ce001807281033c7c4eb407f8006072a03ec00316ad01d60018b2c80df000c30e40678c2619fa030c00308ba21ca02fc44b00c9016e0018f3e80af08040018b5c8077120c068843480670da46ed402f84ca0adc7a281a88053000c7b8402780063cea012c42305d500861168116803f184c21c82191f05004e0018698800b14fc001c00500060bb2002c0130696019c00f875507be013c017839f06be148425880050246028c1898021004a015427e8243010206cc0944025803e1d5400183df06be013c09d86748043007c3aa813b009e0f7c1af80030cea007c1ef804f00261d5439f839f0986159409d8061000607a401040058026007c3aa804f07be0e7c261873f06be159409d80610006104c0f48005004300941a58ee51dba39f46ee8b7305761dec3ef82fd1dc2171475a4005803e013c00983df073e0d7c3aa84130962130c017813b00c20d2c0338003004a001405f80c11dbe3b9476e83891cfa18142c286a505761dec36887df1dc60bf433b8ee0803f000c1a5801f1dca019c010802f0052122c01382150696395470f80251cfa0d0c07e4027804e06ca014c02f08ae0d2c7728e1f1dbe009477186cd120608540d9825d02260c3c2eb8217108208d4119876f12be225c03f869e8043000c1a5801f1dca387c0338edf06c60ef41ed802100523b8c4be8e7c80530d841a58ee5004e06cc330865f0c16156c1374027804a00141a5825d012d00861a5801f00ce0854014401f82760d8c1ed83bd003e04ec1a5806700063b7c010834b1cfa387c69f8d3b1dbe00940098005004e059c01982ad03b61ddc38e86710122174c20082bf11ee23e424d803b11e500ce1a58e1f1cfa009c0b380f11a7e00940098005069200cc4898915121e076c24d877708d21c743f78157012100ce1a58a1c804f0d2c70f8025015a05b2010c34b1cfa387c69f8d3b004a004c0028fd71caa057c3ae88bf118a230c38e872309d6126c3bb882b03ae174c2ea83f90b42145c1a2401f8696019c0098599003e0e8414883d307b6079a00fc13b003e0e641b1401f809a004c09d85990d0a0d2c03380030d7e0f4c1ed81e709c2153c2808503003e08541b080270696101c02d8edc803f0094009834b11e6240447c88fb114a143426782df0fe6218c35d859b0b46016c51a88dc8007004c001801f0066008409d805680671d541ef804f08460e7a010c01f0696000c03380210a0200a42aa86c90d8e164c2234021804200a601282a106e50086001802100c20d8c010859300c2007c1a5800300ce004c1e9821506c21d7c013c18f00a500860108407004e00a4117801f00060d2c033821500b6085c187875f1f56063c0d98427038a19aa013c00307a60ef477980031c460d2c0338eef1d02007c012897d057605b43af8ef102be05644b887348043007c00980030696019c10a8363032e00bc21181b300de0974187854d042e08d40148ef31d023bbc72c8e230576035200fc01300060d2c03381050042130c26c84d30066009c2c98397032e017c03a801f042a0d8c1af802f08e206cc02a830f0822085c1178028803f0d2c00180670026041401084d309b200cc013859300ea130c1cb819700be3f5c01288f311ea22d448085a30b3a237447e8a35082a10444428087003d01d6012869b0cd2155415088ee804f004c01084d30006136401984c3020a0d2c0338025004e0e84026836300c2120c02f807500b619a42aa82f111e623742d088fc80b7009400980290a9a016a03ac0030042134c26c802706c611c44c8805480bf00947798e811cb20a6c711402780260414150802680770d2c2758fdc804f004c082802109b20d2c001806709a60f4c0ac803308e212640128013069600b448988ef121e245448f84eb15c6145c37088bb057a156c1b0818506a6246c25f80d30c82226c1fc80f508d500860098105000600941a482a1005a244c477890f004e1cfc1ce83a30eda0f6c004864515c6247c21a888702c61b8428f802f06b2234c4868021050d009e0098003020a0a84016890f004a23bc48983490aca164c03e843307be101c01783590bb6247c06988d3121a22ec370851f07f2128c2b7818510e1000e01d800300be00940098349004e3b647688e7b0d4a0aec3bd87df00ea159403e84c305fa3b542e28eb280fb10e4004839e80eb0094352877d0e9a0aec009800506920e741d084c3001201340a18ddb028e078c076824b050a3aca032c61304d617e2013c065077a00ec02f802500260d2476c8e7b0d4a1ddc38e8671004e394c3ae8e1d0e120f8c769869f1dae033c2fc402780be0d2476c80251cf6)) (q (ReplayFast.packedGroup 6 0x37473d41878126263207ec0fd075d0446088857683070994598417d801a0254329409b80860adc04d402983f200a20bbc19f033a077418140c9800a1c9201fc00d007d00c606480cd006105d62cb81d48103025c2328080806700cc6ef4123810a00f40ac40d181a2048a0b8c45f0f31050e06d8e7c825f044c042812b8092050a06fc0df003d0456095811481771d2c79b8f63057213343cc812f049100fe01f80ab017505be06d8dfc82d7036c6e540c984ee03220b4c4530c71015621e8054821f043c4e3416587d63afa087c20f0af20f942cb8b490a96043a0abc04902ad05864b7809682b7133415d80490da1056622f805b06823d8c112414d88ca1cac036414984b218ea033c46100cd051e266829a827f21e411f87328277080408d411d86be19d438f411984f2047408c829d0325046e01f811a81071194041413785721ac2091c48500b2048c292811c825f05340a24125856e020a091c4851f05046e00680ab16b602f208bc0430f2a0282080c1070201045615b81db02ca02c2086c2b70203010c23140f5808604ea074c073056e0c52070c0a11eca117c1a087570841017e2cb804d049e007c02f815881bf0564032c44d00c9035622f8448806b164c027803505460e82069c10d13ad032e1b4881c8193033409b848b04f205ba014c02913a204ba061c10703ad02fe0fc841a806304dc19282790062158204dc2650379024e3c9874280d701ac7b0408981be3952043c749014501fe2f385d080cf1b340c3405584d201f435180c2800b0014029c0cf138d01062c9850880770ad408d80888043092c03e4005816a001403f848301a215640338021007601046ff8e051c0e37e46fd8e010d9a099c07d8e0302e2130c15b80be808302d4002807f01a2019c01084830ab201047198e0d1c2a060c71a4041800a01fc068803b0042120c2ac80411c12386c0398703054900ee241829513920bec0ac805508a200ea020c00500fe03440338021090615647d58049010e0ae4044805b04ba1d2c79b8041048e057412581450986065c08088510076026c1c7875f063a0ca4196819f00a607c2043ce1102c238da03fc005016a024c03f866f010e381c6fc8dfb1bda146c7004087800a02d4712807f0c261204065866f005a02d40498215000a03747048df11c360a9415d81fb0eee2b445c78f0912d101fe0438005016a380404380051bf6021c04980051bf217cc03f4087800a024c05a80d5000a021c060c0b51c49021e002809301820ae40648df5010e37ba064c2b9024a146c70740c1800a024c0608df502c237ba060c005012617c42db4093800a17c404980c11bf6381470381231bd9030600280db1c25020e36682c8804b00940608eeb01923bc2012ceed01923bca002c0b50be2009407a80050c26020c074400581ea038401285f1069a045402380051cca0524039876b0e0619b2002c0b501a6001474781d11d21034e7388e7301a639b208ace411c8638ec42d8e38820321440b540f5808a03842f880b510a60402070c0250be2038401080b501d3390c71d81d11c7d03862f88025016a03840748021890627240cb831d0b5e063c1ed8389097e034401040e9808a39340dc8e5081c3033c2f88025016a038402282b5022e048473140e1890627240cb831d0b5e063c1c483db02ed009608a802481973eec18886608127184c24080b5031e26641b08659139216bc0b48388804b17c401280931d4e3afc0d18efe81270d3405a85f1004a214c0788281042a00b407082a106862e545be8647171d00962f880b50b5e009477b8e871b760a8402380cb0bfe08040af801513e50096078818f0b5e033c129817d1f5619f401283610cd63e640ad402581e2033c35a85f1054200b47d5800b05f6115c23881cd004a05d421282eb01d215440a3871f077a03d40af809315e62bdc321813e82eb02d42b38a0d0b260e6c1ca80550d8a03d44bb835f02be104c5798af715de2bc457489a315ce2bd44ba84ad0a221724272859d02e903d607a8e74804b134c01241cd853a3e5a070c21510a618fc0e781cd1cce03840a541df808e04820dcc2010371038613380e083ab184c2b341d180e61c0c23640d3832e0adc1de87c88127034c5628092827f00040af8649027d03566f88e191c2a035470441cf9d7e39d475d8e9304da080a0e6c96b02be2b3a07ace8501ea39fa0e5c00d1b6506f642681dd0bc506ee0fc82b7083506e615d80e4834f368c0068dca834b369c0068dd0833337040068d9c832337140068da0831b36a40068dd8831336f40068de8830b36ec0068de683070adc0434181833a07440cf40fd93a203f20bfc387033105f6307862b08a6095412d82c70e7105de25f8020800706d40d8825d036e000a0b6c60b0ca105ae16a819682d3151c2ad4053880a014a0b3c32b0ab903ce02380f282cb07cc79b854282c7119407a415b8a9e12dc175404b80963d820abc12b067d055622e845f1cbd054e3a686b0829b097435340bb8dda02ea0a5ce7b016a3a0a0a4ce77016a39e2009c0470025050e0218dbe8217078c0854141809e3d8209dc00d010904d606783348263033c3a8412f820e2772095c0950ef900161338004825309a403e4121856e0482092c2690111048e1348074824301d408dcac501c9045e10080e4822b033c0334113818e) (ReplayFast.packedGroup 6 0x1e618d809504ae267c10580090b5e036407681c100f204ac06280850137036c0d3409581620c6c04a899f041a082c0d6819f03ba07cc01c809b02e102560678417033e0bbc058831b038600e402285af019a03c4064875f02b603ba022c095008a06d204ac0a706360704139825901ed011605380cf082e02c418d85af01aa00e4066800903e606b402285c701f219bc08e86e91de605c40a38e80808b03940608047019a029c2d78f7503ba075c3bb877d0e3a025408f8db71d060054022411f816a02c2072c0a7016216bc01c80c5049a03946db8de31eea00340ab8e828183030405840f7833e029c30580b1063607042d7803904e60bc40a486370ebe195433540a7816202d40678417016216bc01c80c5019a002405380f71d06194c3a6866f023a3be471284cd026d03de18d81c1038600e406280db01ea372c35c81970e263a240e88dfc814f16bc05340d581aa00e477580390cde3bb406282b70072033c05880f70b5e105c06680091cfe047432984cd02a6388207bc02900723a8206ac0d500723bb405880cd018a00e400480b50b3200ac774814f1c420ef42d68e7e81ab031406780cd04d211844d380b1024a02d401c8e8c80ab03340678461018a01540bc40b18046064c062408b9b5e3b6405887e31bb5008e06a80230115035601c80c50b5e029c06a80db1cfd035606680cf08be034a053c0c501b6368a045c0cf1cce033422f8009169e03541a084c31d520ef43414039831e07840624023818a033413280f7035606a405081b703e60334067845f018a09940048f5f0e6e0d5418f863101fe0d941de815d0116047c01180a700723672062c0c51d6e00a40c78e92818b00a474981431d660c6c0db81cd02763ae406285e9012e0d94338835f077a0f7c4e58e12827716bc6d480090b261af4020814f1bb2384c1de813a82870334067834d00523a4c04b8f1f039216bc0b940cf819e06540a1802901ba129a0cac14300523a5a0a1c1431d69056e7cc84b506c103b60ca81b3062e06c2043c04100563a8c0438ea8819b0334076411d87be00ac08e40bf805202fa076c0ed1c7905160148e4481db0374723409b808e030a043ce93010e012426682b9028a057404d85b30ca5026e26682b901da05ec05a8ea502b63a9c305809b0eaa1dec236813882b702d4752815b03e62d3442941e18052073e06e8e66837b018c6fe41bb9cd2037474a41b99caa3b8c77081631db506863658068833307846f241978c2215720c6cec71d92039c76140e58e2603920abc1dd02ad061e0148e9483072d2c7cb404b809604e20c0c053027105ee74c80dd1cdd05de01e8f8e82e304bc7128e2301f23882064c66b158203220b6c6130a6104be2d787e3033204ba088c36906620ef44258110821305b46ce406984a601a408441038c520d7a031c5f100e61c0c3c980630316386a031ce1300e61e4c3818063049620f4081416d86d238820a8c5f100dd04f670180dd1c2d02c6021800d016104e670480dd1bf104b61b48e7e81bf1fac082833301be0ba2082c9ad0fd600dc13881048213037c0cd41058fd6267c0d940fd85321eba072c25513360292022c0450f0d02ce0e380b281c304f413a806881bf267c03489b4816702cc32b81ce817f037471c40bb9c163a940e88ea8811301342cb808881370ae404d40b982a216c2019c0331b35026e2668104805f0ad40174093948a3bda017c049021100a6014802f019e02fa014c02f019e271c0144089849e033c06f40298052065a037c4531eea261c09681bd0c1e2044177817b0fc619a2035c1390fd1019e035819e805f00bc75a80931dca0adc033804f1ec20222033ceb501263b940dd8e1e805f024c05d8f7504b60774017806b00ce3b0472382a11cea0e1408181fb0efa07347b281711d65019e7ba825b005e01ac037402f930e06dc7ba81dd04b6024c0d0802f1d8205dc709804f1ec2391c04d879b01c23afc53a806708c21dac75d81cd0b2e08a4759409b9bb2063402185df012a3aec3b486db14ea3afa017c987036e096c04981a1013601343cd81770172012c070802f04ce2a143b38f3705420922017ce5f005e3bfa070c25b130e3dd4305816d030102e60d08e2b056e106c42980b50b2e1b6c70e81871c51026e4c381b71eea077404980b9009e3d84150841b03f6039405a85970db6038404d40e59cb63be40c18de281c32a140c387671ca610c4533409b9cbe379c04d8efe817702ec75e80e51c8e024c039876b0e0606e402780fd1bb2010c3368ebb039a038475940fd938e3b041508e75099a1af40768eb881cb02ec06680bf938e06e205dc0bb00df01bc06e8e3c8177024c06689c7016e04ac150805b01ca07e471580bb1bf902e609580bf033238ac058c0b101720adc39440bf817e0adc6f4818901fa36f20c0c18105c20aa431941e9856e016c0398f370e06210a0f3c25703d6067a0bec17d1cf907860068db882731dc47cd40938126033c5228139007a1d440398703012e3c24014866d1c4906f606784530f79024e04981bd1d69076e0c68084839f161c30c80b2839b02d475d41bd837a00ac0e641bd839a024c0de41cd812606e20deceb30b32013c7b081591c8d06e60148e128257011c09540a5814a066a049c66f0125068e0aa8420812701cc04980dd1d0d065e06e8dfc8327))) (q (q (ReplayFast.packedGroup 6 0x5c0d6872f01c6067c0ee81f3001600f4061400182a20024000801b000a008c7658ec91d8e3b1476186650d5602b43ff86250c46092c21e801d00e212d40c1402382a2000400d8ebf0002028401280231b5a020472740259ebe00040028e491b560ac403640238012000405687ff014219940118d9f1c96394406986ab08ae021c31140239ebe0004002817300d9006e007801b085a1c3a00dc00f0b2e006c00780090671006e2d780230f0a006a011c00f04120834004819b05d21ae4607401b89b2003c0878ae30b5e002c01c8f53007a00040ed4017801e00242b28338801f005c011801b001e00a47494023831e005a00dc017031e0014013801b026a00a401180730e06027c000846d0095006e0148009000a3aac6e981e301e6060200bc017003600147594017802e17c400d8005004a3c0c71780470242009e0148eac804b006c0128009000a028c0e887791c5a043401c8dc2804b000400480051e0238c407981e3016e37aa00dc5f1005a014c013800900de00dc05180251efe384c09e8e231c56006c7144037806e00040048e131d720dc475b402584020f14012404f81ea3782016c0450052009c09c83c5040200240b08ea30bd23a82013c0271d76028c3bc80091dde00b471280211bc602a4741402d8142011c37382d71d05009e0148ea480371aac15b8064801321ac0028009004e027c014801b1d5d009e00480051d66005c0978047000a21ac004807b07f600244358005011500260048001005a009c0d0812e804f0024016886b009e1e6c12582a1004d013e00080370b5e21ac02880df009d014610083c500a2046c6f482ff1bcd01466dd88151b79013e6f180f51b6d00de0a080d0805b002401487e3002e000443580230272011c07480850496019c0d2400980523a4c435806f009e21ac02d80970fca19c40048aaf04ba05b40e38ebb1d7e05943258663036216140f9807e80133af40028eb702da3afc00481b7038a00da004ceb7009e3aec43580ad0ffa016c3f28ebd1d82001475f8165102a19943f680fb025e115c232825d1c8e00240d78f530b5e0ac401682a1013a0d4459f8572809f21ac002858f04fa1e942d78ebd1d7e36a405687fd01663adc15880810cca039c7238573036e04142f381ed02fd00266d48e4700160714004403782e6039a00fc3e714360762004c19b05d2067407081af006e0264004401b803607a2007c18f0052003c0df8a3103ba092c1428e668037011c0218049027200846e3401782820002007c029031e369c0078017004203d46e84017805202ea007c0291b4e3a94007813910a60f1408d81351ba1003e34280290179000600f818f002e013c0008021001e01540588e7f056a0f640448ee8802f005c0078613003e000402f816703ce094c4cf80a4802f005c00f804f000200842d781bd01ba3a0c00cc3c501461dbc1988db5078e36da00bc7e30001003e00780b1003e013c0008017003616bc010810908b5005e00080211c52003e00f85af022600043f1804f00020144058801708ca09a405c80971e3e2c141aa80ff00320a3c255800f0e7a049a00dc269038e067412582450f163c7c41f8082802f36ec00f804f0002008403b836506d2006400b801b1dd6071c02e853d0556259a03bc079003e013c000853903ba071c0108e290d6e01dc0498efe80f3007c062860f04aa01e405340c5800204d4000800506a23bc477d8eff056e035c355802d0d8a304204dc1c5156e29aa031c199030a116c0b181cb0065000600f80630002026c53581f3038a06cc12e80c1931e01ca05fc1210311026e031809b003d02e609480b0810709a40a6406382ee0fbc0274057807a002a01bc207041600da027c005032500d6021800d0229007e01480b1017202fc02b859301820adc7528083003e0754738401f856e020c2c983d90272013c753801f09b2134c031803480af02fc01c80b10172030415b80570086042c751405781820adc6ea8057008a04e2060c0bd0272399c4568ea4817f02c405f8175018221ac01140c190ee01d205fc597148a008c0ea80390162028c03a877904d2375c0868eb0817300140dd40b1828a02fc02280c5016202e40238da11cc2063c11181351cae115c0c880ca8163031402280bf000a1a1415b8df31b42011c05883511cae0da406081910fc6035c0378e590d8a3974355802d1821030602280c0818b001472940bf8b5e02fa05ec131004502e62f88df68027011c10080c7078a02f4009882d01721752060c1131be502c60e386b70229029e12d8168813f00140c340959d823af475c86ab0b4d021e21e801c8013002407e406b801201aa03ec0090231017e004805e803f002400f407980120b1a038c00901d50196366869080c700242ab806480ab018c6ff4023804639ca022c009138d00e60048faa8047037474d400b8012002a010cf270013031401480cf0012399c15a80b100423a9c06680f1016a19bc043802d0272214c10a86b5109d0086014800901aa031406780cd0a7605ec134807500aa18347544009819a03c4058804500f20be40da80cf082e16bc01c80c90aae0c6c18880090042027c40981c302b61d7c011819f00e203ba011c079036a097403e402180f206d412e80c50042067c0ee8023018a05bc02d80731e6e1c0c0c580f3029501f6125807d0189) (ReplayFast.packedGroup 5 0x15cc3318658801736746de8021021a366a004c00313a636a401c80f51bb1000e004818f1d723af40018e471d6e028c403800b039a00e42f48dd903c603cc04a802b1c25002e000805b1ec6025c5828f1f1d6a346c68f800508be0d0414981c91566275c21f844106ce143c3d480450f66384c73a815f0515000e0008eb71d6a00e46ec80a3012e1de478f8b7303e6016475f8003000a018422e825d13ae06bc0e28da88013063c00580390142003400280131bc2010c3ca80091b69004e00280a30ef2028401c805702d602a43ca80091b4500467738ddf015239fa006c0a30ef200c406d8e851d0e39fc00181f300222dcc740400b8002005400980b50b2e043c00680170016387a00bc00502b2005c091400b80e6031c0058017809a036c00481a6801b396472e800d0266398200ac0010026171c0c780b50b2e043c00281b902aa025c02d81791e3e20fc7b181a309c6005472b8e5919ae397472f8df30cca003421f8ab907860efc4ed4015800200140dc81590246013404d80628027028c3bc80db1d023a0c0228dfd04022dcc008c0391b9500360008e5508b238f2003c00f031e003c00d8045025e005c0028015002201a4194800708ae117422f801f001a05543378e4703a23982006c069065201140978017000a01f475f801d001a004a00fcef700fa396a003c00f00360044022812f002e001400f8ee90fc6275c6f187b5001a001c741401f801e006c022812f008e005c002859b04020f143d1835706fa1ec436e877901220f9c05780ab059e0794379883101a61f2a00ec7e31bcd0046129801d03da04140f7801101da01aa00ec58f008a04bc00b8005033e066c12581b700d2083400e801f001a00fc017812c803f163c08887e31bbd00760888eb68037003c2d78da9001e1f8c6cd80430076368a00bc00b020e010409787e3025602d42c985af031e007c09f81dd0b820e3c081401580021f8c6ee8017002a36c200bc0011d6a26c451f824b03ba0a1473e401580023ad4021817c801f00a40e78e92800b003c0028da501ea157c005400f801e00040028ecd1b5e3b440248045012e387403980a301421c743a788070ff203d46ed804d016e394c0af8015011e02341de81f304023b4c2cb85e113060e842f384c3074e074c2d4400f800a1f8c6d780f51bb50016014800480132ddc12e8a6b03e6002c01e80c0800b16bc0dd40018052000406e80048003000473340059d26000600086130e1e003a000c18f001e29142d78001000a003c0f38104800b05440078001020a0ba40db800908ae001400b82c11006063200bc00b007a02fc04240098036280c00e80010636)) (q (ReplayFast.packedGroup 3 0x21946ce81df1b790006000805b1e6e025c78f80a30ef203d400886db03163a1c73e812d1451004601c8de2801b02d43ba80391bc63bbc0868ef880170024001818f001600e408380108017002c01c8775001a0adc00b80150026001200ac001069a005408b81011b69005e022812b07f500566ee8de7006607fa006cde91de6078c07980451c55002e33789d3001600e400680131bd203d46de4013824201d4021825d01f23782006ceed1b6600d46ef400b800a19bc051877900160044776802103a23882005c9d30b8e00640058db51c460084027400b812e2004051877901423d7c4e9860b0bd2002c4eb836908ae) (ReplayFast.packedGroup 0 0xf000e063c00180090016028c3bc800d000a00044e98db7021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31085 : (runProg 6 (evenMask 217) (s31085,get4 s31085 0) p31085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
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
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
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
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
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
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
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
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h98 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s31085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1164 21),Z4995,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2050 48),Z5705,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2887,(R Z7078 u77 77),Z2887,Z2887⟩⟩,⟨⟨(R Z299 u66 66),Z3983,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1410 u89 89),Z5127,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2229,Z5938,Z2229,Z2229⟩,⟨Z3103,(R (R (R Z7448 u34 34) u77 77) u98 98),Z3103,Z3103⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4415,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z5272,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),(R Z6346 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,Z7790,Z3327,Z3327⟩⟩,⟨⟨Z775,Z4854,Z775,Z775⟩,⟨(R Z1866 u98 98),Z5524,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2674,Z6672,Z2674,Z2674⟩,Z3528⟩⟩,⟨⟨⟨Z160,Z3818,Z160,Z160⟩,⟨(R u32 Z1210 32),Z5018,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5738,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2965,(R (R Z7131 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z348 u67 67),(R Z4119 u127 127),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),Z5173,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6030,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3154 u127 127),(R (R Z7591 u34 34) u98 98),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4559,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1635 32),Z5336,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6496 u34 34) u89 89) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3386⟩,⟨⟨Z936,Z4925,Z936,Z936⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5547,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2750,(R (R Z6769 u34 34) u98 98),Z2750,Z2750⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3853,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),(R Z5053 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2142,(R Z5767 u127 127),Z2142,Z2142⟩,⟨Z3005,(R Z7305 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z382,Z4223,Z382,Z382⟩,⟨(R (R Z1514 u85 85) u89 89),Z5201,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6128 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3192,(R (R (R Z7696 u34 34) u89 89) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z640 u9 9),(R Z4647 u127 127),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1655 96),Z5374,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R (R Z6544 u34 34) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3436⟩,⟨⟨(R u82 Z1016 82),Z4942,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1987,(R Z5580 u127 127),Z1987,Z1987⟩,⟨(R Z2783 u114 114),(R (R Z6891 u34 34) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3660⟩⟩,⟨⟨⟨Z265,Z3872,Z265,Z265⟩,⟨Z1370,Z5070,Z1370,Z1370⟩,⟨Z2205,(R Z5836 u127 127),Z2205,Z2205⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z7361 u34 34) u98 98),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z498 74),Z4331,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1546 96),Z5253,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7751 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z736,Z4723,Z736,Z736⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5429,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),Z6584,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3467⟩,⟨⟨(R u21 Z1104 21),Z4971,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2017 101),Z5661,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z2836 u115 115),(R (R Z6996 u34 34) u98 98),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,Z5000,Z1181,Z1181⟩,⟨(R u112 Z2065 112),Z5710,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2892,(R Z7096 u89 89),Z2892,Z2892⟩⟩,⟨⟨Z310,Z4011,Z310,Z310⟩,⟨(R u32 Z1414 32),Z5139,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,Z5956,Z2233,Z2233⟩,⟨Z3109,(R (R (R Z7452 u34 34) u77 77) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z544,Z4507,Z544,Z544⟩,⟨(R u96 Z1599 96),(R Z5284 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R (R Z6412 u34 34) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4889,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1870 u98 98),Z5529,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6686,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3540⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3823,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1218 32),(R Z5028 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,Z5745,Z2115,Z2115⟩,⟨Z2978,(R (R Z7135 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z353,Z4151,Z353,Z353⟩,⟨(R u96 Z1457 96),Z5184,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6058 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3158,(R (R Z7596 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z593 74),Z4579,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1643 96),Z5344,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R Z6516 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4929,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1945 u34 34) u37 37),Z5557,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z6829 u34 34) u89 89) u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3618⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3857,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5058,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z5788 u127 127),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7347 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4239,Z404,Z404⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5212,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2307,Z6148,Z2307,Z2307⟩,⟨Z3208,(R Z7703 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z679,(R Z4671 u127 127),Z679,Z679⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5379,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2474 112),(R (R Z6553 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3445⟩,⟨⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R Z1998 u37 37),Z5584,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2795,(R (R Z6935 u77 77) u89 89),Z2795,Z2795⟩,Z3675⟩⟩,⟨⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1376,Z5077,Z1376,Z1376⟩,⟨Z2211,(R Z5859 u127 127),Z2211,Z2211⟩,⟨Z3060,(R Z7414 u77 77),Z3060,Z3060⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4355,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1556 96),Z5260,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6288,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7755 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z740,Z4751,Z740,Z740⟩,⟨Z1828,(R Z5463 u127 127),Z1828,Z1828⟩,⟨Z2628,Z6632,Z2628,Z2628⟩,Z3505⟩,⟨⟨(R u82 Z1134 82),Z4975,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2022,Z5669,Z2022,Z2022⟩,⟨Z2841,(R (R Z7000 u34 34) u98 98),Z2841,Z2841⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R Z1195 u85 85),Z5006,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2073 112),Z5715,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),Z7106,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z323 u3 3),Z4035,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1426 32),Z5144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,(R (R Z5990 u34 34) u98 98),Z2238,Z2238⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7488 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z554,Z4523,Z554,Z554⟩,⟨(R u96 Z1604 96),Z5303,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z6432,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3341⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4905,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z1905 101),Z5537,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 Z2712 113),Z6700,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3560⟩⟩,⟨⟨⟨Z187,Z3827,Z187,Z187⟩,⟨(R u96 Z1232 96),Z5032,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2128,Z5750,Z2128,Z2128⟩,⟨Z2988,Z7144,Z2988,Z2988⟩⟩,⟨⟨Z360,Z4179,Z360,Z360⟩,⟨(R u21 Z1477 21),(R Z5192 u127 127),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2273 112),Z6080,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,Z7625,Z3175,Z3175⟩⟩,⟨⟨Z622,Z4611,Z622,Z622⟩,⟨(R u96 Z1647 96),Z5356,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R Z6532 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3424⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4933,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1953 101),Z5569,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2768,(R (R Z6841 u34 34) u98 98),Z2768,Z2768⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,⟨(R (R Z1333 u10 10) u18 18),Z5062,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u74 Z2169 74),(R Z5816 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3028,(R Z7352 u89 89),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z447 65),Z4259,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1522 32),Z5224,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2319 u37 37),Z6164,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3226,(R (R Z7736 u34 34) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R Z694 u10 10),(R Z4691 u127 127),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1786 u51 51),Z5393,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2478 112),(R (R Z6564 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩,⟨⟨Z1040,(R Z4951 u127 127),Z1040,Z1040⟩,⟨(R Z2003 u37 37),(R Z5597 u127 127),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6961 u34 34) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3682⟩⟩,⟨⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2217,(R Z5865 u127 127),Z2217,Z2217⟩,⟨Z3075,(R Z7421 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z512,Z4383,Z512,Z512⟩,⟨(R u96 Z1560 96),Z5264,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6310 u34 34) u77 77) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R (R Z7761 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z744,(R Z4767 u127 127),Z744,Z744⟩,⟨Z1843,(R Z5502 u127 127),Z1843,Z1843⟩,⟨Z2648,Z6648,Z2648,Z2648⟩,Z3514⟩,⟨⟨(R Z1145 u85 85),Z4979,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2035 48),Z5684,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2862,(R Z7057 u89 89),Z2862,Z2862⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨Z156,Z3795,Z156,Z156⟩,⟨Z1199,Z5014,Z1199,Z1199⟩,⟨Z2084,Z5728,Z2084,Z2084⟩,⟨Z2946,(R Z7126 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z340,Z4055,Z340,Z340⟩,⟨(R u96 Z1440 96),Z5152,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z3138,(R Z7585 u89 89),Z3138,Z3138⟩⟩,⟨⟨(R Z562 u67 67),Z4539,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1628 32),(R Z5309 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z6448,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3378⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4921,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u101 Z1912 101),Z5543,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6712,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3831,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5036,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2134 u97 97),Z5759,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2996 u114 114),(R Z7294 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z377,Z4207,Z377,Z377⟩,⟨Z1485,Z5196,Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z6108,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R (R (R Z7692 u34 34) u89 89) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z633,Z4631,Z633,Z633⟩,⟨(R u96 Z1651 96),Z5363,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3430⟩,⟨⟨Z998,Z4938,Z998,Z998⟩,⟨(R u101 Z1960 101),Z5575,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2776,(R (R Z6845 u34 34) u98 98),Z2776,Z2776⟩,Z3653⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,⟨(R u82 Z1351 82),Z5066,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2193,(R Z5831 u127 127),Z2193,Z2193⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R Z7357 u34 34) u98 98),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4303,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1532 32),Z5237,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2332 101),(R (R Z6254 u34 34) u98 98),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3234,(R (R Z7740 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z716 74),(R Z4707 u127 127),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1796,Z5405,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R (R Z6568 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3456⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4967,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2009,(R Z5624 u127 127),Z2009,Z2009⟩,⟨Z2823,(R (R (R Z6982 u34 34) u89 89) u98 98),Z2823,Z2823⟩,Z3688⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3884,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨Z2224,(R Z5872 u127 127),Z2224,Z2224⟩,⟨Z3092,(R (R Z7440 u77 77) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z531,Z4399,Z531,Z531⟩,⟨(R u32 Z1575 32),Z5268,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R Z6332 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R (R Z7765 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z771 u77 77),Z4782,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1852,Z5518,Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),Z6660,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3521⟩,⟨⟨(R u21 Z1160 21),Z4991,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2044 48),Z5694,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2867,(R Z7069 u77 77),Z2867,Z2867⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1167,Z4996,Z1167,Z1167⟩,⟨(R u112 Z2058 112),(R Z5706 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2888,(R Z7079 u77 77),Z2888,Z2888⟩⟩,⟨⟨Z300,Z3991,Z300,Z300⟩,⟨Z1411,Z5133,Z1411,Z1411⟩,⟨Z2230,Z5942,Z2230,Z2230⟩,⟨Z3104,(R (R (R Z7449 u34 34) u77 77) u98 98),Z3104,Z3104⟩⟩,⟨⟨Z539,(R Z4419 u127 127),Z539,Z539⟩,⟨(R u32 Z1580 32),Z5274,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z6348 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z7793,Z3328,Z3328⟩⟩,⟨⟨Z777,(R Z4858 u127 127),Z777,Z777⟩,⟨(R Z1867 u98 98),Z5525,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6676,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3530⟩⟩,⟨⟨⟨Z161,Z3820,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5019,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,Z5741,Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7132 u34 34) u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4123,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1451 96),Z5178,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6032,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3155 u127 127),(R (R Z7592 u34 34) u98 98),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4563,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),Z5337,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),(R Z6500 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3388⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4926,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5548,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2754,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2754,Z2754⟩,Z3615⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3854,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1255,(R Z5055 u127 127),Z1255,Z1255⟩,⟨(R Z2157 u34 34),Z5771,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3006,(R Z7306 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z400,Z4227,Z400,Z400⟩,⟨(R (R Z1515 u77 77) u89 89),Z5203,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2295,(R (R Z6130 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3202,(R Z7699 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R Z643 u9 9),Z4651,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1656 96),Z5375,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R (R Z6548 u34 34) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437⟩,⟨⟨(R u82 Z1017 82),Z4943,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1995,Z5581,Z1995,Z1995⟩,⟨(R Z2785 u114 114),Z6892,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3671⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1373,Z5071,Z1373,Z1373⟩,⟨Z2208,(R Z5837 u127 127),Z2208,Z2208⟩,⟨Z3052,Z7394,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z501 74),Z4335,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1547 96),(R Z5257 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6276,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7752 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z737,(R Z4727 u127 127),Z737,Z737⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z5430 u127 127),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6588,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3500⟩,⟨⟨(R u21 Z1105 21),Z4972,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2018 101),(R Z5662 u127 127),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z2838 u115 115) u127 127),(R (R Z6997 u34 34) u98 98),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3767,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1191,(R Z5001 u127 127),Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z5711,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4019,Z320,Z320⟩,⟨(R u32 Z1419 32),Z5140,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨Z3115,(R Z7460 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z545,(R Z4511 u127 127),Z545,Z545⟩,⟨(R u96 Z1600 96),Z5287,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4900 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1899 101),Z5530,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2679 u115 115),Z6692,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3555⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,⟨(R u32 Z1219 32),Z5029,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2116,(R Z5746 u127 127),Z2116,Z2116⟩,⟨Z2982,(R (R Z7136 u34 34) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z354,Z4167,Z354,Z354⟩,⟨(R u96 Z1458 96),Z5185,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6060 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3163,Z7600,Z3163,Z3163⟩⟩,⟨⟨Z600,Z4583,Z600,Z600⟩,⟨(R u96 Z1644 96),Z5346,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R Z6520 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3395⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4930,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z5558 u127 127),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6833 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨Z2165,(R Z5801 u127 127),Z2165,Z2165⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7348 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4243,Z405,Z405⟩,⟨Z1519,Z5217,Z1519,Z1519⟩,⟨Z2311,Z6152,Z2311,Z2311⟩,⟨Z3210,(R Z7704 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z680,Z4675,Z680,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5380,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2475 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3446⟩,⟨⟨(R u82 Z1028 82),Z4947,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1999 u37 37),(R Z5585 u127 127),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2796,(R (R (R Z6936 u34 34) u77 77) u98 98),Z2796,Z2796⟩,Z3677⟩⟩,⟨⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1379,Z5078,Z1379,Z1379⟩,⟨Z2212,Z5860,Z2212,Z2212⟩,⟨Z3061,(R Z7416 u77 77),Z3061,Z3061⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4363,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1557 96),Z5261,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6290,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7757 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z741,Z4756,Z741,Z741⟩,⟨(R Z1839 u34 34),(R Z5480 u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2645,Z6636,Z2645,Z2645⟩,Z3506⟩,⟨⟨(R u82 Z1138 82),Z4976,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2028,(R Z5671 u127 127),Z2028,Z2028⟩,⟨Z2843,Z7008,Z2843,Z2843⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨Z152,Z3774,Z152,Z152⟩,⟨(R Z1196 u85 85),Z5007,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2074 112),(R Z5716 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7118 u34 34) u89 89) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z326 u3 3),Z4039,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1430 32),Z5145,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2239,(R (R Z5992 u34 34) u98 98),Z2239,Z2239⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7578 u34 34) u89 89) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨(R u96 Z1606 96),Z5304,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z6436,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4910,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z1906 101),Z5540,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R u113 (R u101 Z2713 101) 113),Z6704,(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3828,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5033,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2130 u97 97),(R Z5751 u127 127),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2991,Z7168,Z2991,Z2991⟩⟩,⟨⟨Z365,(R Z4187 u127 127),Z365,Z365⟩,⟨(R u21 Z1480 21),Z5193,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2274 112),Z6084,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,(R (R (R Z7688 u34 34) u89 89) u98 98),Z3176,Z3176⟩⟩,⟨⟨Z627,Z4615,Z627,Z627⟩,⟨(R u96 Z1648 96),Z5358,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R (R Z6533 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3425⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4934,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1954 101),Z5570,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2770,(R (R Z6842 u34 34) u98 98),Z2770,Z2770⟩,Z3649⟩⟩,⟨⟨⟨Z249,Z3863,Z249,Z249⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5063,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u74 Z2172 74),Z5825,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3029,(R (R Z7353 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u74 Z486 74),Z4271,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1523 32),Z5225,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2326 101),Z6244,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3228,(R (R Z7737 u34 34) u98 98),Z3228,Z3228⟩⟩,⟨⟨Z695,Z4695,Z695,Z695⟩,⟨(R (R Z1788 u3 3) u51 51),Z5394,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),(R (R Z6565 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨(R u21 Z1044 21),Z4952,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2004 101),Z5603,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6962,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3683⟩⟩,⟨⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨Z2218,Z5866,Z2218,Z2218⟩,⟨Z3077,(R Z7422 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z518,Z4387,Z518,Z518⟩,⟨(R u96 Z1561 96),Z5265,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6312 u34 34) u77 77) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R (R Z7762 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z747,Z4772,Z747,Z747⟩,⟨(R Z1844 u34 34),(R Z5505 u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6650,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3515⟩,⟨⟨Z1148,Z4981,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R Z5686 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2864,(R (R Z7058 u34 34) u98 98),Z2864,Z2864⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨Z157,Z3810,Z157,Z157⟩,⟨(R Z1200 u85 85),Z5015,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2105 u9 9),Z5730,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2958,(R Z7127 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z341,Z4079,Z341,Z341⟩,⟨(R u96 Z1444 96),Z5160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6018,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,(R Z7587 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z563 u67 67),Z4543,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1629 32),(R Z5312 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6493 u34 34) u89 89) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3382⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4922,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 Z1913 101),Z5544,(R u101 Z1913 101),(R u101 Z1913 101)⟩,⟨Z2734,(R (R Z6721 u34 34) u98 98),Z2734,Z2734⟩,Z3579⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3832,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z5042,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2135 u97 97),(R Z5760 u127 127),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2997 u114 114),(R (R Z7296 u77 77) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z378,Z4211,Z378,Z378⟩,⟨(R u21 Z1486 21),Z5197,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2281 112),(R Z6110 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,(R (R (R Z7693 u34 34) u89 89) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z634,Z4635,Z634,Z634⟩,⟨(R u96 Z1652 96),Z5365,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R (R Z6541 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3432⟩,⟨⟨(R Z1010 u18 18),Z4939,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1976 u98 98),(R Z5576 u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2780,(R (R Z6846 u34 34) u98 98),Z2780,Z2780⟩,Z3654⟩⟩,⟨⟨⟨Z262,Z3869,Z262,Z262⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5067,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2202,Z5832,Z2202,Z2202⟩,⟨(R (R Z3047 u115 115) u127 127),(R (R Z7358 u34 34) u98 98),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4311 u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1533 32),Z5242,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2335 101),(R (R Z6255 u34 34) u98 98),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3235,(R (R Z7748 u34 34) u98 98),Z3235,Z3235⟩⟩,⟨⟨(R Z721 u77 77),Z4711,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5414 u127 127),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),Z6576,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3458⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4968,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u101 Z2014 101),(R Z5649 u127 127),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2829,(R (R Z6992 u34 34) u98 98),Z2829,Z2829⟩,Z3699⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3885,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1407 u89 89),(R Z5114 u127 127),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2226,Z5879,Z2226,Z2226⟩,⟨Z3099,(R (R (R Z7444 u34 34) u77 77) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4403,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5269,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R Z6336 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R (R Z7766 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z772 u77 77),(R Z4812 u127 127),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1853,(R Z5520 u127 127),Z1853,Z1853⟩,⟨Z2671,Z6664,Z2671,Z2671⟩,Z3522⟩,⟨⟨(R u21 Z1161 21),Z4992,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2045 48),(R Z5697 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2869,(R (R Z7071 u77 77) u89 89),Z2869,Z2869⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1173,Z4997,Z1173,Z1173⟩,⟨(R u112 Z2061 112),(R Z5707 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,(R Z7080 u77 77),Z2890,Z2890⟩⟩,⟨⟨Z308,Z3995,Z308,Z308⟩,⟨(R Z1412 u89 89),(R Z5137 u127 127),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2231,Z5943,Z2231,Z2231⟩,⟨Z3105,(R (R (R Z7450 u34 34) u77 77) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z541,(R Z4467 u127 127),Z541,Z541⟩,⟨(R u32 Z1581 32),Z5275,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R Z6408 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3330⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4863,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1868 u98 98),Z5526,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6680,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3531⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3821,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1215 32),(R Z5020 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2112,Z5743,Z2112,Z2112⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7133 u34 34) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z351 u67 67),Z4135,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1452 96),Z5181,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6042 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3156,(R (R Z7593 u34 34) u98 98),Z3156,Z3156⟩⟩,⟨⟨Z590,Z4567,Z590,Z590⟩,⟨(R u32 Z1638 32),Z5340,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),(R Z6508 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3392⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4927,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5549,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6784 u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3855,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5056 u127 127),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5776,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3009,(R (R Z7322 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z401,Z4231,Z401,Z401⟩,⟨(R (R Z1516 u77 77) u85 85),Z5205,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2302,(R (R Z6132 u34 34) u98 98),Z2302,Z2302⟩,⟨Z3205,(R Z7700 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R Z644 u9 9),Z4659,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1657 96),Z5376,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R (R Z6550 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3439⟩,⟨⟨(R u82 Z1018 82),Z4944,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1996,Z5582,Z1996,Z1996⟩,⟨(R Z2786 u114 114),(R (R Z6922 u34 34) u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3672⟩⟩,⟨⟨⟨Z269,Z3874,Z269,Z269⟩,⟨Z1374,(R Z5072 u127 127),Z1374,Z1374⟩,⟨Z2209,(R Z5849 u127 127),Z2209,Z2209⟩,⟨Z3054,(R (R Z7412 u77 77) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z504 74),Z4339,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1548 96),Z5258,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6280,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7753 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,(R Z4731 u127 127),Z738,Z738⟩,⟨Z1818,(R Z5453 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩,⟨⟨(R Z1121 u18 18),Z4973,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u101 Z2019 101),Z5665,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R (R Z2839 u115 115) u127 127),(R (R Z6998 u34 34) u98 98),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,Z5002,Z1192,Z1192⟩,⟨(R u112 Z2070 112),Z5712,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z7103,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4027,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1420 32),Z5141,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z3121,(R Z7475 u77 77),Z3121,Z3121⟩⟩,⟨⟨Z548,Z4515,Z548,Z548⟩,⟨(R u96 Z1601 96),Z5293,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6424,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3337⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4903 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z1900 101),(R Z5531 u127 127),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R Z2680 u114 114),Z6696,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3557⟩⟩,⟨⟨⟨Z185,Z3825,Z185,Z185⟩,⟨(R u32 Z1221 32),Z5030,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z5748,Z2121,Z2121⟩,⟨Z2984,Z7140,Z2984,Z2984⟩⟩,⟨⟨Z357,Z4171,Z357,Z357⟩,⟨Z1466,(R Z5186 u127 127),Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,Z7601,Z3166,Z3166⟩⟩,⟨⟨Z616,(R Z4587 u127 127),Z616,Z616⟩,⟨(R u96 Z1645 96),Z5353,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R Z6524 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3397⟩,⟨⟨Z967,Z4931,Z967,Z967⟩,⟨(R Z1948 u37 37),Z5563,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2763,(R Z6836 u89 89),Z2763,Z2763⟩,Z3620⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3860,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5060,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u74 Z2166 74),(R Z5813 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7349 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4247,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1520 32),(R Z5221 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z6156,Z2314,Z2314⟩,⟨Z3222,(R (R Z7734 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R Z692 u10 10),Z4679,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1765,(R Z5381 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3447⟩,⟨⟨(R u82 Z1030 82),Z4949,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2000 u37 37),(R Z5586 u127 127),(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2797,(R Z6937 u77 77),Z2797,Z2797⟩,Z3679⟩⟩,⟨⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1380,Z5083,Z1380,Z1380⟩,⟨Z2214,(R Z5862 u127 127),Z2214,Z2214⟩,⟨Z3066,(R Z7419 u77 77),Z3066,Z3066⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4367 u127 127),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1558 96),Z5262,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6292,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7758 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z742,Z4757,Z742,Z742⟩,⟨(R Z1840 u34 34),(R Z5487 u127 127),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2646,Z6640,Z2646,Z2646⟩,Z3510⟩,⟨⟨(R u82 Z1139 82),Z4977,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2030,(R Z5679 u127 127),Z2030,Z2030⟩,⟨Z2846,(R Z7053 u77 77),Z2846,Z2846⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨Z153,Z3793,Z153,Z153⟩,⟨(R Z1197 u85 85),Z5012,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2076 112),Z5720,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R Z7124 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,⟨(R u32 Z1431 32),Z5146,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2240,Z6008,Z2240,Z2240⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7579 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4531,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1624 u127 127),Z5305,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2406 48),Z6440,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3352⟩,⟨⟨(R u82 Z920 82),Z4911,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1907 101),(R Z5541 u127 127),(R u101 Z1907 101),(R u101 Z1907 101)⟩,⟨(R u113 Z2718 113),Z6708,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3829,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5034,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u97 97),(R Z5752 u127 127),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2993 u114 114),Z7169,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z374,Z4199,Z374,Z374⟩,⟨(R u21 Z1483 21),Z5194,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z6090,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,(R (R (R Z7690 u34 34) u89 89) u98 98),Z3179,Z3179⟩⟩,⟨⟨Z628,(R Z4619 u127 127),Z628,Z628⟩,⟨(R u96 Z1649 96),Z5360,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3427⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4935,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1958 101),(R Z5571 u127 127),(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2774,(R (R Z6843 u34 34) u98 98),Z2774,Z2774⟩,Z3651⟩⟩,⟨⟨⟨Z258,Z3864,Z258,Z258⟩,⟨(R u82 Z1348 82),Z5064,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2183 u98 98),(R Z5827 u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3035,(R (R Z7355 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z488 74),Z4275,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1530 32),Z5230,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R Z6252 u89 89),Z2327,Z2327⟩,⟨Z3229,(R (R Z7738 u34 34) u98 98),Z3229,Z3229⟩⟩,⟨⟨(R Z697 u10 10),Z4699,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5397,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z6566 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4956,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 Z2006 101),Z5610,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6967,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3684⟩⟩,⟨⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1403,(R Z5101 u127 127),Z1403,Z1403⟩,⟨Z2219,(R Z5870 u127 127),Z2219,Z2219⟩,⟨Z3078,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),Z3078,Z3078⟩⟩,⟨⟨Z519,Z4391,Z519,Z519⟩,⟨Z1572,Z5266,Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R Z6316 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R (R Z7763 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z749,Z4773,Z749,Z749⟩,⟨Z1850,(R Z5508 u127 127),Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),Z6652,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3517⟩,⟨⟨(R u21 Z1149 21),Z4983,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2039 48),Z5689,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,Z7066,Z2865,Z2865⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R u32 Z1203 32),Z5016,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5731 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2959,(R (R Z7128 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z346,Z4091,Z346,Z346⟩,⟨(R u96 Z1445 96),(R Z5164 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6022,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3152 u127 127),(R (R Z7588 u34 34) u98 98),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z564 u67 67),Z4547,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1632 32),Z5327,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3384⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4923,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5545,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2748,(R (R Z6738 u34 34) u98 98),Z2748,Z2748⟩,Z3589⟩⟩,⟨⟨⟨Z194,Z3842,Z194,Z194⟩,⟨(R u96 Z1244 96),Z5044,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨(R Z2998 u114 114),(R (R (R Z7297 u34 34) u77 77) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z379,Z4215,Z379,Z379⟩,⟨Z1489,Z5198,Z1489,Z1489⟩,⟨(R u112 Z2285 112),(R Z6112 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R (R (R Z7694 u34 34) u89 89) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z638,Z4639,Z638,Z638⟩,⟨(R u96 Z1653 96),Z5368,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R (R Z6542 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3433⟩,⟨⟨Z1014,Z4940,Z1014,Z1014⟩,⟨Z1977,Z5578,Z1977,Z1977⟩,⟨(R Z2781 u114 114),(R (R Z6847 u34 34) u98 98),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3656⟩⟩,⟨⟨⟨Z263,Z3870,Z263,Z263⟩,⟨Z1360,Z5068,Z1360,Z1360⟩,⟨Z2203,Z5833,Z2203,Z2203⟩,⟨(R Z3049 u115 115),(R (R Z7359 u34 34) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z495 74),Z4315,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1534 32),Z5247,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2338 101),Z6260,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3236,(R (R Z7749 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z724,Z4715,Z724,Z724⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5417 u127 127),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),Z6580,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3462⟩,⟨⟨Z1095,Z4969,Z1095,Z1095⟩,⟨(R u101 Z2015 101),Z5653,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R (R Z2834 u115 115) u127 127),(R (R Z6994 u34 34) u98 98),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,Z3701⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3886,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1408 u89 89),Z5116,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2227,Z5930,Z2227,Z2227⟩,⟨Z3100,(R (R (R Z7446 u34 34) u77 77) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4407,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5270,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R Z6340 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,(R (R Z7767 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u77 77),(R Z4825 u127 127),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨Z2672,Z6668,Z2672,Z2672⟩,Z3524⟩,⟨⟨(R u21 Z1162 21),Z4993,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2047 48),Z5700,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2870,(R (R (R Z7072 u34 34) u77 77) u98 98),Z2870,Z2870⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3764,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1180,Z4999,Z1180,Z1180⟩,⟨(R u112 Z2064 112),Z5709,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,(R Z7081 u77 77),Z2891,Z2891⟩⟩,⟨⟨Z309,Z4007,Z309,Z309⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2232,Z5951,Z2232,Z2232⟩,⟨Z3108,(R (R (R Z7451 u34 34) u77 77) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z542,Z4471,Z542,Z542⟩,⟨(R u32 Z1582 32),Z5280,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3331⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4875 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1869,Z5528,Z1869,Z1869⟩,⟨(R (R Z2677 u114 114) u115 115),Z6684,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3533⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3822,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1216 32),Z5021,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2113,Z5744,Z2113,Z2113⟩,⟨Z2976,(R (R Z7134 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z352 u67 67),Z4147,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1456 96),Z5183,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R Z6044 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3157 u127 127),(R (R Z7595 u34 34) u98 98),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4575,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1642 32),Z5342,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R Z6512 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4928,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z5550 u127 127),Z1924,Z1924⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6808 u34 34) u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3856,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5057,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u10 10),(R Z5785 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3018,(R (R (R Z7343 u34 34) u89 89) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z403,Z4235,Z403,Z403⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5211,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2305,Z6136,Z2305,Z2305⟩,⟨Z3207,(R Z7702 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z671,Z4663,Z671,Z671⟩,⟨(R u96 Z1658 96),Z5377,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R (R Z6552 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3443⟩,⟨⟨(R u82 Z1019 82),Z4945,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1997,(R Z5583 u127 127),Z1997,Z1997⟩,⟨Z2787,(R Z6933 u77 77),Z2787,Z2787⟩,Z3674⟩⟩,⟨⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1375,Z5074,Z1375,Z1375⟩,⟨Z2210,Z5857,Z2210,Z2210⟩,⟨Z3055,(R (R (R Z7413 u34 34) u77 77) u98 98),Z3055,Z3055⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4351,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1549 96),Z5259,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z6284,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7754 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z4735,Z739,Z739⟩,⟨Z1824,Z5459,Z1824,Z1824⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6596,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3503⟩,⟨⟨(R u82 Z1133 82),Z4974,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2020,Z5666,Z2020,Z2020⟩,⟨Z2840,(R (R Z6999 u34 34) u98 98),Z2840,Z2840⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u34 34),Z3771,(R (R (R Z61 u10 10) u18 18) u34 34),(R (R (R Z61 u10 10) u18 18) u34 34)⟩,⟨Z1193,Z5004,Z1193,Z1193⟩,⟨(R u112 Z2071 112),Z5714,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),Z7105,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z322 u3 3),Z4031,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1425 32),Z5143,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,(R Z5988 u89 89),Z2237,Z2237⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7484 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z550,Z4519,Z550,Z550⟩,⟨(R u96 Z1603 96),Z5298,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6428,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3339⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4904,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z1901 101),Z5536,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u113 Z2708 113),Z6698,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3559⟩⟩,⟨⟨⟨Z186,Z3826,Z186,Z186⟩,⟨(R u96 Z1229 96),Z5031,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2125,(R Z5749 u127 127),Z2125,Z2125⟩,⟨Z2985,Z7141,Z2985,Z2985⟩⟩,⟨⟨Z359,Z4175,Z359,Z359⟩,⟨Z1476,(R Z5189 u127 127),Z1476,Z1476⟩,⟨(R u112 Z2269 112),(R (R Z6064 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,Z7604,Z3167,Z3167⟩⟩,⟨⟨Z621,Z4607,Z621,Z621⟩,⟨(R u96 Z1646 96),Z5355,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6528 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3399⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4932,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1950 u34 34),Z5564,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2764,(R (R Z6839 u34 34) u98 98),Z2764,Z2764⟩,Z3644⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3861,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1330 u10 10),Z5061,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2168,(R Z5815 u127 127),Z2168,Z2168⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7350 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4251 u127 127),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1521 32),Z5223,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2316 u37 37),Z6160,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3225,(R (R Z7735 u34 34) u98 98),Z3225,Z3225⟩⟩,⟨⟨(R Z693 u10 10),Z4687,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1770,(R Z5389 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2477 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3449⟩,⟨⟨(R u82 Z1031 82),Z4950,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2002,Z5588,Z2002,Z2002⟩,⟨Z2807,(R Z6960 u89 89),Z2807,Z2807⟩,Z3680⟩⟩,⟨⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1385,Z5091,Z1385,Z1385⟩,⟨Z2215,Z5864,Z2215,Z2215⟩,⟨Z3067,(R Z7420 u77 77),Z3067,Z3067⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4379,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1559 96),Z5263,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R (R Z7759 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z743,Z4763,Z743,Z743⟩,⟨(R Z1841 u34 34),Z5501,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨Z2647,Z6644,Z2647,Z2647⟩,Z3512⟩,⟨⟨(R u82 Z1140 82),(R Z4978 u127 127),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u48 Z2032 48),Z5681,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2852,Z7055,Z2852,Z2852⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨Z154,Z3794,Z154,Z154⟩,⟨(R Z1198 u85 85),Z5013,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨(R Z2942 u89 89),(R Z7125 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z336,(R Z4047 u127 127),Z336,Z336⟩,⟨(R u32 Z1432 32),(R Z5147 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2241,Z6012,Z2241,Z2241⟩,⟨Z3137,(R Z7581 u89 89),Z3137,Z3137⟩⟩,⟨⟨(R Z560 u67 67),Z4535,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1627 32),(R Z5306 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),Z6444,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3375⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4916,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u101 Z1911 101),Z5542,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R u113 (R u101 Z2719 101) 113),Z6710,(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3830,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),(R Z5035 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2133 u97 97),Z5757,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2994 u114 114),Z7172,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z375,Z4203,Z375,Z375⟩,⟨(R u21 Z1484 21),Z5195,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),Z6098,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,(R (R (R Z7691 u34 34) u89 89) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z632,Z4627,Z632,Z632⟩,⟨(R u96 Z1650 96),(R Z5362 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),(R (R Z6535 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3428⟩,⟨⟨Z989,(R Z4936 u127 127),Z989,Z989⟩,⟨(R u101 Z1959 101),Z5574,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2775,(R (R Z6844 u34 34) u98 98),Z2775,Z2775⟩,Z3652⟩⟩,⟨⟨⟨Z260,Z3866,Z260,Z260⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5065,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2189,Z5830,Z2189,Z2189⟩,⟨Z3041,(R (R Z7356 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z489 74),Z4299,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1531 32),Z5236,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2329 101),(R (R Z6253 u34 34) u98 98),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3233,(R (R Z7739 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u74 Z715 74),Z4703,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5403,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z6567 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4966,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u101 Z2007 101),Z5611,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2817,Z6969,Z2817,Z2817⟩,Z3686⟩⟩,⟨⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1404,Z5104,Z1404,Z1404⟩,⟨Z2223,(R Z5871 u127 127),Z2223,Z2223⟩,⟨Z3080,(R (R Z7435 u77 77) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z522,Z4395,Z522,Z522⟩,⟨(R u32 Z1573 32),(R Z5267 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z6328 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,(R (R Z7764 u34 34) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z768,Z4779,Z768,Z768⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),Z6656,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3519⟩,⟨⟨(R u21 Z1159 21),Z4985,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2041 48),(R Z5692 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2866,Z7067,Z2866,Z2866⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨Z159,Z3817,Z159,Z159⟩,⟨(R u32 Z1209 32),Z5017,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5733,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2962,(R (R Z7130 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨(R Z347 u67 67),Z4111,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z5167,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6026,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3153 u127 127),(R (R Z7590 u34 34) u98 98),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z565,(R Z4551 u127 127),Z565,Z565⟩,⟨(R u32 Z1633 32),Z5330,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z6495 u34 34) u89 89) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3385⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4924,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5546,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2749,(R Z6768 u89 89),Z2749,Z2749⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),(R Z5046 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2139,Z5765,Z2139,Z2139⟩,⟨Z2999,(R Z7303 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z380,Z4219,Z380,Z380⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5199,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z6120,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,(R (R (R Z7695 u34 34) u89 89) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R Z639 u9 9),Z4643,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1654 96),Z5373,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),(R (R Z6543 u34 34) u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3434⟩,⟨⟨(R Z1015 u18 18),Z4941,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1984,Z5579,Z1984,Z1984⟩,⟨(R Z2782 u114 114),(R Z6886 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3658⟩⟩,⟨⟨⟨Z264,Z3871,Z264,Z264⟩,⟨Z1363,Z5069,Z1363,Z1363⟩,⟨Z2204,(R Z5834 u127 127),Z2204,Z2204⟩,⟨(R (R Z3050 u115 115) u127 127),(R (R Z7360 u34 34) u98 98),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z497 74),Z4327,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1535 32),Z5249,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u77 77),Z6268,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3264,(R (R Z7750 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z735,(R Z4719 u127 127),Z735,Z735⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5427,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2485 112),Z6582,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3465⟩,⟨⟨(R u21 Z1099 21),Z4970,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2016 101),Z5658,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R (R Z2835 u115 115) u127 127),(R (R Z6995 u34 34) u98 98),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,Z3703⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3979,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1409 u89 89),Z5122,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2228,Z5934,Z2228,Z2228⟩,⟨Z3101,(R (R (R Z7447 u34 34) u77 77) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4411,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z5271,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),(R Z6344 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R (R Z7768 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z774 u77 77),(R Z4848 u127 127),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1865 u98 98),Z5522,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2673,Z6670,Z2673,Z2673⟩,Z3525⟩,⟨⟨(R u21 Z1163 21),Z4994,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2048 48),(R Z5704 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2876,(R Z7076 u77 77),Z2876,Z2876⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31085 ok31085)
