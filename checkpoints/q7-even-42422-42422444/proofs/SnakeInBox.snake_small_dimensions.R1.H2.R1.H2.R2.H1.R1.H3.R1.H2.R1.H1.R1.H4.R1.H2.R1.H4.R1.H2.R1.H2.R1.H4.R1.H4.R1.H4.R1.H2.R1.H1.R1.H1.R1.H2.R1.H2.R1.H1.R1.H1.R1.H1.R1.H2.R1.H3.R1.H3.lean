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
private def s30300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1071961176731410574) (lf 7895981169550786134046) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 1107960283043086344) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 1044926379994791974) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 918828892453707914) (lf 1135001672419401772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416524441) (lf 7600959370658021179432) (lf 12416524441) (lf 12416524441)) (node (lf 9076770979996205891734) (lf 9076545758776975998988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054572732) (lf 1062958376864809030) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 118209782210711) (lf 9297933711458680799248) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 1098966828892192776) (lf 466993) (lf 466993)) (node (lf 1827035) (lf 1125977980355887118) (lf 1827035) (lf 1827035)) (lf 3195163)) (node (node (lf 12148121769) (lf 9150485864056349065240) (lf 12148121769) (lf 12148121769)) (node (lf 14698537099) (lf 108864805060641) (lf 14698537099) (lf 14698537099)) (node (lf 132507057873101) (lf 9076689879462610255894) (lf 132507057873101) (lf 132507057873101)) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 783705504496336912) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 7896026205547059920926) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954113170) (lf 8560235080896750436360) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775308983) (lf 8781541983078813581350) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 927837191354318991) (lf 963872580610580538) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 9150422825756193669166) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 1107993269868871692) (lf 16711885013) (lf 16711885013)) (node (lf 135255903944894) (lf 1108015263859523692) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 50029725442059) (lf 6198817661073102192664) (lf 50029725442059) (lf 50029725442059)) (node (lf 117111747322053) (lf 725162012908371982) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 8781596013080202592270) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309863)) (node (node (lf 12215238823) (lf 8043492070646436053020) (lf 12215238823) (lf 12215238823)) (node (lf 13758931085) (lf 1108015261510713452) (lf 13758931085) (lf 13758931085)) (node (lf 201218144985134) (lf 9076870023447705403414) (lf 201218144985134) (lf 201218144985134)) (lf 3391835))) (node (node (node (lf 1812045835) (lf 774704902311346204) (lf 1812045835) (lf 1812045835)) (node (lf 65424767508503) (lf 7896107270340352737310) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804037) (lf 8559928838321111941132) (lf 14832804037) (lf 14832804037)) (node (lf 1121531563521802424) (lf 108864805060658) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7674638256168252850316) (lf 1135024762163740739) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107373) (lf 8043681236124437119030) (lf 12685107373) (lf 12685107373)) (node (lf 16846119123) (lf 9224434963340837355532) (lf 16846119123) (lf 16846119123)) (node (lf 3391749) (lf 9224416980828165046342) (lf 3391749) (lf 3391749))) (node (node (lf 85837127663781805736280076) (lf 6641584554839210524696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874311) (lf 1044923634303172630) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1098960780235325462) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 8560118009301034123400) (lf 6863008536317934354460) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929432590) (lf 9076437670186895654920) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991998988336) (lf 127550328553498) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3178857))) (node (node (node (lf 24740957888517) (lf 963857187447791646) (lf 24740957888517) (lf 24740957888517)) (node (lf 1107989974220062870) (lf 9298275992726942973982) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 747674506507796492) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 1062964968028782642) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558702772370) (lf 6420178585559972954128) (lf 116558702772370) (lf 116558702772370)) (node (lf 12819325111) (lf 8855365006862502707272) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1044913185855062030) (lf 14832853149) (lf 14832853149)) (lf 3260687)) (node (node (lf 105014031999119) (lf 7527055291976643887128) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 134151224066074) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621220008) (lf 1098960780235522070) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3547567)) (node (node (lf 3288719375) (lf 8043744272225569259548) (lf 3288719375) (lf 3288719375)) (node (lf 5436465225) (lf 945830694041632776) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 1071965570347876378) (lf 16846315731) (lf 16846315731)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3342715) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 7600842271570151194654) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046594) (lf 1062957273326649352) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135041812513849524) (lf 1107976775717503014) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 43432789811215) (lf 927837185984978990) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064487963) (lf 9150485872852442087464) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401685) (lf 945832893065084940) (lf 5973401685) (lf 5973401685)) (node (lf 16846348511) (lf 1126008771648110662) (lf 16846348511) (lf 16846348511))) (node (node (lf 963870386419859607) (lf 7896044212248988041232) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 725162012774154252) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1062957273729302542) (lf 14967038111) (lf 14967038111)) (lf 3326235)) (node (node (lf 1474728) (lf 8043744270026546003992) (lf 1474728) (lf 1474728)) (node (lf 128657491853450) (lf 115461875572818) (lf 128657491853450) (lf 128657491853450)) (node (lf 130307900154029) (lf 8781596017478249103382) (lf 130307900154029) (lf 130307900154029)) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 927820693310562320) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 168229171806259) (lf 7379535385880762466334) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544308438262711230546) (lf 9076842994153359736840) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028513516011702) (lf 9076743931454231822374) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 44531361898509) (lf 927851479636181059) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548349) (lf 7896107279136445759534) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 8707754992490189996044) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 1108019661906034804) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 6715326495137909162008) (lf 50031738740763) (lf 50031738740763)) (node (lf 14228750533) (lf 891801246435426318) (lf 14228750533) (lf 14228750533)) (node (lf 1826977) (lf 9224416950041839468558) (lf 1826977) (lf 1826977)) (lf 3506473)) (node (node (lf 10920940896786848227336) (lf 6420223628153316507676) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 130306155323589) (lf 7305541231908302716936) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 91262820859930) (lf 16175194319) (lf 16175194319)) (lf 3408225))) (node (node (node (lf 221195) (lf 918820090991370268) (lf 221195) (lf 221195)) (node (lf 65425170161687) (lf 8043699237328807100446) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426915254355) (lf 675616911664529420) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727731871803) (lf 130855037943858) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1728659) (lf 1135043453861691459) (lf 1728659) (lf 1728659)) (node (lf 12685058205) (lf 7896107285733515526202) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 675618012786769934) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 9224434995226674561094) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224588) (lf 7600815246673852039192) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 99135754527527676485877768) (lf 1107974029086474262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098120) (lf 882796796496363542) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309875)) (node (node (lf 163831125213194) (lf 7527109337371195686940) (lf 163831125213194) (lf 163831125213194)) (node (lf 14027448463) (lf 882787999463686152) (lf 14027448463) (lf 14027448463)) (node (lf 132507192107217) (lf 135247849472026) (lf 132507192107217) (lf 132507192107217)) (lf 3178861))) (node (node (node (lf 81000834017453136196747268) (lf 1134993975838007326) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825639449) (lf 7379508369780556333096) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 945832893064888332) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732019293) (lf 1126015363751493682) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 7526983229984559317008) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 88520216551438) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1125977980355690510) (lf 16980353229) (lf 16980353229)) (lf 3457297)) (node (node (lf 999903581619609750) (lf 8043564126041450856472) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128107668906121) (lf 107763280912422) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 945863683954327574) (lf 16846282987) (lf 16846282987)) (lf 3293511)) (node (node (lf 7449468943) (lf 6346436652957855711262) (lf 7449468943) (lf 7449468943)) (node (lf 5436448785) (lf 7748380183268449107976) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 1062964968028782618) (lf 68727597867061) (lf 68727597867061)) (lf 3277173)))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 9297942726354516951070) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 1126007668109950984) (lf 118211795902611) (lf 118211795902611)) (node (lf 205616728432726) (lf 1044942876830400550) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 9961593097067841052682) (lf 1080959575597277230) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8254906427) (lf 9150548923247225389096) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 1098955282677383180) (lf 5973385241) (lf 5973385241)) (node (lf 16846151871) (lf 1098993770953605202) (lf 16846151871) (lf 16846151871))) (node (node (lf 10330573028833030774806) (lf 6198808653873847435288) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548465) (lf 88520081686540) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1126007668512604174) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 1324087980348211239) (lf 6641539521041959993372) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1495245659191222284) (lf 137452108128378) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104127393965) (lf 8781695096670051434518) (lf 139104127393965) (lf 139104127393965)) (lf 3424597))) (node (node (node (lf 92369178460297) (lf 1116971880478695440) (lf 92369178460297) (lf 92369178460297)) (node (lf 1387172460931514421) (lf 7896044219945569435678) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14564368595) (lf 9076897037348888281096) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393785) (lf 9076843010646034153510) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44533509398537) (lf 1135017065582231619) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107771) (lf 8043618184630142189620) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 9224263826554996965388) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227907) (lf 8707809067571555745862) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426366930954) (lf 7600770210677578252312) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1468220762355195970) (lf 1107974028549603342) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1777873) (lf 9003083042754686468110) (lf 1777873) (lf 1777873)) (lf 3260715)) (node (node (lf 15637749927) (lf 6862963500321660567580) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 639585915622244360) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 1062940778772611098) (lf 16040943791) (lf 16040943791)) (lf 3514795))) (node (node (node (lf 1155085) (lf 774706001822973982) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 9298086841542593069086) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 7305586270103599759372) (lf 47834326425623) (lf 47834326425623)) (node (lf 207815952777274) (lf 945864778902454322) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 12147990675) (lf 7895891089861657165840) (lf 12147990675) (lf 12147990675)) (node (lf 16980091037) (lf 8043699252721969889338) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 8707538820807587446798) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9224471024023693590598) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915351) (lf 8855193843688383250456) (lf 52228882915351) (lf 52228882915351)) (node (lf 128106595147973) (lf 13154656282) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 8781397859094644441110) (lf 136905372803273) (lf 136905372803273)) (lf 3359031)) (node (node (lf 11068532865974057410572) (lf 8043618171436002656284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893165199) (lf 8707538817509052563464) (lf 13893165199) (lf 13893165199)) (node (lf 1085498367919390896) (lf 129755526299674) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3162479))) (node (node (node (lf 112710479093899) (lf 1080956277062393896) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639513) (lf 7600878305864728363048) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 747674507313201164) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 1099008059235991602) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832447049751) (lf 8855148803294062952464) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564847) (lf 725156514947497992) (lf 1564847) (lf 1564847)) (node (lf 6376087639) (lf 107761669390350) (lf 6376087639) (lf 6376087639)) (lf 3277079)) (node (node (lf 270367) (lf 7600869289869380583448) (lf 270367) (lf 270367)) (node (lf 8560262138234951729288) (lf 1125991177113255974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 1098986071285202966) (lf 68727060930637) (lf 68727060930637)) (lf 3457353)) (node (node (lf 131403519221903) (lf 6862945487022662680606) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448521) (lf 9076545756577952743432) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 1126015363751493658) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3309943)))) (node (node (node (node (lf 22541666164741) (lf 3383707) (lf 22541666164741) (lf 22541666164741)) (node (lf 11879686289) (lf 7822230222052832739358) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954121427) (lf 8781541966586139164680) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712130803) (lf 1126007670123216934) (lf 16712130803) (lf 16712130803))) (node (node (lf 113811198713999) (lf 900822184887869498) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949019) (lf 7379508373079091216430) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 1044942875085570060) (lf 14564384969) (lf 14564384969)) (node (lf 137455464202462) (lf 1071984267817238632) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 119307280507017) (lf 7379400274593406222360) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450145) (lf 1044923633632083980) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 9076689875064563744782) (lf 761937) (lf 761937)) (lf 3490079)) (node (node (lf 100617059377319) (lf 7526983236581629083676) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513101) (lf 1044950573076250706) (lf 15906513101) (lf 15906513101)) (node (lf 1135037413930401964) (lf 9003074039953478221846) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3424599))) (node (node (node (lf 900812294652559497) (lf 837753098071392280) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 9297996769550045495326) (lf 16443220149) (lf 16443220149)) (node (lf 16443416787) (lf 639588116256112652) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955257345633878072) (lf 9076861025044543668262) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 79724190736521) (lf 1080977167783411779) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 7379535399074901999670) (lf 4094009373) (lf 4094009373)) (node (lf 14832853203) (lf 9224317869750525509644) (lf 14832853203) (lf 14832853203)) (node (lf 3293443) (lf 9224317901636362715206) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069837) (lf 8855148807692109463576) (lf 51129237069837) (lf 51129237069837)) (node (lf 13826064583) (lf 88520752775190) (lf 13826064583) (lf 13826064583)) (node (lf 2900034) (lf 107762206064662) (lf 2900034) (lf 2900034)) (lf 3457325)) (node (node (lf 15637815465) (lf 7600842270470639566876) (lf 15637815465) (lf 15637815465)) (node (lf 12322920488879407095878) (lf 7748272096877392019464) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129856946281) (lf 1125991174495322138) (lf 62129856946281) (lf 62129856946281)) (lf 3228003))) (node (node (node (lf 42332338626565) (lf 900806791725080606) (lf 42332338626565) (lf 42332338626565)) (node (lf 855785096552431766) (lf 9150566932148176764958) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103366625961301253300994070) (lf 8781325796003048243212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067229371) (lf 1098987168514752562) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14295474329) (lf 6862891436130552741904) (lf 14295474329) (lf 14295474329)) (node (lf 4228341791) (lf 8043744288718243676218) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 747675606019424270) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 8781713144053909782610) (lf 3293453) (lf 3293453))) (node (node (lf 34636696838159) (lf 6641611576436974796824) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107668906183) (lf 115457378631706) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355549880520) (lf 945838390623223830) (lf 136355549880520) (lf 136355549880520)) (lf 3440961)) (node (node (lf 15906349229) (lf 8043681221830785957916) (lf 15906349229) (lf 15906349229)) (node (lf 131406606491847) (lf 9224047651573859532808) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846332147) (lf 137452107808794) (lf 16846332147) (lf 16846332147)) (lf 3309935))) (node (node (node (lf 112711552966797) (lf 918828887084392492) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 7379535391378320605224) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 8560036924712169029644) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 1126030756914511922) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1252047979033116695) (lf 6862963493724590800912) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516145) (lf 107762945163272) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 1062927584633176078) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 1319071) (lf 7600896311467144855576) (lf 1319071) (lf 1319071)) (node (lf 15772278989) (lf 108862456250418) (lf 15772278989) (lf 15772278989)) (node (lf 1639378441600868428) (lf 8560181045397803286550) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3457357)) (node (node (lf 131404458745999) (lf 8043537107742221467678) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 1044909887320375304) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 1126030756914511898) (lf 139104664576213) (lf 139104664576213)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3244411) (lf 548869) (lf 548869)) (node (lf 8781505959783715618958) (lf 8043555122140730982430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 891820487486259208) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 1062940778772709414) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 918828892453732493) (lf 837765192699297838) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 7822320299542938452008) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 9224119711366920847372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 1071965576119566406) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 819742003801809042) (lf 7600842263873569800208) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056817) (lf 1107974028146950152) (lf 1056817) (lf 1056817)) (node (lf 14967070879) (lf 891820487888912398) (lf 14967070879) (lf 14967070879)) (lf 3244315)) (node (node (lf 12081004712) (lf 9298059816646293913624) (lf 12081004712) (lf 12081004712)) (node (lf 128657491869900) (lf 108864805806150) (lf 128657491869900) (lf 128657491869900)) (node (lf 132507057873069) (lf 9224263832052555104278) (lf 132507057873069) (lf 132507057873069)) (lf 3539279))) (node (node (node (lf 40134926016521) (lf 837748700024881168) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 8043600158137004769310) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 8707809033486695284744) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 9076689888258703278118) (lf 16577880279) (lf 16577880279))) (node (node (lf 927837191354310794) (lf 981886979388497978) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705696443) (lf 7527172397661583638574) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 1126007668378386444) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 1126029662369038444) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 6346391613663047041048) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561924391109) (lf 88520215707662) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 9076743918260092289038) (lf 1827037) (lf 1827037)) (lf 3326247)) (node (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 1126029660020228204) (lf 15906611405) (lf 15906611405)) (node (lf 1648379043718479918) (lf 9224443976037650251798) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3440987))) (node (node (node (lf 106507) (lf 783712101566103580) (lf 106507) (lf 106507)) (node (lf 30239992635415) (lf 8043681222930297585694) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416773) (lf 8707502790911056789516) (lf 16443416773) (lf 16443416773)) (node (lf 1121531562716496056) (lf 115461874925618) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7674638256168252850312) (lf 1080983764853276739) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107357) (lf 9150485880549023481910) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051474) (lf 9003083041655174840332) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 8781713137456840015942) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958028) (lf 6715371531134182948888) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259986953) (lf 1062938032812687382) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 1107967979624284182) (lf 66528037642281) (lf 66528037642281)) (lf 3195187)) (node (node (lf 3959808045) (lf 7896026204447548293148) (lf 3959808045) (lf 3959808045)) (node (lf 12322920488879339913230) (lf 9224011622776840503304) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 111225898279995991730552880) (lf 129749620244506) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211625))) (node (node (node (lf 42333143932933) (lf 981871586225709086) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515577) (lf 6641611585233067819048) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 76969169600524) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1071972167417741362) (lf 2072701) (lf 2072701))) (node (node (lf 116560313385106) (lf 6715326490739862650896) (lf 116560313385106) (lf 116560313385106)) (node (lf 12819325103) (lf 9150539933640156676168) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 1071934784021938190) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 122606218043535) (lf 7600842268271616311320) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107668906181) (lf 135250735710234) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1107967979624480790) (lf 16040960235) (lf 16040960235)) (lf 3211591)) (node (node (lf 3154436111) (lf 8855419025868775440412) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 747672308289945608) (lf 7583965263) (lf 7583965263)) (node (lf 1126035163149394130) (lf 1107994367903711258) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3506545)))) (node (node (node (node (lf 1196170) (lf 3375485) (lf 1196170) (lf 1196170)) (node (lf 3288670225) (lf 8043564129339985739806) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157712302146) (lf 1071964472581406728) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1135043461982617780) (lf 1125991174495420454) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 43433863553039) (lf 954858784151855150) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232283) (lf 9150512894450206359592) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 1044912086343630860) (lf 5973401673) (lf 5973401673)) (node (lf 16846348479) (lf 1044950575425060946) (lf 16846348479) (lf 16846348479))) (node (node (lf 963870386419851410) (lf 8043618164838932889616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 88520081489932) (lf 1564849) (lf 1564849)) (node (lf 1827023) (lf 1071964472984059918) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 1474732) (lf 6198817663272125448220) (lf 1474732) (lf 1474732)) (node (lf 128657491869834) (lf 115461875310674) (lf 128657491869834) (lf 128657491869834)) (node (lf 139104396091597) (lf 9076743922658138800150) (lf 139104396091597) (lf 139104396091597)) (lf 3293523))) (node (node (node (lf 9740205152083657170948) (lf 963849490866397200) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 1531274456747122770) (lf 9224416946743304585224) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2039929) (lf 9224317884044176670758) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 963880277192015939) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124085) (lf 8043681231726390607918) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 8781541968785162420236) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 1126034060415549556) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707979) (lf 6862900447727854010392) (lf 50031738707979) (lf 50031738707979)) (node (lf 1630279) (lf 945844441963970574) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 8781713106670514438158) (lf 1810649) (lf 1810649)) (lf 3162411)) (node (node (lf 11879653543) (lf 6862945485923151052828) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 8559919828922833928200) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 107763279904794) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 9597722763) (lf 927827290380328988) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 8043708244528061857822) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 6124994649384040972300) (lf 48934106587159) (lf 48934106587159)) (node (lf 207816020156506) (lf 134153572876338) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 14161207443) (lf 5829855753602429288464) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 8043681238323460374586) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 882787999866339342) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 9003083073541012045894) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 12101532535098593320968) (lf 1125988427595989014) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1621361844068098088) (lf 7748380190965030502422) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3326259)) (node (node (lf 163831125229578) (lf 7600896313666168111132) (lf 163831125229578) (lf 163831125229578)) (node (lf 131405666967751) (lf 7305586267904576503816) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856689) (lf 108864805060634) (lf 132507057856689) (lf 132507057856689)) (lf 3244397))) (node (node (node (lf 95117487743115) (lf 783718698635870248) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639541) (lf 7600869298665473605672) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 1071933684510310412) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732019261) (lf 1108013059601662002) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30238650343447) (lf 7600770206279531741200) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 10805583898) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 747675606824828942) (lf 14832738461) (lf 14832738461)) (lf 3490065)) (node (node (lf 999903581619609742) (lf 9150368770466037219352) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8560262142083443769540) (lf 891803996489564198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958123) (lf 1044942875756658710) (lf 1958123) (lf 1958123)) (lf 3342663)) (node (node (lf 61026049777679) (lf 6420223629252828135454) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 8560036922513145774088) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 1071972167417741338) (lf 66528305913909) (lf 66528305913909)) (lf 3211639)))) (node (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879702673) (lf 6862999530218191224862) (lf 11879702673) (lf 11879702673)) (node (lf 133605361361107) (lf 7748524298456525225992) (lf 133605361361107) (lf 133605361361107)) (node (lf 205616728432694) (lf 1062957275339915302) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 9961593105863934074890) (lf 1116988373153112110) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 67624193450011) (lf 7600842279266732589100) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 1107962482066341900) (lf 5973286937) (lf 5973286937)) (node (lf 16577847519) (lf 1108000970208362578) (lf 16577847519) (lf 16577847519))) (node (node (lf 84628054252200188107210760) (lf 6420169582758764707864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 107762945196044) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 7748524301755060109326) (lf 778329) (lf 778329)) (lf 3490077)) (node (node (lf 161631296618535) (lf 6715326497336932417564) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249124504285802504204) (lf 945864784204152902) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399416012) (lf 9076843001849941131286) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3490133))) (node (node (node (lf 109961364504713) (lf 1134986279256612880) (lf 109961364504713) (lf 109961364504713)) (node (lf 1515701) (lf 8043618172535514284062) (lf 1515701) (lf 1515701)) (node (lf 121510330785989) (lf 9224479997138087886856) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295513) (lf 9224416963235979001894) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82209907429036952849072140) (lf 1080976068271767619) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 7822320306140008218676) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 8560235083095773691916) (lf 67626072694811) (lf 67626072694811)) (node (lf 3252619) (lf 8781596043866528170054) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426501148682) (lf 7822131139562495524888) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1468220762757849154) (lf 1125988427059118094) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777825) (lf 9224443971639603740686) (lf 1777825) (lf 1777825)) (lf 3309867)) (node (node (lf 128104984289447) (lf 8043555121041219354652) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 639585917232857096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040714415) (lf 1071947978161569818) (lf 16040714415) (lf 16040714415)) (lf 3539297))) (node (node (node (lf 15944059559947) (lf 783713201077731358) (lf 15944059559947) (lf 15944059559947)) (node (lf 105015642742935) (lf 8043735266125826129950) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 7748308127873434304524) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599027) (lf 1044943972181000242) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295474323) (lf 5829873768000938803216) (lf 14295474323) (lf 14295474323)) (node (lf 1564735) (lf 7896134307331279798330) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 8781325797102559870990) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 9224480031222948347974) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 9150341748868272947224) (lf 34636696870927) (lf 34636696870927)) (node (lf 110514274869385) (lf 13154394138) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 9224119716864478986262) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 11879686285) (lf 8855274910680699322396) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 8781325793804024987656) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367650955440) (lf 130855037943834) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 1116985074618228776) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 7822239234749645635624) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 882796795825274892) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658288700) (lf 1108015258624950322) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252030385236410391) (lf 9150296708473952649232) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564831) (lf 725162012505718792) (lf 1564831) (lf 1564831)) (node (lf 6376087631) (lf 891790796242960398) (lf 6376087631) (lf 6376087631)) (lf 3293463)) (node (node (lf 270365) (lf 7379517368183718068248) (lf 270365) (lf 270365)) (node (lf 8560262142083443769480) (lf 13153746977) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 1107993270539960342) (lf 68727060930605) (lf 68727060930605)) (lf 3490121)) (node (node (lf 105015105872015) (lf 7379454321087469649950) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 107761266737160) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 1126027458379579418) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3408249)))) (node (node (node (node (lf 40133852209157) (lf 702640711203520528) (lf 40133852209157) (lf 40133852209157)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 981902380739747986) (lf 9002902895471056437256) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775538359) (lf 7748524314949199642662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 783713206245908618) (lf 918836583665786938) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8254873627) (lf 7600896323561772761134) (lf 8254873627) (lf 8254873627)) (node (lf 16711885015) (lf 1062957273595084812) (lf 16711885015) (lf 16711885015)) (node (lf 137455464202430) (lf 1108013064836268136) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 7969822190145161576584) (lf 7600761203478323494936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855787295642878112) (lf 1098966829160628236) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1056861) (lf 9224263827654508593166) (lf 1056861) (lf 1056861)) (lf 3211559)) (node (node (lf 100067236446375) (lf 7600770212876601507868) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027432077) (lf 1098993768604794962) (lf 14027432077) (lf 14027432077)) (node (lf 1135039063399170220) (lf 9076861016248450646038) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473751))) (node (node (node (lf 900812294652559497) (lf 927825091357073432) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 2007221) (lf 7527172388865490616350) (lf 2007221) (lf 2007221)) (node (lf 134704738771141) (lf 882783601685544972) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 9076870032243798425638) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114908697059465) (lf 1117005965339246659) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 16846135515) (lf 9076842996352382992396) (lf 16846135515) (lf 16846135515)) (node (lf 3318163) (lf 8707908146763358076998) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799962124) (lf 9150296712871999160344) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14362935495) (lf 107762945277974) (lf 14362935495) (lf 14362935495)) (node (lf 1990891) (lf 891795194289274902) (lf 1990891) (lf 1990891)) (lf 3506477)) (node (node (lf 12416524425) (lf 8043564128240474112028) (lf 12416524425) (lf 12416524425)) (node (lf 12322848423588720590862) (lf 8559928836122088685576) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129856946257) (lf 13153746970) (lf 62129856946257) (lf 62129856946257)) (lf 3260771))) (node (node (node (lf 24740957921293) (lf 918821190502998046) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287311014) (lf 9298140884738121613342) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 9002686724887965515788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067032763) (lf 1107994367903711282) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14295670937) (lf 7600761199080276983824) (lf 14295670937) (lf 14295670937)) (node (lf 4228309039) (lf 8855419042361449857082) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 78068681228302) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 9224435001823744327762) (lf 3162383) (lf 3162383))) (node (node (lf 52228882882575) (lf 6715398552731947221016) (lf 52228882882575) (lf 52228882882575)) (node (lf 119310502125705) (lf 127554154201114) (lf 119310502125705) (lf 119310502125705)) (node (lf 136355549880488) (lf 1044917583901769750) (lf 136355549880488) (lf 136355549880488)) (lf 3473729)) (node (node (lf 15906218125) (lf 8043699236229295472668) (lf 15906218125) (lf 15906218125)) (node (lf 122609439662223) (lf 747672307484540936) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662547) (lf 945864778902454298) (lf 16443662547) (lf 16443662547)) (lf 3342703))) (node (node (node (lf 774704907479523466) (lf 927836086473351212) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622761) (lf 7600896320263237877800) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 8707610877302113878028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245789) (lf 1126035154961088562) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118209782161559) (lf 7600833256674315042832) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056831) (lf 945844441561317384) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 1071934784022134798) (lf 6375989279) (lf 6375989279)) (lf 3473689)) (node (node (lf 1319069) (lf 8043618169236979400728) (lf 1319069) (lf 1319069)) (node (lf 13893214347) (lf 115459526115378) (lf 13893214347) (lf 13893214347)) (node (lf 1639378441600868396) (lf 8707754997987748134934) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3490125)) (node (node (lf 855780697969049742) (lf 9150341752166807830558) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 1062924286098292744) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 107763280003110) (lf 139104664576181) (lf 139104664576181)) (lf 3506553))))) (node (node (node (node (node (lf 548875) (lf 3277179) (lf 548875) (lf 548875)) (node (lf 1071961176664227982) (lf 6862972508620426952734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 945863683014803464) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863540) (lf 1071947978161668134) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1171471) (lf 900815587818102830) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 7896107275837910876200) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 107761535172620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139544861982818492) (lf 1098987173883838534) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 963857191877664914) (lf 6863008529720864587792) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 1125988426656464904) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 945863683417456654) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 12081004712) (lf 8043708241229526974488) (lf 12081004712) (lf 12081004712)) (node (lf 119860593524874) (lf 108864805544006) (lf 119860593524874) (lf 119860593524874)) (node (lf 139104127639757) (lf 8560235088593331830806) (lf 139104127639757) (lf 139104127639757)) (lf 3195219))) (node (node (node (lf 40134926082057) (lf 900799095143686160) (lf 40134926082057) (lf 40134926082057)) (node (lf 168228903354419) (lf 8855256897381701435422) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327403610195) (lf 8781596009781667708936) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 9224263840848648126502) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 1080966172667043898) (lf 1187857) (lf 1187857)) (node (lf 16778756283) (lf 7600959373956556062766) (lf 16778756283) (lf 16778756283)) (node (lf 16711885001) (lf 7748524300655548481548) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 1108016363371151470) (lf 1056889) (lf 1056889))) (node (node (lf 32437673615371) (lf 6420178589958019465240) (lf 32437673615371) (lf 32437673615371)) (node (lf 13691846853) (lf 88520215904270) (lf 13691846853) (lf 13691846853)) (node (lf 1827033) (lf 9224317870850037137422) (lf 1827033) (lf 1827033)) (lf 3424553)) (node (node (lf 57727112241161) (lf 9150296715071022415900) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 5534653800828964536328) (lf 14832738445) (lf 14832738445)) (node (lf 201218077605934) (lf 9076897045045469675542) (lf 201218077605934) (lf 201218077605934)) (lf 3318163))) (node (node (node (lf 1812062219) (lf 837755297094647836) (lf 1812062219) (lf 1812062219)) (node (lf 65424633258023) (lf 9150485867354883948574) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 9002650696090946486284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121530463204868280) (lf 127556503011378) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7674638256168252833928) (lf 1117024657037197379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091067) (lf 7896125297933001785398) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 9076897039547911536652) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 9003074066341757288518) (lf 3449251) (lf 3449251))) (node (node (lf 14832345229) (lf 7379454317788934766616) (lf 14832345229) (lf 14832345229)) (node (lf 12101532535098593321030) (lf 1071945232067444758) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 1125982378402201622) (lf 62129453998121) (lf 62129453998121)) (lf 3227955)) (node (node (lf 163831125229612) (lf 8043600157037493141532) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027448519) (lf 6124994647185017716744) (lf 14027448519) (lf 14027448519)) (node (lf 111225898279994892218925104) (lf 130849266090010) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3228009))) (node (node (node (lf 42334217805837) (lf 1080950779504255006) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 9150368779262130241576) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 107761534976012) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 1098993765584617522) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 116560313417874) (lf 6862900443329807499280) (lf 116560313417874) (lf 116560313417874)) (node (lf 12819325087) (lf 9150548940839411433544) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 1098956382188814350) (lf 16980353237) (lf 16980353237)) (lf 3408145)) (node (node (lf 855771900802154638) (lf 7822203197156533583896) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119310502109321) (lf 137449758998554) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 1125982378402398230) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 7449468967) (lf 9150566931048665137180) (lf 7449468967) (lf 7449468967)) (node (lf 5436465169) (lf 882796795556839432) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 1126008766681628698) (lf 2007157) (lf 2007157)) (lf 3539313)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 8855220868584682405918) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846519874) (lf 1098986070345678856) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2023543) (lf 891820489499525158) (lf 2023543) (lf 2023543))) (node (node (lf 43433863667727) (lf 963865983540813870) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341811) (lf 7896161319033439420456) (lf 4228341811) (lf 4228341811)) (node (lf 5973401625) (lf 1062926485121548300) (lf 5973401625) (lf 5973401625)) (node (lf 16846282975) (lf 1062964973934575698) (lf 16846282975) (lf 16846282975))) (node (node (lf 1253401) (lf 8043744265628499492880) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 76974471200780) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1098986070748332046) (lf 14966972575) (lf 14966972575)) (lf 3391773)) (node (node (lf 1368103) (lf 6346391615862070296604) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 129755526733932) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 9224317875248083648534) (lf 139104396091565) (lf 139104396091565)) (lf 3342675))) (node (node (node (lf 110512261177481) (lf 981863889644314640) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864371) (lf 7600896314765679738910) (lf 64325255864371) (lf 64325255864371)) (node (lf 1531287651155116117) (lf 9076861008551869251592) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 66528440393833) (lf 8707908129171172032550) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361898505) (lf 1080973869248479299) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124077) (lf 9150485876150976970798) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278171) (lf 9002902897670079692812) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 1126035159927177334) (lf 3195139) (lf 3195139))) (node (node (lf 10404224882845128286218) (lf 7379409281792660979736) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 47834058006599) (lf 1062938032275816462) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 9076861011850404134926) (lf 1810641) (lf 1810641)) (lf 3195179)) (node (node (lf 12416524455) (lf 7379454319987958022172) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 9002641686692668473352) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507191861423) (lf 891803990382395418) (lf 132507191861423) (lf 132507191861423)) (lf 3473761))) (node (node (node (lf 1155211) (lf 981870486714081308) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855638) (lf 8855364983772758523934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470487) (lf 675616913275142156) (lf 52232641470487) (lf 52232641470487)) (node (lf 207816020156474) (lf 135253084520498) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 12147957907) (lf 6198790635077291409424) (lf 12147957907) (lf 12147957907)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 7305586271203111387150) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 9076870049835984470086) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 7895963151853741735960) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 91270269943834) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 8560036930209727168534) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391797)) (node (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 7748308125674411048968) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919587536) (lf 115461874925594) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3309933))) (node (node (node (lf 112709673787531) (lf 837761894164414504) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825541145) (lf 7896017203845363302440) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 1098955282677186572) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366109) (lf 1126027458379579442) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 47830836387863) (lf 7895918111459421437968) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564855) (lf 134151224172660) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 882796795959492622) (lf 16980353181) (lf 16980353181)) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 9297942723055982067736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 945847192018108454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056427) (lf 1062957274266173462) (lf 2056427) (lf 2056427)) (lf 3375433)) (node (node (lf 91277957943850287122137102) (lf 6641584558137745408030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 8707610875103090622472) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 1098993765584617498) (lf 68727329169461) (lf 68727329169461)) (lf 3252619)))) (node (node (node (node (lf 22541129293829) (lf 3506557) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686383) (lf 7379508364282998194206) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 8560181037701221892104) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 1071964474594672678) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9961593105864873598986) (lf 1135002771931029550) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3959840795) (lf 8043618180232095678508) (lf 3959840795) (lf 3959840795)) (node (lf 8120901657) (lf 891820487754694668) (lf 8120901657) (lf 8120901657)) (node (lf 16577847487) (lf 1126015368717877330) (lf 16577847487) (lf 16577847487))) (node (node (lf 10330573028833030774792) (lf 6715317487938654404632) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515697) (lf 891801246301208588) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 8707754993589701623822) (lf 778321) (lf 778321)) (lf 3359007)) (node (node (lf 161631833489447) (lf 6862900449926877265948) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249124504285802504204) (lf 1062958374515998790) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399415980) (lf 9224416954439885979670) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539285))) (node (node (node (lf 109962438246537) (lf 711652308504789016) (lf 109962438246537) (lf 109962438246537)) (node (lf 16443187381) (lf 8855274911780210950174) (lf 16443187381) (lf 16443187381)) (node (lf 14832804051) (lf 5534662810227242549260) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445950812216) (lf 8781713119864653971494) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072136) (lf 1135019264605519939) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 7896107282434980642868) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185298) (lf 8707809035685718540300) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3260675) (lf 9002956972751445442630) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 7895918115857467949080) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 88520752578582) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 747680004065935382) (lf 1712289) (lf 1712289)) (lf 3326251)) (node (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 882783601417109512) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 1098969576328445978) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3162467))) (node (node (node (lf 15944059559941) (lf 810734798842003486) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802505322663) (lf 8043744273325080887326) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 8559964867118130970636) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980599019) (lf 1062958370958917682) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295670931) (lf 6346382602065745772560) (lf 14295670931) (lf 14295670931)) (node (lf 4228341815) (lf 8043708259921224646714) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 9076473702282449567758) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 8781695129655400267858) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915343) (lf 6420241640352802766872) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107132035271) (lf 108862456250394) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 107762206261270) (lf 132506789159081) (lf 132506789159081)) (lf 3375425)) (node (node (lf 15906250925) (lf 9150422815860589019164) (lf 15906250925) (lf 15906250925)) (node (lf 14966972559) (lf 9002686722688942260232) (lf 14966972559) (lf 14966972559)) (node (lf 1085497268139327664) (lf 134153572876314) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3244399))) (node (node (node (lf 112710479126669) (lf 783720897659125804) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 8043600163634562908200) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 7305658327697637818380) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672121417788) (lf 1126029657402867762) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047977422454807) (lf 9297870661063897497616) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516157) (lf 88519813054472) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 945833992576712718) (lf 6376087583) (lf 6376087583)) (lf 3326231)) (node (node (lf 270361) (lf 7600878297068635340824) (lf 270361) (lf 270361)) (node (lf 8560262142083443753096) (lf 13154656306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 1126007669049475094) (lf 62129722466349) (lf 62129722466349)) (lf 3539273)) (node (node (lf 131404458746023) (lf 7527028273677414498334) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 891787497708077064) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 1126029657402867738) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3424633)))) (node (node (node (node (lf 40134925950981) (lf 711647910458277904) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 9076689871766028861448) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130775) (lf 8560181054193896308774) (lf 16712130775) (lf 16712130775))) (node (node (lf 927828394321764490) (lf 927843783054745658) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12752224443) (lf 8043618181331607306286) (lf 12752224443) (lf 12752224443)) (node (lf 14564384921) (lf 1071964472849842188) (lf 14564384921) (lf 14564384921)) (node (lf 137455464071358) (lf 1126027463345782888) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 32437673631771) (lf 32437673631771)) (node (lf 581699) (lf 1107974028415385612) (lf 581699) (lf 581699)) (node (lf 1056857) (lf 8560235084195285319694) (lf 1056857) (lf 1056857)) (lf 3227943)) (node (node (lf 11678318759) (lf 7822131141761518780444) (lf 11678318759) (lf 11678318759)) (node (lf 14832738501) (lf 1108000967859552338) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 9224434968838395494422) (lf 1957999) (lf 1957999)) (lf 3539287))) (node (node (node (lf 1138699) (lf 1080947480969371672) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 7305550241306580729868) (lf 14564368581) (lf 14564368581)) (node (lf 136905641238745) (lf 9224471006431507546150) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6493974569610265067656) (lf 1117009263874179139) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107741) (lf 7822320307239519846454) (lf 8389107741) (lf 8389107741)) (node (lf 14967070931) (lf 9224416948942327840780) (lf 14967070931) (lf 14967070931)) (node (lf 3326211) (lf 8781695123058330501190) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 9297870665461944008728) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14362984647) (lf 891801246972297238) (lf 14362984647) (lf 14362984647)) (node (lf 1982698) (lf 945838390623027222) (lf 1982698) (lf 1982698)) (lf 3359023)) (node (node (lf 15637881001) (lf 6862999529118679597084) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758518798) (lf 8707502788712033533960) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722695761) (lf 108856349179930) (lf 62129722695761) (lf 62129722695761)) (lf 3309923))) (node (node (node (lf 42333143965709) (lf 927828389891956766) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287310998) (lf 9150666011339979096094) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748167) (lf 9076473701182937939980) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 1126008766681628722) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295670941) (lf 7895909104260166680592) (lf 14295670941) (lf 14295670941)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 107761669193742) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 9224444009022999085138) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798350) (lf 6862972505321892069400) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595147913) (lf 129753177489434) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033337000) (lf 1062931982679687190) (lf 131957033337000) (lf 131957033337000)) (lf 3506497)) (node (node (lf 1062952877965025420) (lf 8043708243428550230044) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8781650092566125265038) (lf 107761266540552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846348531) (lf 1044943972181000218) (lf 16846348531) (lf 16846348531)) (lf 3408241))) (node (node (node (lf 918820095555379338) (lf 981879282807103532) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622745) (lf 8043618178033072422952) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 8781397853597086302220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245757) (lf 945864786552963142) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615985488019) (lf 7895981161854204739600) (lf 100615985488019) (lf 100615985488019)) (node (lf 499769) (lf 1044923633363648520) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 1098956382189010958) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 1319065) (lf 7600959361861928157208) (lf 1319065) (lf 1319065)) (node (lf 14698520715) (lf 127554154201138) (lf 14698520715) (lf 14698520715)) (node (lf 1639371844329504812) (lf 8781541974282720559126) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3359055)) (node (node (lf 1071961176731410598) (lf 6862963501421172195358) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948553) (lf 1071931485487251464) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 891803990382493734) (lf 139104933028053) (lf 139104933028053)) (lf 3539321))))) (node (node (node (node (node (lf 141841429250052) (lf 3309947) (lf 141841429250052) (lf 141841429250052)) (node (lf 3288719377) (lf 7379481342685233922078) (lf 3288719377) (lf 3288719377)) (node (lf 12470404365078758056002) (lf 1044942874817134600) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1117027414004367540) (lf 1098969576328544294) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 25840603766799) (lf 918829986596020270) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 8043681228427855724584) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 891789696731332620) (lf 1777753) (lf 1777753)) (node (lf 16846348527) (lf 1107994373138595910) (lf 16846348527) (lf 16846348527))) (node (node (lf 963870386017198226) (lf 7896026197850478526480) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 725157614727577612) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 1044942875219787790) (lf 1827031) (lf 1827031)) (lf 3293467)) (node (node (lf 1409192) (lf 9150512885654113337368) (lf 1409192) (lf 1409192)) (node (lf 128656686547082) (lf 115461874925601) (lf 128656686547082) (lf 128656686547082)) (node (lf 139104127639725) (lf 8707809041183276679190) (lf 139104127639725) (lf 139104127639725)) (lf 3227987))) (node (node (node (lf 9740061028098951421956) (lf 918813493921603600) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 168229171789875) (lf 9297978755151535980574) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327672045651) (lf 9224317867551502254088) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 8781596026274342125606) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 1135009369000796218) (lf 9346855575561) (lf 9346855575561)) (node (lf 16778772667) (lf 7822320302841473335342) (lf 16778772667) (lf 16778772667)) (node (lf 14564270233) (lf 8560181039900245147660) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 1126030761880666222) (lf 1056881) (lf 1056881))) (node (node (lf 50029859659787) (lf 6641539518842936737816) (lf 50029859659787) (lf 50029859659787)) (node (lf 14228717765) (lf 107762945212430) (lf 14228717765) (lf 14228717765)) (node (lf 1827025) (lf 8707908115977032499214) (lf 1827025) (lf 1827025)) (lf 3457321)) (node (node (lf 89464347826477860678582280) (lf 9297870667660967264284) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906480269) (lf 882782501905465352) (lf 15906480269) (lf 15906480269)) (node (lf 16175194347) (lf 9224480004834669281302) (lf 16175194347) (lf 16175194347)) (lf 3375457))) (node (node (node (lf 122891) (lf 900805692213452828) (lf 122891) (lf 122891)) (node (lf 65424633258007) (lf 9298059819944828796958) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 9076437672385918910476) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 129755526299698) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 1135039055815114819) (lf 1237139) (lf 1237139)) (node (lf 12685058221) (lf 7822320309438543102010) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 9224479999337111142412) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 9076861042636729712710) (lf 3482023) (lf 3482023))) (node (node (lf 14832607389) (lf 7527028270378879615000) (lf 14832607389) (lf 14832607389)) (node (lf 12101460473106039095304) (lf 1098966829831716886) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66527500509225) (lf 747680004871340054) (lf 66527500509225) (lf 66527500509225)) (lf 3277107)) (node (node (lf 163830319906826) (lf 7379535384781250838556) (lf 163830319906826) (lf 163830319906826)) (node (lf 16040730831) (lf 675614714251886600) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107241) (lf 134148203626522) (lf 132507192107241) (lf 132507192107241)) (lf 3309929))) (node (node (node (lf 81000834017446539126980612) (lf 1116979577060089886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655833) (lf 6715425583125804515368) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 891789696731136012) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732084797) (lf 1108000964973576242) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 116560313417880) (lf 7379409277394614468624) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564859) (lf 88520082333708) (lf 1564859) (lf 1564859)) (node (lf 14832803997) (lf 1107963581577773070) (lf 14832803997) (lf 14832803997)) (lf 3440913)) (node (node (lf 999887088878010510) (lf 7895990173451506008088) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128106595131529) (lf 91270270042150) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941739) (lf 891820488425783318) (lf 1941739) (lf 1941739)) (lf 3260743)) (node (node (lf 4228243471) (lf 9298140883638609985564) (lf 4228243471) (lf 4228243471)) (node (lf 5436448841) (lf 7305658325498614562824) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 1044950569250865178) (lf 68727597867093) (lf 68727597867093)) (lf 3178869)))) (node (node (node (node (lf 142937316982789) (lf 3416479) (lf 142937316982789) (lf 142937316982789)) (node (lf 11879702701) (lf 9150368773764572102686) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 1107993269600436232) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 945863685028069414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961448981879765196810) (lf 981880382318731310) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228341787) (lf 8043744278822639026216) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 1071933684510507020) (lf 8120901717) (lf 8120901717)) (node (lf 16846282943) (lf 1071972173189333074) (lf 16846282943) (lf 16846282943))) (node (node (lf 10330428900450345598984) (lf 5829873772398985314328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548473) (lf 747686058225090572) (lf 1548473) (lf 1548473)) (node (lf 1826975) (lf 1107993270003089422) (lf 1826975) (lf 1826975)) (lf 3440925)) (node (node (lf 1324087980348211239) (lf 6420178592157042720796) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1495254456089575501) (lf 134153573245044) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 132507057627309) (lf 8707908120375079010326) (lf 132507057627309) (lf 132507057627309)) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 1080943082922860560) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387141674337476658) (lf 7822257243650597011486) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 119311307530437) (lf 9224434961141814099976) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393817) (lf 8781695105466144456742) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 26939175837705) (lf 1117002666804314179) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124061) (lf 7379517383576880857140) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 9076689873965052117004) (lf 67626206978075) (lf 67626206978075)) (node (lf 3219847) (lf 8560235114981610897478) (lf 3219847) (lf 3219847))) (node (node (lf 10404368998033204142090) (lf 7526983234382605828120) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1468216364308684866) (lf 1098966829294845966) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810593) (lf 9224434964440348983310) (lf 1810593) (lf 1810593)) (lf 3244331)) (node (node (lf 11342766217) (lf 8043537106642709839900) (lf 11342766217) (lf 11342766217)) (node (lf 121509793800333) (lf 5534662808028219293704) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 945847186716147738) (lf 16040943823) (lf 16040943823)) (lf 3490145))) (node (node (node (lf 1171595) (lf 1080949679992627228) (lf 1171595) (lf 1171595)) (node (lf 101717107859607) (lf 9150512888952648220702) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 882787999732121612) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702428837122097210) (lf 137452107808818) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14295441555) (lf 6715299469142098378768) (lf 14295441555) (lf 14295441555)) (node (lf 16980091053) (lf 9298059835337991585850) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 8559964868217642598414) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9224444002425929318470) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870935) (lf 8043537104443686584344) (lf 34636696870935) (lf 34636696870935)) (node (lf 119310502125765) (lf 10804936730) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 8707610882799672016918) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424565)) (node (node (lf 7315234829) (lf 7896044218846057807900) (lf 7315234829) (lf 7315234829)) (node (lf 16040714439) (lf 8559964864919107715080) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919587504) (lf 127556503011354) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3342701))) (node (node (node (lf 95118293049483) (lf 900812289283219496) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639529) (lf 7379517376979811090472) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 1107962482066145292) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 1071986461069115442) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 47832447000599) (lf 8043492064049366286352) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 137449759055994) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 7748380186566983991310) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 1318945) (lf 7379508360984463310872) (lf 1318945) (lf 1318945)) (node (lf 8560226109437932765320) (lf 1107976778603741222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1071964473520930838) (lf 1941613) (lf 1941613)) (lf 3424585)) (node (node (lf 131403519221927) (lf 6715371534432717832222) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448525) (lf 8781397851398063046664) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 1108000964973576218) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3277175)))) (node (node (node (node (lf 40133315338245) (lf 3539325) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879686313) (lf 7527082316872943042590) (lf 11879686313) (lf 11879686313)) (node (lf 133605092909203) (lf 8707754990291166740488) (lf 133605092909203) (lf 133605092909203)) (node (lf 205616661053494) (lf 1107993271613702182) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 96217938927759) (lf 1135007169977540662) (lf 96217938927759) (lf 96217938927759)) (node (lf 8254873651) (lf 9297996777246626889772) (lf 8254873651) (lf 8254873651)) (node (lf 14564384981) (lf 945863683283238924) (lf 14564384981) (lf 14564384981)) (node (lf 16577716415) (lf 1062977068562481256) (lf 16577716415) (lf 16577716415))) (node (node (lf 10268893321) (lf 6862891440528599253016) (lf 10268893321) (lf 10268893321)) (node (lf 1515681) (lf 945844441829752844) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 8781541969884674048014) (lf 761945) (lf 761945)) (lf 3408159)) (node (node (lf 161631833538599) (lf 7379409283991684235292) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027432133) (lf 1107994370789785670) (lf 14027432133) (lf 14027432133)) (node (lf 1080994218401956012) (lf 8781713111068560949270) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3359063))) (node (node (node (lf 109962438312073) (lf 783709902542848024) (lf 109962438312073) (lf 109962438312073)) (node (lf 1548469) (lf 9150422816960100646942) (lf 1548469) (lf 1548469)) (node (lf 14295916741) (lf 639588114645499916) (lf 14295916741) (lf 14295916741)) (node (lf 113643749955258445145505848) (lf 9003074048749571244070) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849055752) (lf 963883575726948419) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 8043681235024925491252) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185242) (lf 8781596011980690964492) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3285391) (lf 9076743949046417866822) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 8043492068447412797464) (lf 33537051025421) (lf 33537051025421)) (node (lf 117661570236615) (lf 747686058896179222) (lf 117661570236615) (lf 117661570236615)) (node (lf 999920078052524192) (lf 82466727739414) (lf 999920078052524192) (lf 999920078052524192)) (lf 3391789)) (node (node (lf 11879653513) (lf 6862972507520915324956) (lf 11879653513) (lf 11879653513)) (node (lf 61028197523471) (lf 7305550239107557474312) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 1107976775717404698) (lf 1974385) (lf 1974385)) (lf 3195235))) (node (node (node (lf 24740152582149) (lf 837756396606275614) (lf 24740152582149) (lf 24740152582149)) (node (lf 135801968320663) (lf 8855419026968287068190) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 8707538819708075819020) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067229403) (lf 1071965570347876402) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12147990681) (lf 6715317483540607893520) (lf 12147990681) (lf 12147990681)) (node (lf 4228341807) (lf 8043735281518988918842) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 9224047654872394416142) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 9224416987425234813010) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431771) (lf 7600833261072361553944) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912455614601) (lf 115459526115354) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 891795194289471510) (lf 136904835670185) (lf 136904835670185)) (lf 3408193)) (node (node (lf 12684992653) (lf 9297996768450533867548) (lf 12684992653) (lf 12684992653)) (node (lf 16040714383) (lf 9076473698983914684424) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 135253084520474) (lf 16577896691) (lf 16577896691)) (lf 3285391))) (node (node (node (lf 112711552868493) (lf 837764093187670060) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 9150404808059149271080) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 7748380185467472363532) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792886373586534460) (lf 1099009158747635762) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1252047979033067543) (lf 6715371526736136437776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 516153) (lf 88519813251080) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1044913185855258638) (lf 6376054863) (lf 6376054863)) (lf 3408153)) (node (node (lf 270353) (lf 7379535382582227583000) (lf 270353) (lf 270353)) (node (lf 14698537165) (lf 13154394162) (lf 14698537165) (lf 14698537165)) (node (lf 68726792233005) (lf 7748524306153106620438) (lf 68726792233005) (lf 68726792233005)) (lf 3440973)) (node (node (lf 131403384938639) (lf 7822176178857304195102) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 945830694041829384) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 1108016358136594458) (lf 136905641320629) (lf 136905641320629)) (lf 3449251)))) (node (node (node (node (lf 22541666230281) (lf 774698305241579536) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 7527091324072197799966) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 9224263824355973709832) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712130743) (lf 8707755006783841157158) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837190414786698) (lf 954865381221621818) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 8855274920576303972398) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 1098986070614114316) (lf 14564368585) (lf 14564368585)) (node (lf 137454927200446) (lf 1071986466840494188) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 680003) (lf 1125988426924900364) (lf 680003) (lf 680003)) (node (lf 1056849) (lf 8707809036785230168078) (lf 1056849) (lf 1056849)) (lf 3260711)) (node (node (lf 12215189671) (lf 7895918118056491204636) (lf 12215189671) (lf 12215189671)) (node (lf 15906480325) (lf 1126027460996972648) (lf 15906480325) (lf 15906480325)) (node (lf 201218144985166) (lf 9003083047152732979222) (lf 201218144985166) (lf 201218144985166)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 711654507528044572) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796951) (lf 7822320294045380313118) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 7748272099076415275020) (lf 134705007206597) (lf 134705007206597)) (node (lf 1121531563521933528) (lf 9224480013630762303526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7674566190327676371080) (lf 1080981565829988419) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107381) (lf 7896107283534492270646) (lf 12685107381) (lf 12685107381)) (node (lf 16846151899) (lf 9076861010750892507148) (lf 16846151899) (lf 16846151899)) (node (lf 3350935) (lf 9076843028238220197958) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958042) (lf 6420223625954293252120) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1646665) (lf 945844442500841494) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1062931982679490582) (lf 1908841) (lf 1908841)) (lf 3506479)) (node (node (lf 15637749897) (lf 8043591149838238384156) (lf 15637749897) (lf 15637749897)) (node (lf 12322920488879407095822) (lf 9002650693891923230728) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129722695729) (lf 115454224252954) (lf 62129722695729) (lf 62129722695729)) (lf 3342691))) (node (node (node (lf 42334217707533) (lf 954849988058832926) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107986675685179542) (lf 9298239963929923944478) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415315) (lf 9224047653772882788364) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1044950569250865202) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516727954) (lf 8043483056850111528976) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228243487) (lf 9298140900131284402234) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 945833992576516110) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 9224480049914646020200) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550765582) (lf 7379481339386699038744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128107132035269) (lf 130852689133594) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355079848104) (lf 1071939182068645910) (lf 136355079848104) (lf 136355079848104)) (lf 3522881)) (node (node (lf 1433647) (lf 8043735265026314502172) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 891787497707880456) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1062958370958917658) (lf 16577880275) (lf 16577880275)) (lf 3457393))) (node (node (node (lf 918828891648401546) (lf 1080958476085649452) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622837) (lf 7527172394363048755240) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 9002758782482003574796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703836) (lf 1044943978355294278) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 118209782145171) (lf 8043555114444149587984) (lf 118209782145171) (lf 118209782145171)) (node (lf 499761) (lf 1071945231127920648) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 1107963581577969678) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 1319057) (lf 8855337958876459368472) (lf 1319057) (lf 1319057)) (node (lf 15772377295) (lf 135250735710258) (lf 15772377295) (lf 15772377295)) (node (lf 1639378441399271468) (lf 9002902903167637831702) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3440975)) (node (node (lf 1071953480082833550) (lf 7379472335485979164702) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027399313) (lf 1098953083654127624) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 945847186716246054) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c6428c73053224ac17082e303413e5618583070c8e04d406f80e71f32032424f874f192e06c42598375126e3e2e293852d0985196600680111f16004432c4f7f82661e1c381c7ed0e0519660c5829b1efd0afe008801301d20b940a68017001a05dc05680150896033c15f83070cb11d3e18583070882110c7ca8681057a24f232cc647054a196215fc01100260b947ce874f057e19623a7c6470e9d3e7600986470316075c3a7c2a30cb30a6c49540cf81d23d8c06784a70e9e0c1c32382a5053628a2225cf43029a03a400b8013002a02b40bb8085001a19642258309061e0c547c28f73124224b413d81ad1f33249c15a813518e63e540734f7384fa0a040c4444b8cb23d0c0a680e9002e004c00a80ab015a05dc006801105ca3dcc183830b0896033c490892d1f32248c0c58f778572035449984d302861c4436387390ef2074411d8f9f03623ddc1c8892e9eef15bc1fb8f770baa3e727cfc56f18e6070419485551eee3e7649c857312793e660c0814d01d2033c4968927056a0c2c18381350192039c24f8f95194631cc7cc81b106ea14b47cdc53d0bb211127ccc30b060e15940ee4f9588820c84221892f09ae050c38886c70ef20e542b78685127a15c449c83fd130b15542ea444b802200340bb80ad0156005400980171e86196407482e51ee60c2c183814d089624844968f95026a037c070849f124608ec4c281b10c8a24ec6418c9f06e20dd464c852d07e218b4222833d08de3282641c2b908820c8449784d702861c44363873903a215bc2bb8685127926164918c730382320c1908555125e24e42ba898518f53e56009801101d20b940a68015001a05dc0568017089624840c08011002603a4172814d001a05dc0568015002e112c09a80de889704d40748f63090e128c25384a9093a03944f98a41147e291426986a5030227fc15c844a9ee7053407480851f2a033c4908f731f16062a7b9c0cf125a02140c08927056a3dcc167893d0d4613640a187130d92205433985e50bda17a4499893b093e3e5e2ab86449f2b04d4074874f1242037c7c5c2371ee73de47b98f8b03560c6a7c5c29516213dce14a8c70930b15942cb474f826a03a47b18f8b090e128c25384a9093a27fc5208a3f148a0ae426986a50897050c386870f0d861b143d48791089610aa32ccf43029a03a400b8013002a02ac0bb8085001a00447ba89850cb1146e15a851a8cb3029409a800900fa01ec0bb808505ca3dcc0678921125a0c1c09a80c91f2a060409a892701ce19643a7892a9f2b06047c9c3f701ce127c271832106ea11142ab86050a7a16442b68682819f3d8c06780cd094e0ad450a4f91864211127c7c17d06353dce09a8f7f055e033c4908f7312591d3e1fb874e9ee706041fb80e70e9f127c190837503623dca067cf63019a033c25384a9142a28fc522826b09a617ac0a182310e1e1fdc3a74f598bba14f2172c08502f20b940b2498584c60c241878f85053a3df41578f8d124209ec13a89270a3624a232cc2b5060e0b4c15282e10cb224a449e82651eb10b96172812313093e36157826304fa0a0413b89ed13de146e11182d50a3608ba7c5c17d1ec6128c25380e513e63e26163821706353dfe7c28f7905823dfa7c3c04d00f52616186808502ce0bbc29285030a1a3d8c4b4808b13093e160bc81649f07127c1fb832106e93e062b2853c85cb0c34042816705ca0bbc292850d1ec625e64bc808b12b93de614e8f7902ca3dfe495811b14513df64f8828112553dee38983050d921d727bcc17902fa24aa7bbc4e90d093dd6026800a9ee70a546fd4f7184663dbe0d681889ecb037c7b280e49edb281c08d89249ed71c147b4c7d70e613d9e0e681c69ecb128c7b1411b82fa129c08d4f6382fa046a7b0c0010266193c38387a5100d3d7e15e8f588dbf025438e844d8fda1b7a225c44d089614827aec0c900153d6e2b4853c9eb31a8c26c830502863d5e3ab8f55901e1c327a9c6a70b863d4618287df0fc21d6a7a7c5df08413d363c38f4b8fda200a3cbc8190f2d1df640c877c8f931ffc3e44f49838e1aae39586ab0f9215fa7a3c6ab0f9215e27a2c23b03153d0e00a81e300063d0679181928f6f1edc29c451b8e9a1d3c36186c50eae1c3c182851b02853cfe0c780f31e7b1c7c378c7d70de11da63d287688d631ac40034f3b808e078c0e54f398172027235fc6bf0e693cde39986bb800e1ae635d86b89e6b1afc3914f338d7e1daa797c31f1e5d1b7640086dc9e633c3c0cb4f2f86661034796c76310021e12354c6a9000d3cae1d0832888170c7c205478b8f4a1e2a794c7d70f113c9e1a885589e4b07940e34f238a721c6c40087b69e43031c0054f1f873e164a78ec40b0d6f1e2435b87ba9e370df40054f19863e10341148f178f161e943a44f15818e042a789c1eb032d3c4640087429e0b14e478282289e1f1c6c357874304513c3611287430d5e1c6c0ca4f0b848a08a23ddc7bb0a713c260648f088dab1ffc36a4f09886e0392783c539044e3c163dd8f038fae1d1a780c43706513bfe39686af0e36064a77ec04b0172027a77dc04b00153be602481ca9def1edc77ac8010ec53bce29c8ee903953bc63f6872e9ddf1acc776c7b90a713bae29c8ee98e5e3b9e3f687b89dcb1cb4771c8010e353b8602481e50395101e223831f080d) (ReplayFast.packedGroup 6 0x2c346318c6d063608b41608305051a25e2357c0cd1226005c009874d0d5e24b404382f112bd1bbe1218f3f011225d2357c9570e9a0c34066807100260294006801101c2127c4aa83f112b63194220818f8a1614da079c23d044a1d0c35786ef0e3603dc0798453010e31bc0c7825518c1256e1f880e1093e0c34185808512b6261c1ba836d030206c404181ff09c60f6429b495b87e2038424f830d01d2261c1ba836d030208ec0d88335010636ec6d584e303c6090c222853712b613fc7a7825e92ab033407089570e9a244c0388013015600340088abd18ca060411d82f1060e05dc22a89551906021c51e4abd81c2127c18680a5130e060411d808307ee138c29b836d088a25f6234833c92af033406f46598b72168a169c30b05a605dc22a851b056a04ec38686c30eae0c14132826b0cb2255c2ab864304aa07023a6c0cd1226005c00980850e9a24b4043808912be25f41088ab78b6608023a6c0cd122601c4009800d0022037c07480a501c21d345858ab3846e0c6c63182110356318412c8243125324a4043895a8e9b06043a68082947b02244b1498783020c84041474d893e0fdc190837516a208dc0dc831a819f075c18d40cd922601c400b80ab015a003400880e902ee029451e80cd05a60bb41738f63094e128c067804d130d033e7b1849d0952129c2518aa5064e31945a9807d06ee1d3406789e8954b261c522c18100f503367b184a7094605f40668a44947b03a47b184a7014a281c1788ab2940f28f40458089140d28f651e808715492ace0748ab3019b3d8c25384a3019a062c10b8f8f03ae261a559c0e91ec6129c251817d148b03947c48f87130f0c9c6324957930e022c4b5416782f2059a4aac9550116255a520c6cb0f6528fe0cc825892ef25cc4b7870112ed28ee0cf81fa93ef3c4437747f58d8a1fd209ec13d13eb1484386880f0f51033e4fa84c7019e2ad41178abe93eb2adc1178ac093d32b8c5598abd0d4a08ba3a6cacd0d4a2b1c5648acb0e77131c06747399ef604ea39bc80f0e6d092626284e109ce24dc49980cf89e23de2038c177015a02ac00a8013029a033c038808501d20c247c2824912420a0c49d827b124e09d449486a50e023df4187829c8e030b54117439181a6002a124c30f04c6000413e828104ee0a144c589ef13da27ec06c89f70bd6123c11882b3055627a40968a150e0227d435784cf0dde0afc07a42318d4a08c43a686c30eae1fcc18282490c6901c61c8873906160c1c0a68013002200340bb80ad0156005400b80cf03ce244c487817b125a248406e89330302248c038892f0e760aec51f893d09da052239dc4cf147624e41fe85550baa15bc39d4a3f814a01c40088013002e05dc05680ab002a053406781e7122624841c88181009a01fa038c14d002600440bb80ad0156005400b80cf03ce244c4878739060e0e44068817b00e128560bd84eb00f205221c8c01102ee02b405580150026005c0a680cf03ce244c493818b0e720c1c0a68013002200340bb80ad0156005400b80cf03ce244c487817b142a24cc5228149098a138427584ed126e24bc49e8a410d4617b451f86490ce6204c3638779072129160a68013122600440bb80ad0156005400b80cf03ce24b4074873905e23db40458931121e05ec0a28a45147d3de624484051eef14842158f438f52291e407878e948b0fc416982ed0a1624a429b822f094a1a9449d47af8d921ebc2904a418e72244c0088177015a02ac00a8013002e053406781e7055628fe173892a942b1ce4183814d002600440bb80ad0156005400b80cf03ce244c487817b09ce034c0a4806f00151ce60a68013002200340bb80ad0156005400b80cf03ce244c4878739059205ec490808501a20374499818112460c6c10f8939142a28ec497807189d601c40a44a3b899e15d439d407180e2002a50ac0110026005c07480151242243c164818112460ab47bc4739829a004c0088177015a02ac00a8017019e079c489890f0e7227fe166818a8ef7121c24c84a5093e24d449d893304d617ac26882be8e7707441ca873b0f621dea39cc1770156004c0a680cf002200340568015002e079c4898927121e05ec496892101d2029418d8217043e084449189391eda0acc353808b1262142c4b88149098a139c27584ed126624bc49e85ed0aee074433b87390fc2204a4b8c17b028a0fc44938537090e1264252849f126a24ec071893304d600242f582bf00fe131c1bb893692372004377491381d202140b2c17905e60592172c071065108be155826504460c14172822e8cb3256c04589748a372564045897088ab244c045891a83cf03a4042817d1ec6121c292852b0946129c254849d02ce27cc5208a3f148a265c35280d7142a17ac13581e7057e133c2688a3b148e0b4418d814905a601e44ff82b3089708c418282e58e9a203c3ab42bf8d4a10b43c786c30f521fcc29084550c69079e10b821113fe3db415982310e9a1b0c3ab81e70609033e0a680e9002600540558177010a00342258647019e098c184830f1f0a0afc490827b04ea249c494851b05463df215fc30f06120a047c682a313e1033e2258f43029a03a400b8013002a02ac0568177010a003400882e5019e248415f86588e9f12943214659925a003400886591f2a0c2c1838647026a06044918f7701c2)) (q (ReplayFast.packedGroup 6 0x29dc263848f0bd60afa09dca8b14d629c4352870112b629ea06bc28504ee0a0413e89ed13de27ec352870112b63df2038c0cd1226005c0098015015a05dc052801100e2035c4908945010e022449f894902760b240bd813d01ba252c0f3852b09322534078873b1286253c174831b041e05ec0a4838106ee01fa09dc941128a04f409d894b03ce121c24c84a5129a254c39d826b0bd6253c0fdc2bf099e0ddc4a341e792960fc40ac8183129e1cec4a6413b928a127c09d413d8d4a04f44a9418387e205ec28283350a6e079c1b6413d87e21a9c4a885b3042a258a09dc94507e205ec27385370a0a2534078894305d204ec18d820f030504ee166818281af03a40bb8f630236035c06c8487095212744f98a6915062a2454280890bd61a94135873b15020afc54384cf06ee29fa038c0cd1226005c0098015015602b40bb8085002204f4038892d010e257c16d821102f60bc418d82f104220b0c16889830d4607ec4bb4071802202b405580150026005c48980cd027a03a403882c90492101416d808701d205dc09d822f12ce037422589648d6714847a1842c88970fc40ac89690e761a8c352896d12d617fc7cb424985b60922202c52b01a205ec7ba814885b708441648404849305dc09d82490932129424f8935127624cc352873b126e03441c0800a84930fc4117893505b624ec352824885b70fc47cb860102b217fc4998937127a1a8c39d424982b224dc39d80dd126505660bd82da80e3004405680ab002a004c00b8913019a04f4038824902b110160bd874c85b7138438d4159810e03a40bb813b12b205642438499094a127c4b3896b12ca1a9413585eb0e760afc4b484cf06ee25820acc3f1010e05dc0ac896b0d4a08bc4b382db02f6063a16dc4e109ce25a439d896482b3021c2ab822f0c86259c078861f125101c600880ad0156005400980171226033409e807102b2092610882f1049107ee0cc81fa849305ec4ff831a82b303a40bb80a50276249c0bd8159127609ac12484870a4a14ac24c849f0ef624d4499893d0bd60b440a482bf12e209962678a15125d09260bd815912761a941f8822f126a142c1248536845f0fc40bd8505066a14dc1b684e703cf13ac194415987e212942ab8f9706ea0dcc3218443066a175c3778933126a106449b840516b21cea09ec0e902ee3d8c08d80d701b2121c254849d027a021c0ac81e70422112c35982db045e09941358ac28d670ba451f422f85b61acc11786a515ca03c4561444b85860b8c7c7422f845e27a41558ac30bd6112a359cab901e22b2216dcaaf01e22ad20f3c177140e2a9c5548a99155a17ac13586a5057e1cec2678aab06ee2a8a09ec13503cd03364898071002e004c00a80ab02ee00340668263027a0b6c4a289f3135a09f4142815914d21acc54442db84c609ec140828312de24b448c8957130104f606683150612098c4898071002600540558177010a003409e82db124224440438159011224fc4a489730e720ad44a08273147525ce1f883150d4a1a9c4a989510b66258e2a885d285b7098c042827d04ee0a1416d8315061228ea4adc30f06120a7216dc17705b6021c0ac8a6313521acc53242db931627b44fd89ef13d60ad435282db0e71255e0ac86b3856a1a9439c44a381160224492413d819a0a0413a827b062a0c24489807100260294042800d0022037c0738009027a01f463186b3051b06b40fd413d893e0fdc19081bd06e90336489807101d2005c0098015015a05dc0068011019a0a344a289f3135a3d8c0ad8487094612a45418a8909a61a9409e428d819a244c03880e900260054052800d0022046c4908087011224fc14689488eaf176429e428d81d2046c490828d0ead255610781dc8eaf2c2c0c48187046e083c3a6c2f106350a36074811b051a0fc418682e9128603c44a684990a0a0cd429b836d08823caa146cf75001201ec03e820f07420a32397c32106d91c6e27f8536827704ec22a46ef87e213fc079853706ee1abe24f832885530ff42ea422d8a520c6a09dc08b01123db2079c4db09ba0ca2066c0cd122601c40748017002602ac0bb80a5001a1abc00480f3125a021c0ac895f02760354552413b83160bc44b7891901ce0ad409d870d0d861d5c108828d147e1104221897304ca3d7c18289830d4e0b3c342858d12fd03ce154822b045a1abc00480cd122601c40098015014a00340648a4518c631a407982f10d6724a412181a118c11156498808712c50b4e3ab8304855308b418680cd00e20034073849f08aa319422082a900e2003422a80cd01ce2c3424f818b039a08b400980ab0022000c00082d303be146e29c8ee9038d115606680e7093e1abc06480a500e200240c5822d061a0c1c0748013002a004403e83f70642138c7c985371b760dd41b684450bae06c46d5825f03c60f34377422d8d5e0024066891300e2004c052800d045a060403d8b0b01d22aca116c00d00e2029435780090316085c14680cd01ce127c220832100fa2c2c11682a987e2063a116c071001a02943578009019a039c0c58217051a0c8403e80c918d2108c0e680130156000c000822d03be071c39786b30f0e10242238451067a319a116c0a501ce0c8403e8b0b06360aa40bb84550a3604ec7ab822c851b31945a880ce845b115415a8177014a110c190807d1616) (ReplayFast.packedGroup 6 0x68250ac33f076a0ce233dc5d90cf61982503c1df13e51b5e053800d0d621b5c03349ff83be06724fbc295101d25fe316896b8f6e1c6c30a49698ad21d5a4a6c2c103b9206608b80e0901f089c0e4880184561ffe0e6818a8fef0ed419e47ed8f1610223f4c33f071a0c923f3c40d1dea0cc23f0c22513ee03da3ebc5b50b6e15f23e5c5c10f8711543ae47c189ba130a0b9c31f12fd03360b980cc8dd30fac4b4417582ea1ba215dc6a305751ef60b98f5e8f6312444b547a58d46253215fc6a5057d1dce13a8a3e8c731a9431c46378d4a18da0a0c173028104fe0b9813e8c6b1a9431a46718d4619c2198c31d066102de0bb80b6816705dc05945c58d4e171208ac175022904460ba8110821f05d4087411382ea044a339c6a30ce519de35186768ceb1a8c33a45c18d4e17023a9c7b10ee51c663d88718800f1d4c003474b8ea61d2a384c7530e111bd63a986f48e0f1e9438346f38f4a1bca36cc7a50db11b4e3d286d28f031f843c047798fc21de23ccc7f70f311e463fb87908edf1fdc3b7400f901e003a3d0c80f0f411e7e40c879e8f671f5c3f447058fae1c123d6c7ed0f951b5e3f686d68f5720043e146d190021b423d4c7ff0fcd1e9e3ff87c08a731ef429c45218f6614823aec7ad0a411d6e3d585208d831ea429046bd8f4e1482182c75d06091ab63ad8304801f1b0400740078d7a001a206c6ad000d102618f840882e30c7c206415d82e2057205ac17701690cce18e833282bf05c40af496582fe25924acc17f12b1249e0bb8926928f13344a342c38d4e0b0a06bc49f01ad05660bd8158818b05fc06240bf82fe02fa05ec17f0179030e0bf80c2818305fc060414982f605220b6c17902d905a60bc816882d705e40b5437182fe0dc24fdc2cd14291c963fb872493eb08a43a381c88ebf0c142908a410ebd27ce2db85b48eab1d541824761860a1d843af47d58452072c3a3cf690e8d081629c8ee70fa907fe0ff830b0409079e18e81e68e7b206439e49ef94622b4c044890893db0c7435946df8dbe065a371c7a50dc527ae316861493d311643c087e10f351fbe3eb87ee936b193c402c7d7100926b618e833313533bd4396476390021d8c197c31d065d261e18e83330b46260c3b247b98cca14e43278f4b0f71260e3f687d49007194477788028d73001c35c8720930314e400386b90f7925fe3288f4d081925e611e8f048e6b1cd43288753101125de18e833312eb001c3b188010d591ade35b840c92e7090c78249719e6e072a3e9c8010fa525be044808b141525b629c8ef7065d25ae0b9826d022925a6010820900b610124b3c5f90a79259610c80c092c716842a1861292c33b940e2437188020884061436f86de14c41b8495f85a21a0a4adc3f709ba14da2e1c6a70b8525661ff80c092af180c4a9c4e50d01254613f85ff0c81253e10c81dc929b0af433a494b893214144a4c3f10a6d1cee290873b02bd251e0b982af024604fa4a2c5910651050e0bb805d09ae050a4a0c1730572016c0a1493f8bb6032421c841e8dd309c424a85210dd20442499c04d0709079e0f38194872305dc1388495072202d2497cf2303291efe3df853884df09bc0d449298742013403e46eb8f621baa493c20d07da02ca491c443064d24861a983248e271ec438949198bae14f2489c321076524467a885c4901b0d4c01a47f385360722385c35300651b360b984b70f3e1b34385813e8077036c01d47eb857a1f7e26c87b582e6050a3bdc17509b21dea393c7e10e4d1cbe0ba872e8df31fdc37c47598eb20c123c9c04d1e4110160ba84048f1f1be43fb86e68d931b243c9475190321d4237ec7b10df91e26027800a81f703ec7b1477b857a050a3b8c0c908390afe2f482be8e9b1b240ba86fd02291cee38a87a68e731484374c6f90fee1eaa363c6c70dd11c5640c87148e5f045424781428e47185c3a1871b90021faa386c1af03111c0678b82248d6b1ad400346ff822e1bb606381068d9f08ec0c446cb88860ca2362c36706491b0e36586ec8d673bdc29c44a38f6a14e2247c70d101e1bda22ac6c70fbd112e3f0877081ab03540054405816e0e4637386c50df2045216dc1810ab50b0e10683ed0b890afe15b867685770af426c86390cee1fcc159c80f10190a362ed853c84cb1b2c37f42638dee1b0c3c7842c8493159c78f4231881a08be00387890fae1ad20fdc7ff0d9d079e3918f330661060e1218f3082b711c419e415989c2052209ec5530c8904ee09d82b1055a26d209dc9b10576275a06bc3f70e5d03364fa814280e3005c0098015015602b40bb801112260334038826301ae04ec4908945010e022449f894912e604f44a581e7090e1264252894d12a603c439d8943129e09cc4a085eb03f504f61f8817b09ce127c0c7413b810a04ec18a8309051904ee13a80d7094624a422a813b010e03c44af8967093208ba09dc0d70946115413a8929050609ec187826302ee24b4493893b0d4a04ec499848f0bd608c41598923027a126449a8265057d04f61f8822f02b224d439d89368277139c13d830f02f605240c5806f0721035e0bb827d050209dc14280d702b6022409d8a6914de2a24352870112b629e209dc28504ee0a0413e8263094e036409d83f102b204f40c18a6d15222a3454786a5091e17ac26386b2827b03c453a8a6714e6))) (q (q (ReplayFast.packedGroup 6 0x431e26f8682a18b0bb434f50c3836209e40cf50c18426026406050bf894a128419350bd85e23fa285dc2ed0d3942e610a85d4a16f13f429b90b58932125c19350b39296141419384970a6d25261948389064a127c27f84db129142c619c833d12b713f44ad50af8b7215f2856c18b04f6061a0ddc23303760622855c0a7005142a61fe85d2a14f06bc85150a583ee0682851c187058e0622850c479020d427e1648080a13b142c34f4fe98a163fa23e3c62d0f8e153a7f3c4c11585256e24c895a8c373f9c30d853ca1370e741a7853682030bac080850902d9426610b82c10635425e0d8855ea12b06c40c3509395e642460bf817d035e00c2847c78d0811423602380069e5f1144797508b82fe05f401850898b2a165c16584e90d01421e1f985ad042a174a3e3c7690f8d42162848166a107125c840c5050a6d41fe2608388a0fb3b8c77a83310c1e065283dc04f0ada0e2283ccee90c363e02310c6211dd141de24d86429f2f0a0c7cb507589b20acc7aa867505360502135c26b0bd218d2837c50720dd41ce05090718a1204041758168a0df0bb4313869c9fd70e7c7f5506d859e1644341422184420312835c499094e041a834c5d120cf1a0c832c56920c71d5c342506188f20cf2247c48f022117ee2fd82cb0a7a15a4341505f898217841c48009083d41761d88324a0b7171c2da505989ba138c20f5057810201f410c80c2828b14ac0a284350fef0394070827d1ec50a9e36e891b012a1fdc07c42a5854a0c1c15349a993520cba82ad03114b5414e08f89d6a0a315ac29e41c594fe0712827c74b044d41362a68a7f0af9412e0d7819ea093068c0c4504787a20e2a822c1cf1fd9410e3db87ab157124764cf80eb123924564c980ed122941064ed8a49023a2b42501c98d1406048c4fe503f8e2604fa81ec1a30a9d40ee0d28192a0730a6c0e550378d7e072281ac62d0b722312819c47904b540c656f811d13cd4036022900ca05f0a5c3ea502d808e3bca815c6dd012540a63fa875a840b08142d250278f763c0c1125025808e024a811c3b50cb140862dc887e8d6f0c7c35b501f87a2407602780a2956b2ad404a501b94622874077892aa03301341d083868cdf19bc3af5017852e3c124b5c24712d540560d7803695a72b4c2bf50138f52128a808c765065d3ff67fe82269f1f068c7c7500f8ac614f2308c62d0c2140360a68094a0171cd40e55009900a1cc2803c1e50325401622a8710a007184c3f787ba94c700fc53146d7807e1b5a800c2971fff010c4fa4ffd9e2e102a7fdc62d0f6e1eac2a74ff9801a1aea28dc1e50a353fde1b983249feb1b9c7f9c6f902291d363a683049fe315943ab4fef8ace01341d383869fdb010c0e340fd81fa05a27f5c567070d3fa62d986a09fcf09e43214fe582920b240714fe3859a07727f0c2150ba13f7e0ff82010422067a7eec2ef02d53f6e24f8497066d3f661a783269faf16e4569857c92eb25d41974fd5814602747e9c21301893f460ef8a449f9f0dd47e6c52708fd25e60ef81c312f13f2e0cf818904e60ba412e4fc9830e06240e6822b1dcd2d065a0831a9f8f06c40cf4fc5833e077c11e87d49f8709140ca497992f206827e0c24b03293efe0e6818b04560e342bb8329084617d253fc1cd14fd3ef60d7819c9f77085c0ee4fb99e063ede12382289f6b0a0c3a74fb38ad22b1a7d8c16901453ebe163820f06353eb60d78186962f2c5c18d4fab96ae0c6a7d4c24503213e9e12282249f4b18b42f84fa3838e07340c381a303253e8640082249f3f3d5c10f83251f3b0fe42ea4f9988f604127cac44501c11d1e0c48187045607341128747038d3e4e10d85d09f1f08ac0c44ac1848a06540d18ac09f1b06fc0c44f898c56157a7c2c7ef0e3d2b0656081889efb19bc265875e9ef707340e44f79822e00ca7b7c44f06613db62e88f6987e60ce27afc1b103393d5e154821f0436061a7a8c3fb12c93d3619f844706752f8e35f87da97b72f6c14a8be29e870a547284f3f9c860a546e64f3386ce0c9a78fcf030d693c467248ef7852a374a777c2cb0d093ba613c864087970f2c1aa83389dcf0724641c747044d09861a9833a84bf0984184825e98df198c2f74c6d886e0c9a5acc38d06512d4e225875c961b032420f4ae586a20c92571c6610d0a0c1c3504ad38f92128a566ce0f03c63412564c0c908412b1e2f0853c958717842104ac1845608920f7c3f90ba106ce185831503de06cc12e819a957f1da41984abd852a390255cc5b90a992ad6371873295670d4c1934aaf84e21d7a556c34d06712aae1a88338955307a40e34aa78496065a552c91b01f11fc638c83048fdb1fb43f84aa383c6065a54cc7810eb92a461a8833a951f0c9c192849709c614da546c49b0c812a2e255817095130cfc543c423064d2a160f181c695070d0c1984a8184761c3253cc1cd14f229fe0d1818694f708f40d1819e94f30e342ba8325067e153253bc1af030917ce31685f294eb1fb429c4a73864a0ca419f8423066229c6796840894df1aec3a4822494db09d412e4235846a3dba535c237031529a6329853c94cf07bc0d5819c8e831ea43a043af875e0ca2532c441065107860f0830494c7029c0334a45847a06823fbc4470fed29060fb819c947f0b3c34247018e02102251ec1df038d28ee11e81cb03be) (ReplayFast.packedGroup 6 0x2684294816f061a1d843fe87830fca18dc30686a10b3a455c7a989e30b52277427d8089077d0a2e138849505161a8c0bd817f11be14a40b7853506320c342ea89e3041a0fb43b083050ffa1bf433386371ea618342ce86a08ccf205c33180b10cce19c43168ba10ea31774336c56d0cc1199e0bd83190a6a17544f1854113b21ff40bf88df07da125413886a302f226840b785712082199c290866b82a20442333c4950a6614a40bd85350a5e0c3433684d121ea277c30683210d420ecc1b5804d079e44c2145c529061a1a74351817b02fe237c0b785350c1a0a2c29f86370ffa1d8422dc209040e08344d989bb13c616ac7c9428b8c1a02c45d186a302f605fc46f816f0a6a0c642ea8b9f13c608342a185730ec226bc4d987fd04d606044df424d8cc614cc2948317061a0934350869d0c8215a42ec8660849b0ac4351817902f6268416c817f11be454c058816f0a6a0c640be860d0c3e18744e2810901d6099c5a586870ba2278c10682950eaa1d4412640b18a520c34323869d0516187c30e80b1053605e40be81090a5e0c4c323868302fe05bc0bd8535063228cc4858adf13a225ec56c8abb0d46136415e80f1091a13e413382dd168619945a3863b0baa2b6c10683ed0ebd02c63238529061a1a74306869f0a5e0c4c341817902de05f425784b309620a4c17b89170d4602c408f82fb203628c4246875b0f32116a058c6a302f205f4084817f02de05ec4ca88d91382273c075826705ba123422d8b430f3a1e5c33582650eaa1af40588112852705e40bd8666851714bc18986470d0605e40bd828b0526199e09481230c92269a149c6470a520c3434e860d0d3e05fc0bd90530526199c17d811f11b20fb41f289d30b52272a333c2f7092a09c429783130c8e1a0c48b86a3096212bc0bf816f02f614d418c90290f5e14fc3fd85d50c6a199c3af87f9023e236410689d28ff305fc0bc88e5041a28d2149c52f0626191c341891705ee14a4186869f0b3a1a7430687f90525414e0bc817b146e047c4ea491782f205ec82947f982fe05ec17d811f05be23644db83ed0b56274a17dc17f02f223941f683e5146a16a451642f782f205ec0be8917023e24aa149c2f905ee0bec25884af02f205bc0bd85350632125481487af0a7e1fec3f185d50c6a19942e08a35023e274a145c6470a520c3434f859d0d3a183429783130d0605fc0bc816f0a6a0c640be87f90baa457c1458a3312162b7c4bd8add15b61a8c15e8271092a08341f6915b04ca1d840a78110851705fc0bc816f05160a4c8a9811d14b2296c477915d14ad457e0bf816f02f605f44e889e713ca237c48f89e305160a4c8aec6a304e2125410683ed0ec2456e3fe87e50c6a19942e047f98c8e14a4186869d0c1a1a7c29783130d0614fc14d87f8a2b3279408e8a58a2af16740bf817b11be1e3c1f289e30b5227728aac11d09b2296a8a9c17902f605f449b811d123d40a63528271092a40a431b47f98b3a05fc0bc816f02f605f4519890b15be27444bd8add0d46136413884950c6e1fe43fd84550f1e2b6c2d48ad509f60f943d751518a6a0c642a985d4a29f02d436386ac8fe303ac13387f102bd414e8298a38a29b0e844a49018a29743c429b467b89ba19ea8a4c31f1809451e18f8e8aa19744f48654a85808e2a12097c703025d45160f485a28c031a744b486a084ff09fc3008644a2870864062443f808a001a21dc43b087e14da8a0c39f071144fe0248006a27b0cec1f8833c956b2ad40e5513b87120fbc1c551398aca176433c8660a26f048c113513589ba0c9c1fb90b6a1070e841c24ac387de178482c85e11586420c20f5133885e0c9a898c56b071544be7f584ff071144b677689830cb13c7618f8f1ca2570d442ae512988a605ca893c17f02f601f2819c31702f20c340be810320660412892c17f02fa00ca891c4531e31448622784511691447e22882431e3144760bf81790139446e0bf817922330f4404e5117867e00ca88ac17f02f205ec88a511382fe05e40bd803d008e444c02480431616445603e83770139444e0248b22a2231994569510f82fe05e404d448f82221be43ac42f585ea0bdc24787b4a21b0af4339510b8c9219ca884c3b50139441e21180e6a1830fd4860427384f609cc0cf510583b6062a881c4b302e144061ae8338a1ff00c401b83ff12c9234647680eb11a143f613981888f1f08341f685c2890b09c424a81130f1e02d2240c4850a4a120287dc49908f543e604382df02bd43de1f484cf0eb543d61388634a1e712cc20550f1893e125c19d41d383b2075418d40cf83a6033a877c2ed0a0e189c3505073a0e60cf24abc2cb12ad17e61cf8567064a0ca429e85930b2e0d3c1a684e50bf2076429b8681079a195c1c140d181a20202876c04f07a20e1a875c33521660c9427183269ed342a47b485d285530aa47b485d4a1d30ce419e849906e9439e10a908721520ce24a2c9450c1543962b583d7070d18fe24d863ea1c707ec01450e184a6068286fc451081143360d78fad1f7a299c0c481f5219a3eba86ec1b121a60dc405f83ff0ab9436e0d890d3030e0dc40e9855d07fe030a86cc3f91fc1435e0638102a1ab0fcc2e650d3835e3d7c0c48fad21a3067c17482731f5d433686690cf84ee067a866c03112b24052865c37506754326179850f02d5)) (q (ReplayFast.packedGroup 6 0x1444898a2883db05e40bd8995057a07b402887de83db14d429783b303020c842ae41a982f205fc47285ed142606044f8801f04da06a20c8c17902f62654189852f221a28e434285fd085a28ba0a9c15302fe05ec126811f11b213d40588533062e05e40b78535063206444e985d109f216a42d38725136e272c05082dd122e081c04383e5165a2ccc351868712d22cc43208b2f20a618bc318866e8323054c0bd824d023e0bdc05885330a520c5c0bc830d02fa064415b81ed20a6187c30089c1021203ac5a5868708b507b62ce817f02f6047c46c89b7010e0fb410686a7108a049c27a82f702de125417c87af0d7a148439f87e30e2a1b0c0f685c321f202d42a180eb032a004c35c42f982f60c4c29784cb13ae180c34142b7849a047c0bd81530a520c3415b419182a6093408f852902f60c340c882b78d421a7c30682f920a60adc26589d70c07195416e42b7849a0bdc24a827102fe05ec08f88d907da0834353815309ea05bc189852f20521d7c3d785430ff626ac31a85e50d0a245c09d82b70bff06044de42f98a520c34350817f02f6047c46c83ed041a1a9c27a82f7062e05e40b783130a5e0c640be861f0c02270408489cf01d6099c5a1848d168a16e45a0863b0d0a2d1c7be8916832305fc0bd811f11b20fb435384f505ee05bc2ce85b10b66272c04482dd0322414c30f86011382273c075848d0e75064624a819085bb05ec189852f0996131c4eb89cd04df259c342419182fe05ec46c83ed041a1a9c299816f0a6a1ebc35e85210fc61df436185c3078202d429f8541065600441b989c682a705fc0bd824d023e2364422812705ee02c417c8153029e0b7c16e89b7138213e430f89d320a60fb4242801f00261aec4d58721033206443018b710d0e096a126c179049a28cc3358adb04de0b7c27c8a9c84df05ec12689d102f228cc29a83190cd62b6c2e8872520620af426c817d12f609bc56e849504e217fc29a83190ba205fc4858179146605bc27c85a9153a2b5410384fb07ca1d7a392c3130a5e419a335c17d049a25ec1378add0bfe05ec4e8817f121605e4519816f062614bc0ab9031091f0a2c3414175803e060453e4157841a125413882bd02ea055c0a8848e82eb0af426c83ed041a1254138875f029e05d2137c5ff049a05f44bd826f04ce1d322ffc24d02f228cc058817b062614bc3518aef20621954831426f849a1d542ff826f02fa25ec0bd89d102fe242c0bc8a33016214cc18b816f060a0b4c3ac86fd05661c943358a7d003e1ec456b87270c8a14fc0d4466b849a1d542ff826f02fe242c05891510cd60fb456d475582f228cc16e874d8c3e2aea2ffc17b049a27440bc8a33062614bc15a82bd156217fc818466b82fa25ec0bd89d102fe242c0bc8a330a6605bc18282d30dfa0acc39e8acb1f2e1c9c56b84d3092219ac3af473d8dfa124c33347278bca17f481884d90ce509be0bf890b0416083453e915115b509360bc9153049a0474137848d092a295452c86018a6614a418b830d0c3a116e300864084df05e4126811d02fe23bc157915302de116c4fc801f041609b439e8a570d4e0efc16a8a230c3e29642a1826d0416007c08a86fb0e4e09ba1dfc26d077d1cf60bf817911de05bc29a83190ba216a427c8a4b0142282c1f2896f05ae2ba48a7445b82f2093408e915308b6099c1388a230c3e29622ffc5ff0d09187e2998529061a187c3008ee888b70a3c22d425b862e0c3412d460386320c340fe428b85161a1227cc535063213e222dc24d023a05fc0bc88ef0a6a0c6422d8207041a282c52b84f98b56174222dc24d023a13e40bf817911de0abc8a980b10a6605bc3b08759102e1be43338a4308b6286c3018a591f2e17942ff91550ce6296a301c24d023a05e422d8a1b22a605fc477816f09f20abc3ac86f90cce290c3388a570ec21e5440b83130a5e1cf434285e50c06294c269842c88b705bc126811d09f20abc3ac86f922a6116c08a473d849a0abc08e80b102f205ec8aa8a5b0f4a19cc2f485731436060450146718a6a0c644c246678042045227cc1790d4e1a9452b915114b1116e0bc824d023a0c4c29a852f0632116c35386a314ae41a452d445b849a05e408e915302fe23bc0108a4304560abc058853302de05ec29783050e26050c820845b14a60c845c8856d0a7a1d5c2f0844488b705ec0be9106851311440b8424d82f60c4c297817d049a279c34282890bfe17f407343bf803e082c3a642898a5e0c4c0bd824d13ce1a140bc89a1024a0b648a98535063227941388495077e17544f1845b055a0aac14489b3137e06044d7854316f9116e0bd817f11be0fb4106849504e21a942f2852902de0c343b08755060a1ff43f287150e7a1bac31c90f50a82150c30689d90d4216742e0845b02f605fc46f8179134214cc29a84fb09f205544ee89e1016a0cd431bc01106e5116e0bd884d0f7e14a4186860d0d4216740bd817f11be08340bc89a11e6a1afc22d89bb038e3fa40e789dd0112249a22dd0f9010e3f040f643bf82f62794352852f06261a0c34285e502f2268416c817f11be05bc29a83190a7e25a431c85d10ffa278c1068761055a0aac4d982db137d0a2e294830d0caa2464300424d82f205ec4d082d902fe237c8a98535056209344f2828b0a7e116c24a82710d4605ec0bf88df02f2) (ReplayFast.packedGroup 6 0x282c0f0c69d0b6224620d4c17901622d945ae81410cca2d84294817f061a078432488ef03221a740d48a4a83c305e40588b6516ba05043328b610a5205fc18688e5032228b434e81a98b5e24620a0c17901622d745b2852f06261a0c0a9812b15d6296c51c84cd055e06a4148817902fe23d4106886902de0c14389814100b6017456941a982fa05e449e826704e2289c30f8a608323077c0bf8179076a06420a9c0b102f205fc18985350a5e0c640a9868316ca06a42e881e111ea13e42d482d7032228420f0c3190a6a05e4297831302a61a0c0588b65035217445ae8529061a19945b0869d0b4e24620d4ca3514ae192452f4153825605e4058830d0352054c27c8a4d0b6607847f44153835205e40a98a0903da28320a9c1a9025602c40bc817b062614bc0be824d0ad2096c16b8a5f02a61a1216bc1790b521c94528425b8ad21a1c0bc8aeb0a660c5c0bf816f02fa198c26c82bd0cc2176432082d70b5228b449888eb04b6293a16bc2bd09b205fc0bc816f02fa24e451a88f114ba096e16b820704e240fc182424d835204ac0588529061a1a840f0c5dd03c2198c33641e196ba2d7c0bc817f0a6a0c642e888f102f6167c3e887c90af215ec1c6805d039a020c58541a9816206a41da817f02f214d418c81e10ba213e40508b23049a23d40458a10849b0c4c297906483c30ed40bf817911e2297c32a81e1141a0646050819083c314bc189817914be1a140be8b5d02f6077c0f0815316bd07861da85a10fa21f242bc838d070506a6294830d0cc609bc33183b5016205e4299831702fe1a1c2b48b630cc217645a7864103522c8c05084f903ee2d3412d8245144906a60bc80b102562bac0bf81e10352239451a808b09f228120f0c17f02f223bc52b84f912dd06a615e84d902f205bc0be84f3035207841f282db09f224941268a0e85b70af426c817902de05f449c8a5d049b12543608f55027d07860bf817911c213e447841a9857a05fc0bc816f02fa0b5c04588f3119609c44a3871303c104ae058817902f605fc29a831911a604ac4d185d109f216a40d4412b82f205ec4d08995016214a4186812b049a269c3248b6504df1d44350426b83be026a126c3130a5e123a095c17b02f204ac39289a68353263c050899b0323022c59141538bf606a2095c5b702f205ec4d0899501622d7429983170cc619242b98b65131a1a1c2b4866116c617643208b61134a17a4316899102430b6c5ad40b185f216740c8817b049a0484094817f02f2048c469815313460fb4353816f062614bc22d80b10f1e1f8c3d784cb098e269c4ce86830d0a19544b340b1849a0484094812308b60be40c8817b02fe05e4469815313460fb4353812b016214cc18b816f062614bc29f826f0c1a1a1c3418ba3134e132c15885730d821d6c50182b30fea19cc2f28645134a150c135898b03022642137c53f02f605e40be890f0a6614a418b83130a5e0c3434e86430ad2269413885c30c62132c26389a704de2672318c45b02f605fc0bc88d307da1a9c0be890f02de3fcc3ad45c382f605fc0bc88d302fa243c41f862e85f30be429783130d0a14a418686a10ea21a7a22dc17b02f205f422d890e85f306440bd824d024204a40bf81790246234c0a989a307da1a9c0be890f016205bc2f282f9134e132c1588673102a1ebc22dc48d092a267c30089a485f30c4c29786830bb2195429e41a992ce039a0c8c24d024204a40bd8179024614a418684f1133e116c0bd824d0242048c0948179062614bc0c882b10556269c4c885fb0d090646090824d0252048c0bc817b09e6266c2d9898f05ae16740be890f09e2267c30089a504e2144c0bf88d302a6268c1f6820d0d4e14cc0b785351ea60c1429f85410dfa265c19a8373002204520a9c24d0242048c094817902f614d418c85d102a613cc2d4899a82a709340908129024606440a9817902f614d418c85d10e4a269c15884cb0d4605fc469817d121e02c4299831702de1ebc290881504ca19cc2f281a9132e008417c89a522a2190401c868716090be60bc817d02f6243c1388114835306440bc817b02fe234c0be890f035219c44d2898b04e2007c08a419182f205f40bd890f092612544cb81a91349054e0908179049a04a4091817b02fe234c1f281ed133504860bf817902a6239409083ed07ca28d40f68a2c82430be412682f70322414c24a817902f6054c4ca84cd02de170c2908271024205fc47288570bfa18be00989808bfb099408a45c3849a05e40a98529061a13c42798a31145a170c2d783cf0bfa1a74301c6230a7917f634385330a520c4c297847b09061784065866104de107a2e1c529061a116e350869f0c460b762b6853c856f2464342866083db14d418c85a90ba1064617c817902a609340f682dd032213c415b42f982f2054c05883130a5e1a8c577828b14710b760bc8153049a0bdc24682b78c0228c20d4c535063206a20f6c17902fe239429a831907da0fac51a8a29035315442ea4191849a05e40bd8153132a13340bf88e505ee05bc29a83190f5e1b0429088150e523d545238265032228d42ea91510aa227c4514826d0ccd0646126817902f6054c4ca84cd02fe239417b80b10a660c5c18985350a5e16dc10681910bca1a1432289170a7e1e942b885731456280c0d48a2f03da284c134877b0cce)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc299831702de1d542248aed0c8a14fc27c8adb027a154453e8039003e2c0209fc17d12f6099c138813f0223187c14540cd82fa25ec0548533062614bc2f2814315be1a04066826704e204fc83c828a819b05fc48580cd152a082409b817d12f605bc088851d0a2e12544a0828b0e261d54182411181520c4c29785e502862b7c340856502fe242c0668a9502fa25ec058853302f205ec3748acb0222135c269904115ae0c845638444822305fc485817d12f6033454a86e91596016c10485e5026e05e451980b10a6605bc4a0872f0e1e1c4c00f86f914fa04447cb814f05161a94182414382fe242c0668a9500b608240be897b02f228cc05884d902860a2c24a82710f7a053c17a41438bca05fc48580cd152a082415c8adb0d4604dc0be897b0a660c5c0b786450eaa04f42a88a7d159609b439e8304819b179409b817f121605f44bd8179146602c40548533062e05d416a86a309b20484180820b041a29f456d813d0b1e0a2c568849507d201743da80cd0e1e054437c8110824305d416a84d902fe242c054856f05722b6c2c78ad107d20174090817f121602a40ba82d505722b6c2c78ad1026e1c440a142b98d4604dc0bf890b02fa25ec0bc8a33016202a42b78533062e05bc0ab828b0c8a1d5429f82c30fca1d8415ac2670c3e04fa0bac13702fe242c054858d0b222b6c568805d09ae05d438887b482eb05fc48583ed015215bc0904137816202a417e82ff057204dc15a82bd152a2ac456f858d15b605d40bf890b07da05f44bd80a90ade14cc05b84050dd6124424a87e315ae0a2c2e2853f04fd05d654a8ab102fe242c0be817512f513e610683ed122112de0bd817f11be274405880a9041208344d9858d05f1123e1f687c3058511260548393a2720b5a17cc17902f6278c08e8a5685b714d418c85d70c76403c2e942d78a520c3434f869d0ac62462145c0b105162b7216ac0b102f205ec82a428b82f205ec8ac413f816205e40bd8abb143a047c4e040b1815202c41458b0b0aca04fa148c04d07110a2e05480b1227215941458389070600241488f80856f0dac01942918a6614a418b817f02f205ec1898319061a05f42f085dd169e3eac5b1829102062cd423f824708a62b144e1805d120d0a4618683170a6614a40bc817b0a5e05f412e810508f60cd41928f94851702a41cf8b5084df02a4126c565032319840c1c56514d1054e0ef80a0816309bc0a98b65030602c40bc817f169e0a5c519890b010e064459183d715a902c60588a9c82a705e45b280a904de158c294817f061a05f40a9869d169e0a5c472853d0c4618940848909120a03c459a415384de060c0bc8b65015214a40bf830d0d3a054c1268b2307ae0282126caeb0ade403c30c8b4f052e16740bc816f02f605f4502895d136e13d404484cd153616a4126415382a6403c054415382f205f43118625169e042414b8b352036054c0438b2284df14a4186869e84d70f5c898418382f22d94294831702fe0c4c18c830d02fa1a7c34e85b10b66060c5918b4f052e14f42ef86230c4a3eac19e810913de2d542288b348307077c294830d0d3a1a7c0fb8b4d169e2d9414b81830b6214f20c1c17902fa188c312810903062cd212dc20d0b81093654f8aa1092a07b610683ed0f95078624a8aae8353159c29e415d8ace04fe02683a7071104863bc839281630a5c5a740a9815202c40bf817b027d02a60bd80b101520c6418981dd16ba2c2c0e7817f11f223fc0ae864711aa0abc266812109ea1b320aec17f062614bc3418b650c922402054c0b102422d740bf817d015206a4026804f02ba2c2c5918af5039e021c044803316a23fb419f870b0e5a1d8c5aa41a9871a0c341c483850ada15ac84e415d809a013c58580a7164502a60bd80b116ba05fc05481cd039e3e1c58540a982f602c40bf8313063202a40ee813f92522d42054c17b0162048409f8b0b008605740548877039226c439980550d75057609f8b0b008605ec4d9805502ba054c7f6873310fa1aea0aec17b1366015443e80431646021c79b8fec827f05fc0bd8f868153048427a82d901622d74585804301522c8c0ae87170f4204fc7a48153809e05fc0bc826a827f132c32484b6815302c45858043024213d45ae80870152071c399872b0f161f242bf8649027e15b45b24141837e061a09fcb6515d60c5c0b7831306320c3433184cb0cc212dc2ec85e10bba1e7c5b08fab16c61af42128449081104ae026912682430504090852f06260a2a090c1410a520c34137812b02420abc0a0815302f202c45ae8aeb0a660c5c0b7831306320c340be859d0d0e15a45b186610bc217647d5864116c20c7c09f8b5b0c5a16fc2de8a59127613343db871b0c26184416a826709e212343af413f861a0c4c18b83191f560c7c5b082af0b6e05fc0bc853f0ab615640f081a914b223cc266878f200a04fa0f0cb4f045606c45a68245204d06a60bf81790352296c47a878f0fc61c4c4a341a98a6605e429785710bd2179c50b8f91143104860a081530b6e05e40588b5d0a660c5c0d486870ad22d8c0f08a390cc215cc2ec89fd0c822d8451b85e90c5a048450941e18e4a06a60a08529061a1a842b685dd062614bc15b41418a520c3434f817901622d945ae81410cca2d84294830d035207b40f08a0483db14a40bc830d0c92) (ReplayFast.packedGroup 6 0x1b9c37586f90fc6171451a8551032228a2087c3ed07d628d42a88a28816702bc05880a90ade14cc18b817f02f6054422481110c8a02cc0ba82f711b2043c0d383ed07d6274c2a889c6834f05fc0bd88d91356007c10581a70169043e0bf817b11b226ac00f826d02f2265418b85330c8a14fc2b78085029a02244e5826f13a60b0c3f186fd021d09be294817f0a6a05f42a885c700720f7457981e188f20cea0d3c17f02f623644d5801f041609b418b85330c8a14fc37386eb0df21f8c2e289d30aa2271c0c8c493022905d618b8533015e1124322853f016202a40bf817902f605f409488d3121e262c136820b003e05d44d185510b8e00e44cb8aff09260fac0c88729034e07847fa80b483c306340bc817b06320c3404281eb0406263a0c8c17b02fe05e446983eb02fa243c24985290a6a1bac3a980b50692021419583b707ba266a0bac17902fa05ec05880af0252243c0bf88d3003e02a42b782c30fc6116c37e826d022902ce05880af02a20c5c29984490c8a14fc054856f01663e5c0c8817f02f60bdc46c89d302ea271a0c8c3170a6602bc22486450a7e02c4054856f02fe05e40bd817d0252234c48789a3132e05d61f682c3092600843f18753069505460bc817b20a604a44d241118a660c5c2248640816714cc18b817b022202cc4ea4111815e02c4299831702f205ec09489a50167112409e40af816202a4299831702fe05ec05989d111be0444105820d135e0be4057828b027a154c16d8642815f02a40598111016205ec4e8817f11be083417c80af041626bc10389bb060205e44d0817d123e0c3424a8151022603a40758773138905460598111096e0b540bd817f11be08244d980a90162274410682f90b1e276c26a83e905fe0c0c0bc89a10ade05bc37b86f905661d6c33a84fb02a22772092c14d02aa1ce408940af82f605fc46f820b135e081c4dd8209136605f448f83170a6a0c640088021015e02ac4ec85550382174c0ed81f7160d04460bc817b016626840bf88df0222021404380891376277418c830d156d044608880a9062614bc092864702bf0b5c340412582fa05ec059891f02fe237c0af89d1016205e44d08125109a004c35d817b0166213429c415f822205d40bd80b313a205e44d082d902fe237c0548533062e05bc05a86eb03220784145864102be254489c89bf15de0aac18241e182f605fc05988df02ea05e44d0817d123e0c5c186848501d203ac12e89c4832305ec0bf80b311be05d405a86eb02f226840be891f03220a2c24280eb01da271431389e0832304440bd80b313a205e44d082d9015205bc0af8191060a0ab44d98587055d0646054818315dd057e0be817b0166247c133861f138904460bd8179016626840bf88df0a520c340c889dd0222021c4dd85b31fd21a7c2ee826e822302cc0bd819113ba0b5408884d113be05e405884d5208214444e882b10d4605d44d082d902fa247c0bf88df02de1fc44e2861f051609c435683050d8e1c6405a815f0022008407689d913c20cd406b419182f602cc16a811109a2277c0bc80b109aa410428889d105621a8c0ba89a105b205f448f817f11be05bc04487f1138a187c14582710d5a1b1c3c080b5002200844ec80d706560eea088c17b0166274416a82b10d4605d40bc89a105b205f448f817f11be05bc0c8815113ba022427d87f103c204420a8c6470a520c3405880b30d3a183434f859d02a216bc8af82af8c3214f20c8c17b0166274415886a302f2268416c817d123e02a42b7816f0cea205c3b0826704e2044608889c482eb05ec05989d102f2268416c817d123e05fc46f80b1015215bc299816f0a3e14641f483ed07ca410417c89dd0b1e16042c582d50276054433a88170ec209b41338271135e271414585530c350546294830d019b191c2d4869e816702c4066815102ea0a3c059417582fe05e405880cd023a23bc054817b0d4e1a8c17c8a5b0b161634524808300ba2b9a0a8c17f02f202c4066811d11de02a4294817b061a0824103820d1406282c17c85830b1a16ac34f86a10287177433040b382f202c4066811d22a602cc246849514aa180414540b382f202c4066811d22a602cc13382710222288a059c17f02f202c4066811d11de0abc8a9816f0d5a0b4c18284550e7a05441df80b30162033408e817913f2290c0bf88ef015215bc29a83190286170417c85550ba616a42d5896f1495050e0548529061a16742b3869f0d4217740c840b382de033415782d302a21d8440b86ad08aa1b1c0bf81790162047447780a90ade14a40bd830d028602cc288805b00ba280c82085910b1e0b5417c867504b6191c0abc59d0d3d05460bf81790162033408e88ef055e02a42b7817b07d20fb482082f90b16163c16a8a0300b641d2066c0a9072603320a1c6ad0ebe1b1c09c80b2819b05f44bd814305161a940bf890b02f228cc05880a902de0c4c29780cd15b6055c56f813f83061a02066c179146602a4294830d019a0b7c54e85ab026f1a7c35081218bba3e02066c17d12f6050c14584950d4a04fc066813702fe242c054856f02de05ec29a831902a214fc2e981750ec2048440b8a9500b62c6c041858b05aa136433b417582fe242c10385ab15390546352856f057618e456f87fd0b1a1d841048a94828704fc066813702fe242c0be897b0152)) (q (ReplayFast.packedGroup 6 0xc4416482c7018601ea247c6650c9d123678b8408890b02041fd807a85730e6c15c445b879a25f222ac1a114da0672224c1b5033d1016316896a87d31efc78286bf14750f061c5913b21010efe2818166872b0a541c9cf1f044d05b6177816c86bb05f40bd80de86070cd4181835c8723084c061435d866a15841f985ad0ba10d2e22e835906750d2614a8ef8860b0bc434f4303842a1582180c7410be90bfe14d8ee085fb114414542fb89b6138c1c442f9879e0cf217bc3cf05eb0e2c858838685bf01341e3839b070d0b6e19982d9876a2a2c1c542d781923f9a16ac4c102be2b0c1c542d3888e0a2a15fc35d06750aee315862885730e9429b42b58986015a159c95b07150abe7ed84448557127419b429388a244fc847428f809227da145c31f14e9022e248808a84ff011c55a4271809a45320bbc17721ed09be84890cc84db43740bf90da84cb0d3484d426392920e1a12dc4930dd1093613a90fc84430e7c897420b80124452104c04d221d081e0068a6283db15a47ac41a78ace45020c8c3632265060e027911882eb0134841416f8ac6416a0afc56d20fd05462b6905e829f128413f4143809e446a09fd09121a504f62528f968277126c310413788020882093c4e920d90496276895e824741f42a74113889e29c2088c3f50181043e16784e50d0503362e3855a8167115c19840b184ae0682057c4df0d0102a60ed818680af14a40bc817b061a02a42b780b1015e015c0918129019a02cc288851509e6266c08789a7056219d4409845502221a7c3508565028504460bd817f02f2234c2ce85a904b6268a087c0a903060c4c297815e819b0c4c297864702be0a4a059c0b100ae0a3c0bc817b016202cc0578057024605f4094890f092a05fc46986a5015215bc294830d021e1f940888a03055a08240668519099613244d389990b16268c2e0859d03061a7a066c8170ade05e40b7817b0a4219d406689a6822305ec0bf817911a605bc088852107d20fb44cc858f134504460bc817b0225043e05980b1015e015c091817902fa05ec094890f04e205fc46986a5015205bc0888a03021e044e26584c9134e16444cc410f816205ec0bc80af00ae04a40b780b30d4a048c0bf88d302fa243c138811114061254054856f0a520c3408789a70b0e16344d181ed0b3a29a434f4111855a08243b0410f816602c40578057024605e40be817b0252243c138849502fe234c35280a90ade05bc15886750ec2205410682090f5e268c50183e90b1e2662066c17b02fe05e446983e907da26642c589a28117098c08a405781520e4c05980b1015e0bdc13884950d4a02a40bf816f02f6022c27a811f11b203344e9820d07da015c4d8810f026e132c26489170b222722087c17b015e02c4045811f02fe236442281270c5e0bda02bc17b015e02c4045811f05ee02a4189852f021e132c26484c7095a245c4e489cd0d02161409280b1015e022c08f817b02fe236406689d307da0834422812701660bdc13884950222053408986fb0d8e02dc02b8980824b05ec4e4817f11b200844e3853d064217845c4411182fe05ec46c83ed041a0e42087c17f02f602bc058808b023e236406689d307da083442284f5024e02cc17b8271092a1a940b785210d8618bc09280b4819b05fc0bd80af0162022c08f88d909ea02cc17b8271092a1a94054856f0a5205bc186813f019a26ac087875d0f5e1de440a814f1362082409e89c90b16044409d86470ebe0b7c34f85ab136d053e09f817b0ade163448b82bf0bfd04f60bf817b11b2017c1ca4111827e15bc0bd858f0b1604ec33a8916821f02bc058808b023e05ec06689ab02fe23641f283eb1396271c2aa8110819b02a405880af023e04fc0bf817b11b213d405982f704e21254352852902de0c3409e83e51396033408f817b02fe23640b782f709ea04fc09e83e91392162c48b858f0276007c105856f021e19d40a788110df2044a09fc17b0996132448b858b139104f600f820b026f049429086c30169043e0bf817b11b215bc0b7851907d227242c7858b0276245c3b088170ce9022e0bc817f11ca02a429a831901161fe41038a05026e16ac2e9408b815e05e40bd8995099a05fc47280b301620bdc13884950d4a02a42b7816f021e022c29f8137091e28d209bc529061a171c09b408b82f205fc472853302de14d418c813d146a174c088859d05f616ac51686bd0a4228143be82650bfa022c1e0866700220cac1b98a28827b15bc294816f061a07b42ce8136821f05e405880af05ee02cc054856f0a520c3428a84f309e228b4518810f022228d409e86a10d3e188c126413d82f205fc4728271092a14cc29a859d079e096c3f187e50e7a17f431b8a28822314d418c85a90ba5043e0bc84f1146214542b78529061a14fc08785c5146a171c350869f0c463e02087c179096205ec4ca84cd0ade0c4c29787dd05661e9409f8916816702bc05880a90ade14cc18b817f02f205f4059811f024623944958a37021e11247cb8645027a28a429f8a3505861f8c15a873c821f02bc05880b3023e05e409180a913e20e4c05880af0166048c0be8179023e24ac0bf88e5003e082c51b80a90ade14cc18b817b0c8219140878111016e016c02e8a0314561624157411182f205fc47283170a661914087853f02fa24ac00f820b04da) (ReplayFast.packedGroup 6 0x111c2218225173619043a1871b13d62e641a89096854314a41504991818e40ca4a1c17f02fa00c4019836703cd23de0bc817d018e11e4082420583d2081200cc45108ae2e7200ac17f02fa005447b8013128500560bf817d0032005446741e7862e05fc18c817d0346070488b81e6931f3b94551498d84862dfa4c5c4ab12b9261e0bc817b1372021c4cd49858bc23e024becb49166e091459c497b820a103c0704333876e0cca4bcc23b06b925d61eb81fc92df0604018496d829a28124b0c05706260c34151495f89560a1c02b495d86260c344a8c29d00ad0ebe4a483af1fb214da4a4c43d088214da4a3c2831283085c0e0493d8a0a11fa10cd0bf0c85084610881a105de0c6a0dbc1b7043200e249dc64320ee128420e4211833e08440d04939843a0312498c1810c1124ae24b84e50a6d249e175810702cd24961658680923f1bec35049178ace165a13bc2171fc5086610c818681f709dc07d4913852a320c27c4911863e1aea487c1f521c1242e08b90fe89230c7c00684909213037c07184e70291135622784d481f7127407d490589b6140429b473b808a1cea480d137081523fe8a583dc907f0bec41f43f387e616b47f048f98fa61692479c0f309851206240847f11e3126419c45898136162404f44ed89da0522470c1170209237e2ed841e91b308943a18ef5016523562e3887d8b2e164c426c2cf12a520fe24b83c0902f136c24b84fd0a6d204e193832912b6107a408c3a106491ff60f181e91c4d161618f858485270c74149471187e21c42269c31d0d75022e269808a84630c7c11847fb863a25d216ac56d05a91fe689a8328828b03240a242218ace088216fc56b05bd0aae25382aa8feb013417b475183161d440c34517848e145a154c21f05511fb610b82cf03b903d63f680f48fe70ff47c947f1876a0e0a3f6c10d01c11f962b687568fc73d8c29581488fbf08ac07247d1895644c23e5c3d106790ace02782b28f87171c2ac40d1801203423b3c7670ed63c0c3c2cf351581088e227822289b3113c26c45178a2e3eda246cb970d8e3afa111c48d08121e143c68ee30e96088c7d346158c2a0cfc7c447bd9de23c0c40746ad83ca0712111c22b04461ab2246c44f091a3c2a0e2c7b50456089c3a187451dc63bc40e281928f6b06240c581a3039a25840c947b18312062c0d680ce8f5f09540f981a08f4b0fe43ce47a18abe1e7610f85d08f2b113c204478f84761dee0d881888ef3113c0b9466b8bae4142327cf03100a089c335864e8ee7091c891476380921fca3b0c5670ad617423afc1db1e891d7610e80c28eb3141c34c4755818e2ce23a9c5c70ab903460ed9105074e03423a8c22b03463c32378c2f30d4104a622982470d6a08c43788f0301f204a47db474d839a165a3a0d08502ce0f3419e473f848a3c4a153c14d054d1cf60638bd68e770534099473985023d8a2fec1e903950ad612182970bf90a86186852f06260a8415a472f809240e2394c5070d3d1c9e12182471c511c960648df08e4703246f74717808a053438b86b48c7b0d6431e85588c4f01140a686270d691c663e4857a8e2f1bc407c471589ce415a389c56d07151b9e39986e68e2314b429383f709860e12139d09104e51c3e2dc904c8dfb01240f286bb0e421ccc7d146fb8ada3d62337d0f30f0e19bc3c646eb84763d140c481cd0afe198c304860b0bae155c7da46e983ca3e8a373c749051d18ee31d818b0c0e1b36087860484e7429c7de81af1f5a067c0c4820f05d209cc18d4417882e14f2363cf5f0362062486881868d830fdc87446ada0920652353c2731f5d19de79186768d4b0b9c35046a3834618ac2a546778486409c7c78194890b15b424242f78ad60bda339ceed0f7e19be778874b051d19ae331866a8cdb15b4563466b84561822333c0c7019235da32acd3b0196376a31cc2f10b66427231bc3b50b4518d608e82268c63053414a81e904fd15e60a6829504fd147e2bc822887b30f6419e4491808e1aec28f41c3838604ca242c485097e12ec24841b5836a0afa317c2970451189e38281328c43114c12387ed13d512161c584850711187e316845312d5186e7bf840a8c3308ac81342b382860aca300ceeb052a13e44bc8ef88bff2a641dc45fd83ca3cc22fdc62905da42722e2c46306750ace87683d106720acc19e45c3819236fa2e0c0c7019235a22dfc0c71a6916f60648dae8b630a5c0e544f9809213e22c5c0c90b1516be0648de68b4f1da424a459f808601246314591839e07222c5c0c71a79162628681688b0f125479690de82230874088458589660a643dc4583843617522c0c31d0a7115e609987070e9115a63a482268ac33ef40d78fc48aa70c744c04551876e07a40a6827e8a4316e48a2451f8e662a1228ec1e9076e261a28ccdd9052a393a28bcaa50e8510fe18e843e8a2b06bc520451193da12da27cc295039113d6022898084cf03d407c8267022913660048045000e135e3b5878d05b5135612281e689a3031c69f44cd863a25b2265c2470e45132612b819e8173002405c44b788a20cca05cc0b91dfa0274256c2ef02d1125622883308607148c295847c845b0c6c116853308f906d688081b5033a067c09d83028923013415c8537078a0e1a242c3cd05710b2613e849d1ec501ee0bd817f00f50b1e16482c7090a))) (q (q (ReplayFast.packedGroup 6 0x82c02b828702560e9c0f5817f02f205ec189852f02fa00cc018867111f624dc47789a114ae0fb410680b70dca3d543f58b5114b6011434285e516ea147c30d823f011523ee0758b2703d605345a848e581d6082c18f829f964e015c14381eb02fe05e45a888e7029a01c447740eb8416015c143840303d6040c299852902f205f40a18b8308fa11444c48a5501d63c645ba420b853e2394593820b1df52396026807b039a07ac0bf817906260c3447d8af900e22d445ba829d029a0a5447248fb82fe05f4848803116d223760d1839383c63bfc542429fa22604be18f8980825704bc0958b12825f0c4c18689af03d60a7c5a8812f164e05340bc8393063e218c2608b88872707ac5a8812f164e0534081831702f20c345ba88dd001a2be48488b6904b2090c1c98a1e91bb04bc5a8829511cd04be14f81eb009e050c46e907b02be2e0c1da84ab1e5e2e22096c1eb0d6a1c140a6812d12be04ba26cc2a309b123ae02790e491bb013c88e48db83d225c246bcb5105362e42404c31d170504be0a6812f0d6118d61da897689b3015c294852f09850e4e0bf817b00c6016446b429f96ea236c189830d053e0e4c0958b1f16160a5c02b86351df2077c40486e687272dd446d852f06261364340830d053e015c88984ab171e2d445c8822d0726123c5c6856706ba166411581cd1225236e06482a089b313641504809895607ac0bf81790e0e1cec583804f013518d60f5805709561ccc383873b0f122c1a26cc0c912f113562b385988727201c40487070d7e04c40e4806500c2226c35d422f852a1542116c295052e2d92101c0a7104107ae08181eb168e05ec0be8b3b0476110c07341eb820607ac584810302fe05ec4948b3a83d7040c59a804103d62c8402789ab045e08ac0bf817906320c3459c8295044e1d2435d800d212625d488e41eb8726080c0f5810302fe05f40068b3b15e6424c3858b37167a0edc5a2822d072b03244cd422d82062ce459e8b3f0542088c1ca420383d600fc117822b020605fc0be842304062cfc59d8b39064e0a8419f822d001a2bcc849870b00622cdc59e81a3076e13545a283958d0e2d22116c103166a2cfc18f83948407108c0bd817d019203820f5c22d08462404081817f02fa2ce41c9800d16762bcc84984370e162cdc59f8b3d04462d244d88103166e0214294817f0a6a0c641868b4504060f740f589028727040c59c822f120200fc115817f06260c3459a829d052a208c1c9422d810a0144117810302f605f411681cd0302038406490ff167e2bcc18f86d716b22cea116c901045a00fc081817f02f605f407080c9167e0c7c59d870b064e2bcc19f8187001a068c4bd422d9202021408185290a6a2cf431a83dd09b2040c59e831702fe05ec1898319061a05f407080c9167e0a8411681ed2242237226cc0850a5214d41ee8103167a240418b817f02f60c4c18c830d02fa136407080c9167e0a8411681ed224223f226cc535010a14a41ee8103167a01842b5831d020605ec0be80e101922cd459f82a103da13645a44635863a240401f822f0456040c0bf817902f623ec46d88eb00c22ce435d8b350e9218d2480c085045e040c294817f02f614d418c830d02fa029c579890101c2032459c8031054242440c08b3716761c2c3a88b3d12fa07b45a283dd04060edc0f58a9300b626e2480c103130e2cf448083b7168a0224117822b166a040c18b80a721260c3412c803f02f205ec4d180551676264c21b897d136307b415049a382062ce4849831d14de1aec4be8749044e0a643438b4a930f040c0538af302fe05f43858b3a9203040c4d1810312022cf421180a7010a14a429a8319061a2cfc8498b3716720a841118b4903da0f7410189869203040c59e803f00aa0c742118103166a240459f89a3886e2cea480c22f0456040c48880070e921e344808b38845f08bc2f289a29357040c18e8143167908be081817b06260c340be80e7084610dc59a8b3f063e269c58489ab008208bc20589af895625424d5c10302fa05ec0738437134e2c240c581cd0312068c59c8b3f063e0a840bf8001001a2bcc849870b00662cdc59e833f09aa2d240f6851b1689269e0bf817b125126964cb825c934714cc0bd852f02fa039c22280c906b9263e2ee862891cf040c5a88b270c4e2cea465c17f02f205f4473801b119526364c68b6e92fb040c4be497b805207ec354495d808a24423aac5db08391ae635c81928207040c4ae470186620cfc1938b26880f263c79d41038e0205fc0bd810312522dd2081c70116ea1c045888b4f12f62dec18f84ab01d205fc0bc817b02fa040c5bc870b15ee003489f878d0eaa03840828423080d040e3808b1101d2268c0068af70eaa040a4d1c701169e2dec0bd817d018e03843c48423164a102c21f878c820742440818b66933b0c4c18684c112a11f9e18e87e692eb25d404d470192ba1c044bdc0cb02f205ec0be897a933705ec0be843701c1079e1cf8324820705fc0bc817d02060414018823d088e06fc0f34991852a2d42380c7010656031c4c889978df60a824c8c5330a5205e40be8f9891ef1f94150470191ee05ec0be80c701c20d74211822b02f205f40818105047a111c38048f782f205f45c988f7047a435a47bcb89132223dc5ce8533062e05e40bd817d018e0d7408280e10456) (ReplayFast.packedGroup 6 0x4c37740b78026063a050c0130a6d022e009831a80b3004c1e683cf0a6e139402c407b873e0ca202cc5930b32086c8544057950e0a2a02ac04f04d5014e03b91428073061c192858f0ab900660ea821f030d00564c18ef1076e07a48a281c70b6e1d32009c0530072006402c801516aa07ac18e805302f605fc494807b002626745ab80b70d6a0cfc7948a8721bd0066029817b02fe24a403d8059002a004c0f5808b133a00645ce8b9708a20154399863500a605ec0bf8929163a013c0bc80a11fd6077c8228ba080330164045899d009e07ac029817b02fe24a403d801302f2015c00c910912ed015e00a808b133a013c029817b02fe24a403d81eb1726114c5c9805302f605fc4948b150026015411887330956015c0d382870b222e52045c0590a66040c29480150906014c0bd817f125201ec094812b028604b40f58013072a022a096c1eb029a014c0bd817f1252004c18e8457025a25dc3f38717076a09047f5817902fe23b40be893506260c6412d81dd1401050e0f58129029a014c0bd817f1252016429981030a520054241801302f22e5c58e831d072a006438b88ed014e2c0c848898c825707ac0bd80590a66040c29480150906004c0be80091fce04ac5cb8b9d01c2108c149412b80b214cc0818529002a120c0048fe703d6014c0bd817f125201ec009812b01172e4c0458b788257016429981030a52005424180091fce07ac094814d00a605ec0bf892900f6004c0bc817d063a115c05b8717126a23b419f8247004200cc57b412983d6014c0bd817f125201ec02c8533020614a400a848300262ca4598831d08ae103435a89771dea3ca41da80eb1656102421181eb08ae1c02075c56d1fce1304004838a80f7012403d40b7802607ac00c87e6802b0c4c186801512a1022e18f8128802b005429481030a660164260847f05f20c3429480590d410056189830d002a136202ac0130d76244418e8b9280730e541504015872a014a009c053134e004c186831700a60e541898319002a2c5c58881eb16160a8414e80570ada0a542558f590ee62c7200ac01500a60e5402c800d15f62bdc0f581030a6614a418b830d04ba11fc5818453048e022a00ac05302fe05f41b381bf0071004e009801500a607ac08185330a520c5c0bf817902f60c340be839500b2097423f805480b302dc029405580b2022c076891500aa233a045c17f02f6270c02a890680b307ac0bf817902f605f4078891d00aa234200ac05303d60e545888015048e03aa00ac053061a0c5c1ca8103134a2c6402c8b1502fa014c0bf870b002a04ac0cf8181011504ae186831706260c640298395162e2c440f5817b02fa039c47b899708462c6c3108b1c81172c440018619031500565888af103d6040c18b8319061a2c3c12c81c10486005202cc05303d60c5c1898319061a0e545888b1708a201648488b0f0486250a02ccb190656014c0f585330a6a2bc41b98343064e108c2c3401380b2004c0298327084607ac8928afd072a110c57d8af7160218844cb8b02802705e40be88cb0026005c49640598116016402981eb062e0c4c18c830d072a2c5c22980eb932e2c7202cc0530a6614d40068059064203ac0958373072a42440bd817d01ce422c0c081eb028611445b6823f16f5050e0f58b6b047e2de2095c44700a607ac299831702fe05ec0be870b072a039c57d823b08a60a84322898f160503ae0298103062e0c3412e80b7872a265a02cc17f02f205ec05b88d300b2266205bc17f02f2018c02a88e8811702dc075808a816f02dc075c053020614cc2948395132e11fa05bc1eb02060c5c0bf8179061a05f4476893500262bc48488b1104b22c3c1218a20811705fc0bc817b11da01544cf407b80862c2a029c98b00a62e244ce8961016e2c9c0a1880900a62e245a8808b162601ec88984c104121aec5c881df0e661cba05bc07b00a62e240f58085016e2d4203dc07b164e03ac5a8407b8256022c589804b00f60e9c5c681cd0006014c5c4838d02f605f406480e108722e3c888899d172103ae0f5814d01162c4c09583a7171a02140018053171207ac0bf817902f60c4c297817d0192038421c8b8f0d0a03ac57c8071053e23d42608665172103ae0298b8902fa03241ae808b1626013403d817f12dd022e0298b8903d6040c18b817f02f205ec1868b51011600345ba8af901921e248488b2716d209640a6824313260154471408b80a62e245a881eb01162e0c0a18b27016f053405b88e7050e235c2608056816f014c5c4817906260c3443184c111ae0a8c42b408b863a2d4402086bb0e66014c5c48b51025605fc0bc8313061a2dd414e899d045a015c5c888e706ee054c397405383d6022c0298143170611445a8804104622d44045805302862e0c0f5800d01d62dd457c9091223e2da2029c05313222dd2029c1eb164e2d440a6812b071a014c0e6808b063e1b5c57c803f16ea424428f824316d1014e095805300120df405b805680a704ac0458403020614cc294817f02f2082c0a18b8308fa0adc04e81eb08a205fc0bd837704622784029890c856f14d40a1853302fe05f40068af902820ada105c08b03d6082c0068b7515f242445b4823f84861d42105c31f16a2239c075c29516e902de143817b02fa0d74070822b08463ff45ba408b9626239457c80eb164e)) (q (ReplayFast.packedGroup 6 0x433a4e9d12d142a410a4e8c5b9029a21924e7c0c91bd9273614d827e93971f4c2d149c9819239f2317ca450c5d1e964fd80e68abf036c119811b064d15662af87a50ab11e863d08558936f271c4db8cec938f078c0f48e14938b12e40504123868606943d581228527127c14940fd85d603f226fc32d09160d1a085c25702150c0614b8665060102be26f80ae8a6b032c29a461f863e187a32cc0470cb12026252880891a70d3c469497b80920c5a242c48517e523562b188d48b37166c0c548d1863a3fe232dc4f712f5145602388d084df145413745b3818e16ca179c5e105e509d60238aa882f709d40bd42c5858a196a338c49f0ce11bc628786f09387141c314475d87fe00b43ae49c18f7e1afc554485190f62144044808d103e1fac43a4957a1ce06722cdc18706520c944ab859b0b32158c38b49a98012028c04e893713523f4a4dfc2471c2d26f61ff80be926f002449b8fd49377006c07b49b983ca34aa4dbc1e51a1526ce24c83ff014126c623180a0935f0e6405049ab9cb6114473349a987f60c924d3cd8b048a35624d2c33d079a02821f5c3eb07da0f9457046a58a0e1a924d1c21b0ba5268626e84fd0141081e0e78206840b0c741db8204933f11bc19b43018602089a4c6cabf0b0100ee1b38f331f1a06fc01d45b383c2418423c825701621324085855705de16cc4c6425184aa094404548e78ada13041c1482d911e20b41fd87ea8d5f0e7c35781e6854f239c19d4045808a0a9a299c46f079a14cc19d499d809e08fa47cc5fd03d223e439645b1808e07a42d8499b894616e47a34999846e0772493c329064a0fc415c435386a6249a4cbc04d01a2002a4c9c23b01c913361a184cc93230ffc192498f837e0d9c01c498da0c211e44c7909c9317401c77288ce93130f341e282b90176261e0a18328802b0edc01e856703ce0e7c19f8015202112b604e84ad013d25f62ef900e8cb307a45548be30cb10e3e267838e92f70cb41f083b887cf130c1c1438f87ce0e3a4bcc9ed0165196e32d90c68f87126424d87c292ef149c298847c92eb15b41c1496f872e0282061c0c3013208740ce4961870609c419e495f8ace0eca4adc3c51559251e11d8f450d9e251c30349518c520b9c394494b809e096a4a4c469128710cc05045f3a02617ca486c665121924f62ed8012926f0fc41ff809c926b0f241c3492d867624f419c492b8bc2004a08cc0cb08c204640834929809e0e1230cc04d0c31249e130830d067102661fa8098924b11e417c43e9852a000c00083e8923b068c310491583e64382482cf71120924360a68a38920f07d417681a0920b09ac11b808a91b3091c46c490380020a5c773431b84960c6a480c1b9030d23fe19e8aad0c3523f62818fdc91f7052c223810a91ef013c82348f588de108420e833d227a13fc26d90f101410976026825c91df1af4476c79708b123a6252864091cf141409548e5809a096a2fec0470bf9238e5488aab06a20c32470c009034d235e2ef841f083a12e422f80a091a743c419348d195520edc4d4409981320e42467c1e51fd91c2e0c4803701b60c9a0e0c25104aa033a05ec21d017906de14081c081830e7c6b440bb864a0c9c1f782b880db0c8408b870b036e0fec03680c1057211dc05d431989d6038205dc117063200cc0b180bb0571232e83590ca907f013463348178f8a16d2409cfe501c102de19e913d016d0bce260841e82d30bcc0b440af815e249416880e4841b15b410648098a62126c19d83dc8ffb0c1c18882008ff32554107830704011fd61a983388fd7084c06047c585e21a723d8c43306511dce1e78aad086610bc050846905f11dc6793912b05060b865468a9082f70b840bd474d8bb610e43b84717843e1554854436386c60c9a380c3f106491bbe34f866b0d391b962b3887c8d8f0a5c74446b387a20e12353c11b018e0392342c50302d50a1614284a91ec505a628781688ce3138c321c3f70141014e1fd805280d70fb4035413d8aae04f432185d70c1119163fe8cee8c6b16e455c857d0f5a1f12310c19d033e06240c382d585d20b520d3cfeb034e040c0f3461b9e5609c40ba46198ad617e61d0812c8b1f0c743598f6e8a6f0fd449c4535a27611c411f83d1079a106c17d826c8997132c7db4533894a0fc4050452f88ea0cf2294cbf309b33914242c3431c8110ee1aa80a088130ae419343c187620ca21d7c41d09fa107a1cac92702d5083625d838883fb083c0fe40b5816a39d414d8dc2816b0a5c14a8df480d7083405a4013819210dc0094031822e242c035803086bb002408b80df00de0b34484431b832e3cf407c4319818e238218bc29b20150c4e1af8324861b141419283ef025509ee187827b12110bde24b847a85eb15b41594013883a004c40942d580261a9a15cc01312910ade009892a8547004c1d742a1802620fa14fc01307810a4e009890484e3004c40b426d802623fa108c013042109ae00987b084cb004c363426380260bd212ec0130909096e00982d484b3004c15c424180261fd211fc01305ed08c6009843a845b004c858420b802609c2067c013019d074e00981d28413004c4ad41eb80261fe20c7c01321d505fe009826c82fb004c2fc417b802642620bcc013216d054e00990b28287004c132412d8026098a095c013151d04a6009894a8207) (ReplayFast.packedGroup 6 0x14c468183dd02ce05343e188671cfe18b4742831b8bb6403a17cc15d0ace0e2c1c180090a32125c4f642c9a1da137447b42ab85162a242c74241867e31b211fc5df002505ce3d2818a82df44f4502833a81eb15ac1e780e10672249412080f5047e0f3c070833d08ca11dc19c892501ea0ff405082c90ad605bc1d1838312c2138403d881906e9038612083cf0ad60aac1c1833905f2126407085070a310386030856b079e0384155913105f2111c18d83e707060ce41fb838d007a100c4ce83b30a4613a427184810cd611140b98dd518ca37440e786650afe1f3c35f83cb0391111624087411d563764688814d0c3a0f2c1528a371472179c51743e79aea05cc69c431b879e0be419c856b06360e0a155c06108060f3c2b582f909fa180c24042a98c4a42ea0b9c4b3053605ca11fc147041315541544147830e428c500411fa076281c0a340f581c20f3c2b585b514061f12060c1cf09f1018603080c101ea11141e7811f0672149c07083cf0ad60ff42da833d08de1f1208fc209079e056c2b58d3901c235d4164899d08360e0c46f846908ba421415283cb0a3235c40508d6d0cca13ac2748a3913ae047c56f422d897a2712104c3cf097a12e4050845d0679030603080e105920f3c2b580c107060ce417c849909fa0f9c29684e109b608240b7807b06ea20646b44209879e15ac060838301c20e1c17c84fd07ce136c270804d05920ca47468c971b9a073c072822b1226390a060c2f900c20f3c0608d6906360ce2060c0c1071a03841e7856b067208fc492847704820c6c01e8e8d1d2a325c6e681cf053608b2060c061079e15bc1d180c1067a1194311406185f2267403082090b8e0e7c1e7839902de03a422386050a3211d419c82ab04e60dd2302c3cf11e1171e030820901c20f3c2b5899d070e0e0c01e84ab05f213f41f384db00f637346828e95029a0a6c0998707100e1942104c0e1079e15ac19c82f9093211bc2348519070612e410480a08a330e8c4d740f5879e15ac19c82f908d2103c338838280c303d403084458ee60f3c19c82f906360ca2030c0e1079e15ac03083870706013425e84b906720be424c846f05e608261fe881680c30be41e7833908d2117412c846f01d226742b583cf210a0e3407082c907ee0824338823f0766237c01e84eb09d201841e5c51905360a5c6dd406180c2328c2228ea280c30a941e58d091ba23a8464d8e47029a091c7db899510ae3ffc3a480610d750f2e1e5844518750f2e15283cb088b073c11643cb98ca243464f422d83921cac3e487c50fad03d607082c9079e26741e58445045a44c401e804d06720be41fb8447063637346828e950766325c0a6829b09d6138c0e781c90e5a246c07a45938f8a1a742da830b1f3908b61e7822d088b0f2c07083cf0ad626741c38383007a013425584451b9a341474a8c97029a0a6c0e781331ed60722222c3cf0ad60e0c07082f909fa23ca1e5c0e901c20f3c2b5899d1db63a3468f895b203232d40b283cb07061fd42558c23017e37a400680a70536053440e862687970f3c746833905f20c6e283814281c30b2407040c18182361a18cc24b154e3e1430b42f381420ecc27e83828593002411f40e1879e15ac2228f7501c10aae6b48d051d2637347078acd0635051e0d2854c81c303841558147079e0be42e382c90632204a070c2ab028e0f3c2b58339067a11dc232862304820fdc2e38143074613ac070827d06720cf423283750d1e08dc500890101150aae1e7833905f212641fb85c705e61a3405084eb0d0e038408b847e828f0f3c2c983cb01c6039415581470c0a0ce41fb868d0141188e19c833d08ee190a302c3cf0ad611161c1865d0cbd0f2e18783cf0ad63f6c12e833905f20f2c2e388e70706258426d834d0d0e11143a786048b27164c1e7856b0672188c4ad832112c1188e2c983cf1fb60be42b585c711ce0e0c26d8f9a8b8f0ce4283867087970f3c2b589fd02de0f2c4b084e30765164e1e7856b01c60394155825d02920564275838282df0f3c2b5816f0b8e280c31187c51eb6194c2c9839907460ce4502c3590141188e17c8623201d280e28382f8940325540ee821b0b6927f61e78aaa858f002404582c704d527e60d581ad011509e60d581ad04d608e4045413b827609e4474833a8cfb3fec7a6897e89f713ec1dc465f8cbe14f2302c5d90cfa18123c3c7650f0e27de24a8a8921bd240e0c38189039a08ac48149f1809e23ac02a83d709ba028c0b184c293df0bec24f80a093db127440949eb87fa0ce24f3c6bf0e9608941158f6714ed279616884ec935b16043c5910293430edc4d685fc880f091414b84068637053418d42e3889e135a07cc45101f10a7617187fd0539257e271832112be0e2a477c3fb134101de03b8f50865b13dc196848b11dd1f362dc853f071a0e5c85785cd0f9a21fc35d447d893211f23e8c3b50fa11ae602381e30d7123fe3169002861b0ce4186833a808b07a42fe80450e591c5600483a11e56204447f8933124243c41a683d1079a1c5405048ff84160dfc47f45c580123cac408901905f6127c297c3d5014103ce2e28009067214bc0a180a101e60e124f1c29b11f127860d2900693a7067c0d081a303be274a4efc29b0ec6402432649dd874223aa4edc3d3014127661da86588b8b0d3c2e249d58502))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc74a80611d1e00141e88d050132068411e81e9043b40bc7214099863e00b423783d11a0a0ed42318475043a096402680611d1e0384746809903623a2c03f81cd0cb10876070831f041200b423a846f1d1a068c157821d1c1e0c7c64b80611d1e0d5468284298f5e1a7a1aac1cf063e06bc0d88e8b13b243a210ec31f192e0184747843b1d1908261e2831f00c200b42378e8f01c23a340d1821d192e073c19c833f04120d541ff85471d150876157802d08ea14b4237846304b20f142618932805b03a415780e1063e0c7410e8e871d5a3a4c03084691d4a00b429683c50a8a155449984ab1bae03142148d0e8aab3a8418e8e87034632840e78339067e08241aa83ff1d36151e2dc8635105e21fc02e82171fc6213a2a2c31d1d0e0f141fb8338805b0abc18f831d043a3a1c749846908ba03847508ead063e3a4c116831d1d0e0184752802d0a8a328412c8933076a0f4468783f51bad151618e8e870346073c822898b0e5a385c3e981af036243a48118e9a805b077c0f281e91c2e343c01681a0843b0abc18f831d043a3a2428bc0610eb100b602783d1005a41ca26dc21f0e2e3db210ec2af09b61d62062c04f095a26cc19c402d870a0ce410e802d04b20312275c2971c81136e18e844701ea390425dc2970995126e38e8ef10e5d120e18e85fe89030eac192447f831e0ce221dc1cf13150b2616488c5115e151443942c9859221bc2a088708593151c2a188ac855f0bdc3f280e1063e15b403082c9055e1784234846f09821a9457142af85ee0b24157895b0876141c050443ba16a0aba1abc47513610bce1a887a0855f0c7c15782dd8df63a4a157c2f70ada0acc157860d063e0b746e682c90ada0bdc0708d0506ae35a4842814d10ce126c12e8fcd05e50d5e157860d05ba0c7c17b82c908ee119412e80a1192e0ce417b87e5063e26cc1ab8355180a18fc0538830855f0c7c16e8dcd0fca3a44164856d05ee18b474582b3055e341423f8d6908ee119421d833888ff0384074814d210a217c2f585e710aa3bbc43442dd863e1f9474882f700c203841648505078a0cd4050849b08c63a4c3d0831f1d1e3a3486a90351d150b2617b831f0fca0384291852b05ba17842ee847f01d2120474981b59c8614ac12e831f192e15b41648d0500c23a3c74684bb039e09d43968ee30e7e170470781b5076a25d46e684e309d61f7c48941b5863e3a340e782750e5a1b740f48659204a3a2c05381b52291120625d852d0ada0e740c78382888b0d8405042f78a0e1bec33682f721f60c7418f83271cf90c660f28318871f12b40628fd306163ec215bc34d0649092e35f904482030e744b740e1871e040407a856701c2141c28c824b08de239c2f084c102a21a941e282b70cc1092e07081010ace141c28c90ed21920e3c07a90ef04960c7c7478dcd1a0a07a422284790d1635a47ef847b829a214a222c0e10202141c28c824b063e03d4747856721da34140f48dcd0d421a941788883086b0a54721442983d20f3a1c7c101071e03d420ac46f0eb1101e7568eab1aea3444316814d10cd0fd60a689cc871f092c18f8e95020203d41c7860d0eb10e3e18f824b020203d4747856701c20e3c749851908f243b46b48d0503d2373414d814d079e09fc1f3c4ab0fe10f3e14d872f1ed61cea146c56705190e3e1258101063e11d42348e9285970a94441424b82ba040202dc24b00b6017443c424b9092017c420415d8ace01ec1cf895b04e20e0c19a81e68203040418e831f1cfa0e7c2b3815d01c211ec12583831eb223ca125c101063a0c7c73e839f0ace249c0aec4fd0a0a0e0a080c31d0ace040412583990596057468142f99136208c02e88448597013c49a415d82020c746e582cb1ace2af4080831d0496149c2968005071e057417c8c95076a0fc41fa83c71d0607a42fe872d0dba024c7bc80a718050e3e18e8101095610542608e890e6a0c742fe900f1d050b2e0428101063a092c6e5839901d2053484282cb10ae0e3c47382a4871f0c741da83c704fe07a474142cb863a2af2125c1010ace038418e822d04960e8c28c829f08d611b40278d671a060c742238e871b96053472082950a2d092e080831d01c208b42b383890706002402785051a060f74050843502a2235c7448e411d0e120c2038e0d121e18840d681d313f216640b6c2cb031504062b380e1073e040411683830a0a1ec40504101873e14b42938329081e0be409481e681c3126424b832701c20f3c1c7845d08ca159c24b849b0a4a14ac261810105664212080c31f1fe23a442b3885f10ce179c43486570a7903861e7831f071e117423280e11d1e159c2318e930a4a14ac17c88f7076a341408081e9217a214a080c31f1a0a03846b4800502da04040d08e0f136e092c36f43cf863e0e3c22e84651ad20f3c1e88d05029a37321e7c8f1071f0c7418f8e7d0a4a14ac1c782f90982117c3ac85250a560e3c17c831d063e39f420a900e871f0c746e5831f1cfa117c74384611ace125c24d8499090e14942b783e7079e11143e183d71cfe0efc681814d10be216c4338859099e0e3c31687770f2210a2222c31d063e39f424b815108be1d621e7c525079d0f9e1bb83cf879e0f5c18e831f1cfa117c24b83e70bc21d621f3c31d063e2c3473e43cf863a372c18f8e7d08c2359c22f8e870936) (ReplayFast.packedGroup 6 0x20942a08830812b020404a83cd02860cea04ac3d1079a0c7c030837906f60ddc0408165012a14d4336834b101243c474e84190bbe176c6ec8167080d02560408165063e3a541e88d05079a01846e690c9012a05346b4833b094e0424176891e812b0f4418f8d0500c23a3c1da800503d202540dac6e30fb216920b2c31f01020ddc1e683ef0142138c0c783d11a0a3a542628519036a03a40b28dcd063e0534431886110be13c424484b508561e443d141b5863e0f341bc82dd063e018430686a105ce19ec0da418f8192106a094c19d1c1902f61fb836a810302f416082c90ad60c7418f8e7d055e3a240f785b70a0e41bc0c7812901760c0c34e84731ace067c70680810b6a372c0ef89df12f61994255893f1d090c0e18e80050d2a3a1c720829713ea091c1228d67121e3832164c31d063e39f41578e890a0e41bc05d8e83060a1d64239819b1ace390415a8e0c8583141c157906f025202f405d80e1063e01840cf8729060a1d64183830b08c611bc12c8e8f1c1e07740f2887483df141c09482af01c20c7c16080610e521d64183830b08c607bc12c81dd10fd0b0605e82af031e04a41c6831d1d1215f43e786bf0ec6372a15bc04d0765063e05e82af01c20c7c18e8e811d1a018420a4129839a02ec0c340bd872e02f424c82b6817b0c9c21b847f064e038405e80bb02520c7418f8eaf0592160c0c341298176053c0c440bd874202ec07090a3030e077410d855c817700b40c78505017a0e7409480ba817b00b405e818f0a0a0b041aa83030f6204a21aac49712850c0e191802c858300b40c783ef0e01063e01690b5005a063c15bc507020108267678ec30cca3b2a0c7c02d017a063c0f5c53b0025063e1c1840f03d505e62b8887e82a7054c234845d02020f1419a89490645054e556846908ba04044a48328817b00b40a98099017903fe0f28644817b02f418f815300c20abc0bc80ff1dba0a6c6f54179855e038418f8edb053637a207fc0bd055e0c7c07f81cf19720a5c64440ff82a600b44ad818f01c20c7c030879d01fe02f41578179053608242dc8aab063e379a104c87f11861fb432488c682f3068c18f8cb9131638ac0d781b106723b5c19f86350b720e34494820881ff13f415b81ea817b03fc05e84fd02a600b40bc82b7892e09c408082b682f307ac01640ff82a600b41e2818e817b0c7c0a9806101fe00b415780e102f20e143fa804f0672136c5558741017a0cfc1608d87196a308c68f8de905f30534053881c8583068c00282c1039e072439686d10f560c0c55c82f90a990c0e18f80031a3a42ac61042c1863e314c65b8c3f18d227446594179863e054c030802d055e0e741cb83570eb1054e07f802d03460abc0708005063e0c7400183031d723ac44bb815302f2186c65281cf06aa0e148988eb30f3a262c70d81b103563abc3e685b903ba1fb446388c3058219244524355863a0c7c0708eb1005a03fc4bb830302a6186c65281cf1aee0abc75c804f1a2642146ed814d10a20a6c42b8111842e253207fc31d063e03fc22f8e1b055e3ae41aa81a31bb604440ef81e513e23aca22fc355009e00b4157846508ee0f4408088f3070903fe1aa804f005a03fc232847707a2040421dcaad070a105e138832881ff0c7418f80e11d620abc75c835501d200b40d887891d5e3e7c07f8655054a429414d8eb30b7222921aac31f063a0d5468987930876105c70d443b863a0c7c65280e11d62068c0e78392882f0d5418e831f0f26329468980e11d620abc75c81af0356304c05e81cf014e207c0ee87ed060e20cc28386650dde3ad21fac811074201344798291070a0fc42b583dc86ab0abc23c831f0a2d0be618f8ed9017a0be441385750ae2207c419810f06510be669080a71849082618f8cb91a4a309c05e80a7105d026638a8f74805b0abc18f802d013201841048d6908f21d62104c099063e0184157841481330c7418f8e7d005a359c06582af01c23a0404c8f75192a073c18e831f1cfa032c7448dcb05363dd464a81af180606ac3c48d03017a029c411894d103d026618e802d1ace0abc74481a31c1a026410481111b95082618e831f1cfa11840ef81e31a06013c475805507ae23bc04f41118936064a04cc31d063e39f40168d6708e60abc3ac402d83460abc18e80991d120d540168e0d0412020618e83b507ae340c6e581e307e900b60168355063a0c7c04c8e7d08be177c23582af1d12038421d80811d0615ac1eb83c7082e028411688d720b20a442738c9502220a9417c4355805a0c7418f80991cfa177c1aa90511d050d5618e809906aa3834016831f1cfa117c23582af01c202062ce831d1d0205ec0e681cf192a06c40d5804d04b239fc2e780810b7204944598577118d05ee18e8e890876167418f8e7d0bbe3a040d1800503921cb43d581b1035639fc2e785b90a96229443f862b02f6254221dc31d09d50d56016831d063e026473e845f08d60abc74480e11d02068c1aa8c9508ea10ec74144758346026418e80e11d020abc744802d063e39f4235845f06aa32546e5856b063a073c14d83930ec6340c3988055100a2464255848f1d090d5618e804d04b20e1c2b582099b9608247414099805a068c157831f08de01847478e950132383c6e68209a00e079424d4099835e082404c81b121d1026618f82af005a)) (q (ReplayFast.packedGroup 6 0x19a43c088330cb602f434141198102025403382c1063a340c0f7806b18060afc0758e891b962e145c081df063e32540538825105220741f084f7029a1164196879b095e04e43c0882d1036196c0ac80bd8b3a1ff205cc06b00ce0c741608c03010202546e5831f07be0fe41fd839b03de32540538825105220740b2848b068a13dc0a688ed0ed901ae04a8081067a01ac1fb80bd03be025404082bf01d6019c18e8dcb1d123a0c08e81250a56149424f84a700d2390417382991fde0adc05c823d1a063f7408c8d67029a03bc41a4125812a020415f80eb00ce001418e822d2262050c72080090faa3d3c11e86ff1d0e091c6b3411d863a019c04a8081057e03ac7448dcb1c820a6415288a080d702f40088081012a0afc033831d066e3a0c092811d014a121c03588b711560f841a3876d0efa0ef427d80851fba2182035c081012a0cdc05e831d00ce3a0c2d5806a856f077c00287d4814b08b405084e300d101ae0088081012a0cdc05e831d00ce3a0c092811d057e03ac7448dcb014a01aa08ec2bf00ce02542918525097a0b7415b9130814b0c7474181df00aa01d6255897a80d7020404a82bf002202f4033831d066e372c03582c9014a049474180eb1d12077c0028d030fd601dc7f7804d04b201d47409131090e12ac17c88b910ba024c43d884b0dc215cc08e89b485f30be427b831f063a22b442c83e309f605344f442c9812e3f72035c31d060a0fac16484f707721dfc3c1876f0d860c2c456806b010a3f741814305904a20a417cc3e105f2196a181c31d07d60b2427b80890772216417cc77f0ede137a092c0bd063a019c0408095066e3a0c15f80eb1d12372c5c28b8100220f7c29383f907f60b7c1cc8c951d020b24092851307721e0c36182f9091622b4412806b010a02247ee885885f322fc41582f900d5049618e812511560d1c3b6877d077a0be60428fdd03dd049618e84f709060ee433481390efe1dbc18588b1024a211a164c31f063a22dc45488b91052122c1a3876d0eea1e5c361806b010a3f7442e8155029a116205ec011012a020415f80eb0b3a02f419b82c90a4e0c12164c59d012a020415f80eb00ce0c745c08b851b963a241818e8121b20be411682c902860a942dd889d1146228444c84df096212bc2458b5285f3167417c430b87c2137a181c09501020afc075859d05ba0be6292830485bb019c04a8081057e03ac18e8e891b962e145c08519045a13bc0a182a51132227445188a109160f841a384af16a502f62ce81df012a020415f80eb00ce001418e83f7067a0b7474083a707460b9c034895f0286390424f804f0faa02f40ff823d08910b9e15f83f7097a08b433884a70192204a16ec081012a0afc1fb833d00ce0c742b782e7045a0da416e85b91cfd0b9e2ce8081012a0afc1fb833d03be03ac0338005063a01a40a18e4109c619c424f87d5076602f411e804d089207fc2878f3885bb167486c809501020afc03382c981d60f2c15288a48173137425e83b31df6032c05c42c1812a020419e42bf80ce0c7c04a8081063a0cf473e41fb863e3b6465b8d21184a389c0e781a50725019e0408095067a019a0b6c12702da1a0a0f7c82b116e0224430414382860a5414d8e5c828736f414b8de480cf020403380ed01923c6a034c41b0832002429d838a80cf0e7c1d0831f063a3ac465281cf00ce0c7418f839f1d620e5c1c68e5102861cac3e4857f00d23ad43328eb9097e04046ed89130bda17a485f82b91179050e18f831d09f2376a034c3a1063a0c7c65284431ca20e343318ddb000a0c7c18e800309f20a5448987330e6208ac36c8f030c1201a42eb81351d6e03947db866680cf0c7418f8ddb073e0c7418f8eb1074232940e7838d00ce3ae43b1872b0f9215fc3328eb508861bac4914067871a02541d0839f063a0c7c7588143194a073c040800500061c4c004804f1a2607bc0e487330e621b64781820700ce304c0528e5113ea089c11e822b0dfe03946bb8321048600d40d78e1a83df0c7c18e8f4282870c7418f8ca5039e0014001813500d21b643998ddb09f23942076c437031d0256285809506ee020418f831d01da39f40fd851903de050a0fdc31d012a03b418f8e7d01920254076831d1d020c7c73e837707de02047f38f4f0842106c7448e870bb6138c742867f0142199425088c11192183c154889683df0c7418f89c881db0dec0058095074202041f78377073e040421e831d063e07bc7588363064e3abc1b284a70cce031c6ed816903f60afc02a8eb30b7203b441e42bf863e0c746098ca5017e0be468940ed917e03b443241fb8b5217320f7c42f031d05be2ef85330bf5050e218841a812b0ddc04a8081079a0cec338818e812b02541e883cd063e0184040833b02863a3c68281e902de451c0fd835b0a3207bc74641fb879a020419d814302de451c18f80611d1e0f4468281e9067e02541f783b5000a000c865914910120b041d38c97017e029c41080931062421c36d882f03f6150c014416f863e01841e680810676050c74783d11a0a07a404a864707de0afc0b79149074a325c05f80a7060a2082160c31f1d1e0fbc74681ef1d160afc1ac914905821e7486c837110422214011886a85830c7c7458e8d0a56191c31e8e910cfe1994182889483df191c29f85b921aa0c144484165905e) (ReplayFast.packedGroup 6 0xc94194827304ca127c1b940b98b8a3bea056c04f034d02560ef80ad033a009c0118021063e3c0405c87cb012902e601080271e02077c056819d00460c7c05c8095009e10ea05cc3cd078a0cd405c40ad804e02ec04b406580b6209c40d8065103d02562ce80fe810f0204013406b83ce173a016c1e91a25009e011859d03be009c4db806b005a06841e680870cda4312043c023063e07a4682406b80460c740f48d02804f008c2ce8021063e0c74027802700d643b41c38e7d07aa03c434c406b804e008c2ce81df063a15b403581e51c1a0684176869a80d7008c2ce87590f95009e01181df063e009c2b3856d00d61f2c23780bb033a0794707406b809e008c0ef8021063a3a040f28e0d0f5e06740bd81cd039e32544fc909f04d5009e02780230b3a008418f831d21da0e1c1c48e7d09fe03c40f284291c19008e035831f063a008c7418e8f004e12f425c80691a16271c035831d00463a0c18f8e8f004e12f425c8069005a0f14116845d1a16374c2608ea70956077c002819d03420cec11e875d05363924152851f010e208a016c02303be26dc0ce802d067901a61e887cb02b60312013c06b063a008c7418021004e342c02786b2804f01ac01181df138e392477b831f1d1e0c74741819d005a392419d833f227a068411e81a30042000c11487430da23ef47af8c0b06ea00a487880a70832327429d82908047077c010831f063a23ac0308d030046078c7de8e0c804702b404a831f00c20c7460180211cfa372c07888eb1a06077c00280031c820f2c0618e0d00d2032c0ce90e10346068411e82290e861d243688707004612ac3428133020a021c086802680470c7c030831d180600842b58e7d1b9603c474488eb1a060a441c182a5192a14dc053802280d30c7418f80611c8200842b58e7d1b9603c44758d031ace05340348383054a0f4c0b3885680d30c746818dcb1ace053418f8e7d000a12ac20983bf00d2147c4308e87047a03bc31482851069030e18f8061063a008447581e31a0502b6010856b03be02540568387078e0e2427f831f00c20c7473e80f10796372c74488eb1a060a940f18e0d0186008c043885702d6243c1df40ad863a0c7c0308e7d180600846e580f11d1223ac6818009009a106c20e8c95054a0e040538023026e029204ac021063a0c7c03088eb1a06077c05d81e3025101ae0358095021202b2088c0a7103d04260108329021215ac0108443022203c421788d510fa17247fb4111804223ac084811903be0c7c18e8d1303c6044470d4119809a069a088c31d063e304c01088eb1a26000c65280a7064a0cfc0ce8ddb034600a436986e71ca10426221831f063a04240788ddb1ca20c7c18e8c13004223ac68981df0006078c70d83250c321b9c0ce833f194a1b4c0d190aa82130c7c18e8109086e3ad2084c43708460c7c18e8eb11ca23ae43328301052e08ac30c8189088219fc4538111031502b603580ac81e3008417b80eb82be00247f3409580d60254056c31d00420c7c7808eb2812b02b404a40bd804202e615c8322815b0d84010856b06520a4c1c183d3124d029629d85b4813b0d3c878832280d701ac04bc989067901ae010892103be02ec0ce806b010202740528095066a0384010831f00c2026404b8384814b0254010834d082d027618f80611da9025e02781fa810310dc040409580420c92042c153065210bc219833b069a2692040c021065101ae0108ae480d300140a682470a3d019e18f831d1a0601844cf86988043008404a8081057e03ac033806900d60f2c152831d10ae220c44e808d067a340a035d0c900d3008404a804f013e013c010809507f6028c042809501020afc075806702d203a40b18161014a121c152831f063a0f2c44e88a109ee11643cd878102ae0f0a010c09501020afc0758067063a0b046e58e890042013c03480971c820a6405c82b71142215c078800b0196359a034c0ad0042013c0428067012a020415f80eb063a0b047448dcb170a2e0403581df000a390405c8299113a228427b83e507761df404e814b0e5e1ccc3838133095612bc03486bd01ae122c44c40b981d60a92056c067012a020415f80eb063a0b047448dcb054a008e14d88228043019c04a8081057e0c741608dcb00d6340c05c802107ee035c1b68069094e23f4011881d029a359c06581048047020404a806b0172019c160831d1a060afc01080d700d223f40f78dcb01d63a24720829907ee0db4253811d056e0c7411e80ef0212359a010c06b0172019c18e82c11806025404082bf01d63a246e58b8517020c7c0568525097a050c152889d1146228444c882307ca12bc0118021065a21b441c80e90e7102b603580b900ce0b0418e8d031806020404a8fdd03de02b412c8c950232029c2458824815b02b404a8fdd00d602e403382c1063a340c60184a9017a047401088a90112216208ec835011220ea05cc3fb072102b67ee806705820c74681806b01720e440408095057e019c160831d1a063f7405c80a5090e01ac60180eb1d12372c0f781191fde02f4056811d1c820a641528856823b0c7c18e81550112053422c88a911761e6c22583450a7e150485c88b8817b0b04033831d012a121c08c8fef1d02020468181ef0a560afc0758e891b962e145c0831f104a20a440e83e109ee053422c832d0f36))) (q (q (ReplayFast.packedGroup 6 0x8c0168221097e3ac47958eb90e5e0a6c3988805091e110c75a402d805a0f7480c856d07e900b6479801f8ada02e2002c021063e018400f87cb07a2013c05d8385067213f424c80050306027c177802d00ce028427090710106067c0fe4067803e1f2c02283d10672013c1578710805b007c3e582af009e0f4419c80450e22007c1e8804f00421f2c8768385095614ec15780e1008a09c4194802c800b008400f87cb009e0f441c284ab21da0ce429d80bb055e038402283ff04e2001401687f52286061a016c023063e3a547468dcd192e411414d8731100a123c748864f1c85001600f804f00420f441c287cb09560abc18f80450046001404c8e95062e373200fc06712b601a400f8099017d007e03a801f01760cf200fc02d033e007a03ac067079a00844ad82b9065101a60338261017601a4406402d80ea00b48374075812e019a00fc067101a0c7c030804500460084194818712b6062457281ff1346053c06d886b1042224444988370a86007c610406980ce0264033895b12ca061a033c045063e00b474a806100d202ec3ac847900ce07fc18f8d691a0a008c6e6908508f5019e033819e80d3011418f802d1d2a34140308e8f067a0ed44f18dcc80cf008c002831f047a0872016c2af067a00b40108329076a00b4157831f00c201147478067063e37346828b8b170e3a3c0118021000a01a40aa8075050e072c39686dd0fa6024c2d183ed053a222c446848901e2221a03ac31f1a0a3734034815501d22e2c0118021000a0c7403a889f1142226c0e584890e5a116436e879902ee024a03ac31f1e7d01a618f8d05004610d413f4067863e373468280231ad206d4806402d863e0184010856d005a0e1c17d83c5079a09b2016c2af005a0e0419e402d809a0084157856d0c8e0c7c030804512ea0f141e6826d098a14ac27284e700ce07fc19d8069063e0fcc01682b91d19019e0118021063e221c44a888d111e210c27884b5057a1e7c40586750ade15dc0168f9310e90116010807500ce020402282af01d502063e583d1009e103c1c2404580ce0c7c03a8061008a139404087fd0d061a042b389668103008403a8085010101160108075010a0114040c02307960b2a022c075008a038419e80450ace0384033831f00ea018401083c503fe0cec878806984ca0162022c04507e601a404a820f00ce008403a8085063e01840ff802d04020ba48788f7504ca067c20881af219501a603a83b500420214751802100ea0214684831f00c23a7c4f18dd0808b019c0108075010a0c7c03081ff067a056c05d840f033e24cc11e82e90ff2080410a80951d46374474f8d6d1a120a6c0224067804201d4042831f00c2054404084ab097a12e403480af0ace0dfc0ad80ff023a019c0ff833d067202ec22e819f01420ba41fe8201041e0252033c31f00ea0184010808502a2020425c84bd00d202bc2b3811d09560dfc0ad80ff02ce008c443888910a622542bb857110ea22447c9840107fa20840448066823b008c16290c70ffa0f2c44140af8042020425c8075097a01a42558151010a0c7c0308023015e0e1c026833d01c211c407f811d005a431c3fe82cf110e21d42ba8890805b008c01080950ff200b208ec075010212e425e80af067a11744f580a081ff008c7518dd11ada0f3c68440f1863e133c7bb40af8042054404084bd063e01d403084b9078a08b422e816f0d310206010815100ea021401183cb054a220c057802100ea02140a883cb054a008c441853b0c7204a203ac0ff00ea03c40118021063a020408e8e891d02372c397829b0e622014092853b025212ac2478e850c9e3902094c41f00120e12092c0230e5e1ccc383829b0042001418e8383070e12ac004804d0262325409a81cf01ca08ac4898e40823b008407f8328810300847808080818b177c1d788d681030ed4078802300420c747448dcb0e5e1cb436e87d30102359c8068d0311d61694741408181e20c7474480231b961cbc39888050e5a1f4c14d80751d0202041da80ff01961694741856b018a12ac116848f08c21d5474240c5863a03c47448dcb05360a940624081876a03c418e83c7079202047448dcb1d06278c68140ff886e03c418e8e8909d60c7403a8e8101e23a24011800503961cc440280ff0956123c21c8e8481ff01d407882a501fd046601185a4821f15ac1c18109878e276a07fc0050046072c39687d3063a3a04062856b1d061684010889b0aea15c443b810f114d03160118883004202be31c838280eb03c40118021063a159c0408e891b961cbc14d872d0fa602bc0628109110601d420986e5070616dc2d683b501fd01d618e808101e23a246e580e10046032403a8420821303c415240ff8b463a0a057c31d1d12008c6e5872f0e620a6c07082a51c8202bc2ed84190956193a057c31d1d120a6c011872f0e623c0c7208227113e3a142f688a7019202bc20d40ef87fa079a062c0e10e99025601080ef012a15cc2bb88b2812b008445a8575118d021e14c8226805b221c44a85711121008e0438022804f0f242974023804e0084011804f018a04b2011c095063a0c7c016802281df0084440817910f1031604a831f063a013c06280230b3a077c2b6837f03ca386c0d080a30a060bac34f40c5812a0c7418f8027004600840f48d13009e0e141ea89268187) (ReplayFast.packedGroup 6 0xcde607800d19410cd60c4894103150cb613b80e4863f29fc1074277831209dc0c54185a1120612119c23303110c762118c6e862f06840ce823d0346000a185c7490e660a5c40743058bae18ea140c39f0dc909ee140827a86070e5c194406ba15201aa0b6c4e902d9036606c86ce86030e7c26a42fb873a1ec202cc3f100b104f6141813c836b011c0da41518536054217cc1df1e0618ba17bc45703dd03ae7908bcc80af114402b80ea85bb0b746c0404b80963c82177c44f08a235ca173cc1d03da306216ec24501090b6e383873a859f08f447d4139a1c604e2105c56d04150b2e6e580f51ba500660238018841b010c61b401f841a14c400f42c9839e088212ec04f1e41027604e825c858b16043c58769089e0b6a160c00d02090ade0e7815284b3069415b420d809a15b41068387071612fc12c420d809a0f5401382590419027e3b4878b013d0afe1f3840a857b1e343b5809f813e1e5204ec3a101390ade0f2802c855f032447242ab8192252a154c21515090a8608e8732853b091c0424291852e0a42149c2470221022622b808885230204143cfd102f101a6064806884ff08f4040427182b602fa136c29702f1098611e808484831eac08f42279dea047a111c8d50651088681b80be843b04742b442158d7e02fa001c0030cf9084e00185f2841f000c35c4203800623fa0fec00313a507ee0018f2283df000c20241d5800625fa0dac0031381064e001899a8307000c3dc417b80063fea0bcc0031de505de001897082eb000c313416f800625ca0b5c0030ce5059e001860082cb000c37e4163800613d20b0c0032221057e0018ad282b7000c84641578006410a0aac00312d5054e0018fd682a3000c401414f8006103209cc0030d5104de00186b0826b000c35a41318006128a094c0031dd904960018538823f000c3db411d80061aea003c003000d046600186d68223000c78241058006260205cc0b90315040e11d8f451246046c05c40ff84763d14221894480af0cfc02b40f1889e0aaa075c5a70b0103860d1819d033e077c11e896281b308ec7a28923005e02e205fc0030f7d01b64908ab300da3c8205ec1a5012d02be3b380ae8177113c1a187c7150502e622187a5065102be111809f95123dba04bc003125d025677a8a82811309044c640858006409a040c003202d01d6001867680d3177c47a40678006146a032c003089e25fa030c3b5023d017e00187ba80bb0d94222405b83d2000c816404586863252019c243052e3c3c0ca402d80063d02015c0031e0d00a61ca81048047177c20f82a11e9d008628582a88033000c46d400580063f5c3f490428007000c022831d063e001473e802b049203bc00c8033039a00b4652802300423fb439687d30052030c2d581fe8053011418e831f000a39f40158003049216dc011802111d6013c75986371fd5000e00c8033041e0114002831d063e00b46528e7d004600840018eb112aa2664822832503121cb419f81a30da23b8c3d581931c3609948538eaf18262ae40148eb3014e23ac689402b803200cc107802d059e07740028045063a0c7c02d86791d6a159c01982cf0cc607340168ca51cfa008c01080031fda0c94194812d0e5a1cac19f842300121b443d485f50456062448481a3021a00bc0158c1280b700cc2c68045063a0c7c0028e7d0ace0084194896710f900ce0228005063a0c7c0168ca500ba016c4f28033008a001418e831f003239f401084d51d6202541f98215070e15ac3b083130b9d00ce0228005063a0c7c0168ca500ba016c010804f1a26279426a8eb10066073c0888c1280b700840324033808a0c7418f80051cfa0084362805d003200b46528eb1039e207c02d89e5012a42e41fe832301b200ca02ec019005a011418e831f000a39f4010821300ba013c4ac832480bb011418f831d000a008400c802d2182084c6528e7d070e3fac2b58eb11d66073c02e86c51d5e173c810405d808a00b4010801921820e1c2b683851f163f4a00cc045000a0c7418f802d194a39f40118021110e0064362806100ba21d402f8821039e04dc48b8eb080c3001418f831d008a39f401080190d8a304c0168ca50046013c1928d13137a080a02ec045063a0c7c0028e7d004200643628023005a018441081a70042011418e831f000a39f4016801900463294443805d10860b3418986c51826029c68988eb1d623e4c448857109da2252030c99122850066022831d063e001473e80611d6200842b380190b2e09241678023110e00b46528325065204b40ea84e5009e25640a4882100ba210a00cc045063a0c7c0028e7d00c23ac42b380210046221c0168ca501de0c94194812d00321abc1b9804f0ba62564689826f1042386c02e805f0726210c0d180dd031101860228005063a0c7c73e8023004215bc03088911eae0c92030c56f000a011418f831d1d5e00840118887005a39f42ba857110ea22543f6886b03120ca42a1814f112500b60028045063a0c7c73e802d004201842b68701203101860028045063a0c7c73e802d009a1c44408402d808a0c7418f80051cfa008c0108ddb005a05d414883b50ad615b47598eb90e5e1cb43e98118805b011418e831f000a39f4016856b2032040c022831d063e001473e802d0ad6406427f80bc805b0114002831f063a12ac6ed8e7d009a)) (q (ReplayFast.packedGroup 6 0x1afc6648483018e3dd467d859f0dd105861a9818d0ade0e3c09780f502c209641df83a501320eb21dfc3c300ea047c66783eb175d0e964c480f51e42418404c803d074a16145df843518890e9667383a519c5096667b8bb304b233ea0b0cd2917860964699412f831a15bc1c7812f009e3c841df8409009e3c842378e65017e1afc2408c89039e0584467838d11d6398a240c61905ff398c17f8dbe877f15bc0278f210902238c0c6838f0912123c24f82b5052e1ab425484af223e0efc255804300aa330a257cbd5081e316a254c6190742367c252c45114e50ad66bf8c1b052e0ad42078ecb13ba32b224fce591ac22ffc3c38ef1093e0fe4648449f8c3239dc17f8dc6891f049405f87690f161afc24789f7093e128e02f88050943199414b864c893f013c790849f189a073c0b088cf071a23ac6af449f8c32126e6af82ff1a6d123e0278f2111c6123c2c280751a75125e2008c50891f238c15d848b9cae0bfc6de42bb93ba23ac15d8c86891311c4243c07508ff05ac6a244719cba015c6b2412f88e200ec2b7818d071e01dc0978bbf19fa0a5c356840f1a621864622412f80ee04a477884870b0a04bc67182970d5904be2c281291e9600ec30c847f0956122401e812f1762003461b44898ad604b489883d308d5121e2418cfb05fe336a241c6191872073c3b18cda871f03641c781b684f709ec19a4481837e0d9c385447f8cca192a23dc23d00c2369a23cce5100ea35da23ac297077d11ce6c180751cb911c667a81a582d6337a03bcd0102d633a2030c1a506862a0c03080770a9d11be0b5846780ea34f2204ce6900ea36321e1c07519a50eb60948ef1052e05ac1fe8c6885770e341d7423387a21e241a98099046626a428487ca8467013c7908232836f3d1436780b9042e06da02ec2bb064a0ca4220805c85770e741cb805d081101de223853b057500a606381170052111c233810114e500ee362814100ee00ea1c7c44312461b3c365823b0aae05b430542a983c60aa2140c18b0312073446e423392b60e3a0f0c069125904e60068138837b06f40f040f392b603ca0dec0c7078502e611d80b882eb06f4119413d894a04f20aec29b02e901ee1d68a6480d703d403d815d05022a4403582490622254a235c397073a0d8e15c8363014111a62b5838884470e7c1114175829a3d840ba4095823e115c04a4045808a326220dc56b22620e1c28085928603041401e82d88493092407783008197032c20d403f807e10521f1c6af07c511862308cf488cb1144881446382ce3732230c05719910af600382bc857f001c3fd878d057d102e1388105041b012410643e3873e0ca4211840a840f081c36a813085430f8c01141cb8542072a167c7051e060b3a22fc4a706e50b3e79482990966440c1678228827300fc09c440b88161104255810e80b315944ad88e3073e01ec19290f100b104e6053813888bb059c66e445b82ce31921e6c0090bf10a9e004856d12b6098c1e682a713de261a02cc05912c107862d981e088b310e430340039d26000c745444b8c2e1fbc02f4449867e25e217cc04305f1009e25f802686030c044d1824881fb1e240fb90a507ae407428780fc888b114c25d443b9396047a21ac29b081d10ce259897a85b3114402f85111e520b62218c4570c2a02ca1c2c3850ab90f56027852707aa3f52217c4b3085d0e3e1e8804f06a602641c741518966054218cc453063110be14d9128843f255c10f8f68885707a40a7410b86721c44874410784ae042c08389d50421053e01f814e885312cc14c87788843115c265441f85321cea20dc4730162106c47e810a883b0edc47c42cf859e04ca20dc4731e9d053e00680a72056053a20cc0170125105e021841591a20492209c21507f9104614b840f80860ff4206c00d0541101e1cf8f008227113c1cf8112804f013c013871285f300341e741cb852e072c17c8134880b29ec0404401852e0ff6021859087f7073c13a43c58086073c1e243f980860b021fac1310cca1c621f9c2a103910fbe636819106be0bec050822d08da03b21f6c0bf052e413a1f5cee313c10e9e02183a687cf011c46840bb834a02ea089c1e706520cfc2118113066101861a1806087cb04943c584510a221f440b843e3845a031621880c480c3018419743e188a226b21efc4371e550f762b3804f004e14641c34227844e2a0a1e7c3430fcd078606381e108f2095c46542a9805a29fc15443c9842a071a1d2c1e5048a0e92196c23b06590f1e0f181c4878b0a5c11043c383c2132412b802f21410efe1218376877b1d2c3c2435d86ba3c820b7c16f1ad10eee39389a71a950ee63818128876716dc2d043af839e05821d3c1cf00cd0e963a381a31f521c7438f8ef11e063e8479243a381921e22088c29700860442159c56705650e6e0d18399867e055a143c29502230a1c088439597f22ae45fd439384560212034c0690cda03d422d8698872327547b1438b808e0a421c4c5df0a790e16474855a870302fc35f85b086ff0d3424041ef993e07bc64c4379801a301a1bbc9f5039a1d421bac1e3052e07121b8cbdd001a31921b6c245012f025c1b5cf8f01090da65f2800d18e50d6e61d800d17690d66627800d17910d5e5e2800d18950d56600800d19250d2e5fc800d19150d1e5f9800d19090d16608800d1945) (ReplayFast.packedGroup 6 0x35bc75380ff193904de7e1801f0e3e359c3638fb8816b35cc65080b51d59033e00381371c9605e46aa802d000e02fc79a86bf019e013c0c18c8500861ba4724812f07ca39020c1c7891c9e0f2c6dd84b301a2060c7234179800e04dc06380bb8f1202ea09bc13700eb001c03a816b1a7104de0168007018e1e243c980970796017c0bc81e31a220b3c66e4067812e019c1ad8d11026b04d409b82970f79019e1e3829719460d140338c1083f30cd44a382830d9907c614b805f017e3c0c35f880e837708dc0eb818a80c301846e641a5801a30320b2c7e31ec900b601680c91f66096c01e894b000e02fc35f811f1dc60aa43748d0a817b032421c8992805b00b400380bd1c8505863a988e9019904be07a8e48817b02f417a812e817b04bc0168007017904be003802d0175033e00380ba817b39042b6804f1e420b646aa40bb855233c2057c0f51d1d028602380431869025e0238043187501760678186807708ac130402d8df602fc1de800702d6375a014c16b19b9009e0b58dca803f0ef41714007805224ac016803b000e08cc07a83530179001e014801f041600b4643856d0086025c027812d073a02fc013800700ba00345fa403b8052082c2b6802d003e238c0d28e51190e148c013803b19e62fd4023800d1b7a078c0038165041e053c3c68e5703460ed41f18146805b028401682f50051028601680bb0052082c1a9836d05522f041fc8c46805b00b405d8029003e15b40278f21025a0e741cb802701420ae419384a702e608ac03a82dc80cf0c7c248402d8176007c05f82a9077a346200fc02d0052007c01680ad005202bc0978c891cc2010c0e780671cc605841608bf6825f04bc01480af005a15b4027812d073a0e5c790802705720c9c19f82d90b1e358a013c525004d027e02b8125013e358a097c0af025e322401480af03da398c05f86bf1e6a010c374412f8052048401481ed015e00b40dd856d009e04bc16c8c4d074e357a0ddc25d005906e62b685f8815f00b405d804f1e4202bc233802d009e3c840c683bb009206e2057c0af02d601d46a141b9852a0dda0a4c90b030d035e06e875d010500b6014820b005902ee37d8028805b035c014802d02c204a408f8ef11dc6167c15486e919f500b606b8029005a06340db80bd03da167c0a482a901750586346805c81af0584154816b01ad0586014816102eb1a2402e4161855205ac5d883f9186d02ee67a8cfd176602ec67f41499cbe39ac1a582bc821f068c09c40d799ce02bc66f402d8052069425f802d073e0582016c029005a069425f803b02ea0cac087814901ae05862858974821f00a42b6875702ea3d640d285250c8208dc087414984ee1a9c073402d8ada1d5c0ba8f59034a149432081e7005a0c92087c691011606e40c3821b0ab500b63468558805300a478083a1005901ee780818b13f63c22016c029086e3c0419383f7005a10dc06482fb102601ec03683ef023500b60148069086e0c9c1b2833f1e020fdc0f580c905f608b40168813053e111c017803d030e0734094811f1de23bd41988143039101ee1878813029209f4072406d80d2117c636402d886e00b463680ed06ca08b2016c361072e0c8a014c02900f60154036839f0d5e079c19486e501de00b40508501021d04f6120854c805b092485483110d0100a60168028824f142419e40ff84864002036c05500f605d403683630ace0e7c2cd81d30a7a1a5c2f140eb9ca205ac6ed4097855233ca036c3a906250186006811d0dcd01562218f4512461b3c365823b01fe049c09e4029805201b403080eb00aa04bc04b80751b0d025e14b86ad015e06ec0b0804308ea366c04b8d9682c3015c62b412f9cc2015c6ae405580aa04bc14b8619078e310c66880b5808611d2030cd7b00ea3952014c0c70f1201b40f88061018e1e2402a80af02c20a5c1e380b51a5a18643498c430052049402188d1177907c61548d14837718641d084a51b2d0696235832506520d7c15c4161855234ba036c06d073e1b2c035406d81ea08cc03680eb025f015414b80b5838a0f1c4dc406d831a238c11980c71e4201b402680b5034a08ac0158054824731040068bba81d7367403a8e74817b047c1548ee3176633ec4f08cf680c30aa468f4055855233e2016c2a9025e05840c6856f071e013c79080bd005a01d40b584a31a8100b605e80610376013c7908233017e1afc01682ff017e1afc2458057093500b602a88eb07ae1f04281901d03be07e40f8808b2146068c01640bd809e3c84119848704b1025e02a88eb0d261f02030c18d0ade0e3c0278f210466025c05e812308f20a5c08f807501021ab477a8ee30f563614075823d134e01846c4412382460a5c35680750946367a091c0550956277414b8183056a447c25740bd823e3bd477187ab04f611e45fb8e5f1ab202f454189e1024608f44d580611cc509ee08f8ee304f60aec02b8bc71ab627846af42bb9ca62fd44f08e5684f723ac1c689dd04f6015c6b083af189909ee15d8e58812f11cc12c8409012e047c02b8ee31b2a2f644f08da2812f02bc08f8057012e3bd477187ab1b2a11ec5ec425988e239a20d2c27b031105862b7818d071e058403b8259034a0a5c1d287930c321ab41e143a5852e0e942098c44874b161405f86bf080230da12cccf519e6047c05f80571dc6)))) (q (q (q (ReplayFast.packedGroup 6 0xcf41a88319000a05a46a983c51a9d05a619e831900a209cc1af87af06c205a4292869e82d304040b483d486c303cc06185270d3d0d7e19e8351063203cc002833d04e6010c004835f071a0c941aec711018503ce4c480f2800b351c6af8d5d04ca073c6ad891d00090c661a8833d001207b42b580f50cd60f34096838d06ba351c6ae8d59189a03f413981cf1992046418c435d867a00242b5812d071a0f341ae80fd04e602841af829118bd0d7e1488d9d19ae081c5ec435d9aa607846a78c4b06b719940e786ab08010d46003833d867a34e21a5c3ed1f1e055a1a3c01f1a910cf60b58d54866b011c1e4432384e6301a099cdfb0772012425982990266052c07a843303be407c4db431f803e0c760b58daa86332fd4189c057178d021e66e80871a110c466d6816b1bf90c16630816b18e10bfe6b48e931d220bdc74542f3922a07120d2c1a5193d0ba61fc8c7c85c7396472d817b1ca50b7e00690aa84230c1c175821085bb430c2ad40ff809203fa154c01f1bf901f61d5899100f90a0e7b98f628097012c150421b87460a820f0ce0702d636d20b2c92b080e0f7c71e8e3718fe05946da41d588460c9c19f822b0bd6086a0d4c1b50541056601e8f5c82a301dc6858d0903fa341a09dc1df0791044e2988641212d035e8658fcf03c102a683b874f067501de03b80d70152044a06bc0d705bd01de06b82bb1fe204ec03b40559fe2015209dc13b02b2054466d415984ca075410f82910086265c0be8c3a827701a40ac8291132e04ea0acc06919e904ee0218c3e8153035c15d875f03aa035c15d813b065602a40ac810500aa0d6a0acc0d705761d7c01e81a7012d04ee06b8a810575035e13980d68247177c0d440d784ca035c0ea81590cda048a06bc0d706560754054813b04e6265c06b8bb51876025c20a40d781ae09cc0acc99706b6102a06bc11301ae075409dc265024717940c140d780b2035c01e85651eb207542f2813b00d2341c6828cf11a1e187c7908cca81af04140ea85e50aca3d6409d821f04e6017c09487b31de20aa40ef8f670bca16540c58663045605642f880d7024618b414142a984e607542f285651eb204ec0d0823d0552035c882839319e10aa6091831705072f040068c46827706c47e38f5f02760ba4154411384e6044a124c343099a0ed44f9813c83ab241c0e241d385ba2ed20e2cf7103a60a0a0a4c6c1067102a613980a90227340c06b8c3d07f22eda054c1210152341469182651fe20aec68e862d00be1ecc1cf8249063a0ca2054c0a91a1e035c092805719aa044c5e081af0291044e06b8c47001a071448840a984ca113c0898d071fe20aec11381d502522ed411e8ef1035e3eb40cd80a9039a025c51e424192b603d41a881e704810b8600f82a102ce007c150808704e62ecc3368d0119e2186421a8c38810f021c16fc2cf0575021e33682df1a6633ec02f8f03010e08ac03d8d0a85bf19b405f86bf0e960b7c1478d0085bf007c15082df05c2099467b42e18cca04c43d487c90b72064c2bd8fbf19e10b7e05f874b0d7e021c11587ff0ec50b761a18d06859f19b403a40d7a20a02a482e83b103b6035c1e042bd848e1f8215dcce502d633f215ac043001a04d2154c2010b96156a150cceb02d633620b1cddb02c6344a14fc3431b9d09664878281061e0964851428194ce243c045824f05010a0e12c81868503243c4fc819e84fb06ac0c3427b8a62149c080812c821f0d0c0874279846a09e402e40cd8362033212dc0f5019d0936126825303a509664fc81d314d505867b881d30315033606690c302c109160d88189201e00e406690c30bee23a2120c77105e6174418a82e0845b28fc777818a845305ac6db422398ea010c1608be6843b05ac6d7421ba07a06220dbc0d9036d084e6a3820f82d634d2106c213151205ea0fccced1c2a0e0470c41e59b8a0a6c73c40b5809a15ac05a407f809a0e84408875d00fd078e68c81ed1a2d0716023820c831b068c002412b92ee11f40954183873e0924194884d0b3505e63168ed082df01240218c6882cb0a6c2094045808a2e9a0accd071a1a3e946874035931e06fc0a083672146253c01a4029852a00a209bc22b07d903fe10e880107e503be1a1817a819f0e7c357822303ce0ca41b980ef0dc902f667a82bd19fd02ee7d98ea48053012410e401f800e00a400f80c9017500a600f80c90f12001c01440b585be03241504029855200a203ac4391e8a1b3c49f80bd0bb624c41668159132e431a033c23b04ee02f2019c165121100b61ae818a803f007c0038e43005a3a5414b8033009e3c840b74033800e390c0168e9506ea341200fc02d000e033c7a2823b039a007c1ae80331c9e35541e58dbb0f6a1d8c0f28733025e1e2c2328e4080673d1411d801f06ba01d200fc6cf03463d140e6823b005a001c0c6801f050233c40278f211aaa00cc88280b51c9a3f0418c84531e6a3924097856b09ae3902019cc85068e010c4c5811d1c921c843358fc11c99007e36781a3047600b4003818d00ce01348828281003e012c05a8033048a3f0c38f8f03079608a2019cd7300663ab205ac23b0d9e3d142eb830503f1007e0c68d11052e07144db80f50ad619ac681801f1a1d019e36781a31e8a0734016800700ce013c79083cb038a079407f80f50ad619ac09b80b481ff) (ReplayFast.packedGroup 6 0x7c012807d11c2383203ec00501d209cc31081ad00fa25a4081802500a6300c74482b5132e325203ec003004a014c002807d11c20236742861f1d0d01f634a81c4804b028c046807d0049028e03e803700a609cc04c80a302ce373a051c00500061144113409980a6059c5ee408d800601f4046800508a2002435b83e10a2212ac70c83b50e25023603e8daa806f00dc001800500ae099400f803711c60c4201bc265063e014a012c053000a090c0fd8197032a04940d181df000a000c2288053048600243b486f3066212dc07c80f7067e0ed40a5808d021a009405180371769014e00f80af00a603247298e010132000c0028dc1054e2384736842f01510326002800300ae0262057c0050006099404c88e300ae0aa204cc0531c8a007c1328dfa80a7007c0298dfb0132390431081a3025e02bc72381570b72047c19f87d306720ed41e8914519e102be1398bf30012159c06882b304c6321467883b50855026600280030656014c00f8dfb023e3bd424a8273090901f600280570005014e0018053003e01f46fe88e10e2a03d47018c711c0a073c11981a880fb01f400481a7013202a613982a70e2a03cc6008dc91ce639ec21a8c9281330c3419f8621035a068c004817b0132069c00280e9020639c204cc0030c420c3419f81a302f6001422982990516049408f84230f161eac19481710a9e0e342638633085a1b2440a80990152073c209815f0562442a054c0f5191d01f600184030372321c021827305822fd2029c0570009000e0648002808330c449e8c0e80070104001801f02d616f2020c003003e37fa001c0a9000609940208e5f1d5e16bc02482951f921b9c0d78c2111a206e46594041800603ac48e80af0082014c002811f02d63bd40598dee80a7014c02082910df601f2061c00501d204aa03ec16b0e49014e0548003037205ba020c00501d202a47b88103001202bc2e180491cca05ec733827300820c9419380d503160734029813b04e62fdc00280e90012068412a81c10b1208046444041815209cc00280e91ee2046c03e8041030208dc0c3827d04a227e417881a080fb02a41398bf7000a03a400480030642034c061852707e201f41ff8c89095a0034205410381b2040a057c0a9067e0d0c1938207015e2fda103c70d01b64052057c0a9064e002406a870d02d62f82054c4631c85000e13980a9180a000c13286fb040e3a2c0578e95041e3a3413f81fc841f034415a8c96840f390c054c0f3000700140748003040e3a4a001c265000a083c0548e431d22091c1b58002815309cc107800501d2099406b852b21e208d4054821904763d1407386070c160b444f285d903b61a0a10cc11b093a0cea107c00501d2081e070862103460c3419f8265040e397c733817b1cc9081e103826502d616ba103c20702d6273a103c62103460c3419f817b02ce1c8a0c0c181033e0b540ce413d88ae236415e833f021a4052099c23504ca00243358219027904ae4e1812b0c51031e17a81331c3100160638004840304e467a41f784021fe413e41b9801206e41ae4173998234bc09c8c2e82db04e464641539bf20a646f94127862a0c3c0ee90ac82170f4417a810a821f07dc483845481df1ebc13540e184e602e449184a7072101060b98328807f14340934005800a0cf4020856b079a03d4004801f034e353c6bd8c5704ca03f41378d8f0c4233440878bd0800b0cf4020856b079a03d400280090ade038418c8265120e03f4137812d0c420e340d689f901de086409e8c5b057600fc5ea413d8ad604b413d8969047205b420d860b07a608c2070c319067a01042b583cd01ea00140048265120e03f4137812d08aa18841c681df034603bc07080bf04963172077cbcb18a2081c66640e1817e1afc8228c5501de2e92020c13d02a60cf4470800501c2083c0208d9b1b3a361c15b8d7b0852134215bc2651b1e00146cd833d061a0d4c310833f069e068c1c8817b01723662020c20f01c2054c19e8041058a0adc05f8d7d1b461afc38a840118b10b16132833d1af20c341a987150c420cfc5e78c55034604e41198cce856f0cf405f86bf0532360c1ae849685330c341cd86208083083c0708153067a0cac1ae80411b1a162c62982990825010623f8005067a049405f86bf056e350c62e85850082369446880d90e790ade21484011891083e0708169803e083a070c005067a23846af8d5d1ac603840038d4681c335641328d5b00be04a43f7898301e2355c18680e10731054e0b4833d001223842b6812d071a0f3415381531af635f46bc82b718a1054e19e88e112560c64139800502d215b41e682f902a636846c48d9117a60b1462c42f99b36361c62b8d8f17a20b1622782f882a70cf4004856d025a0e341e6892b02a6314c15b8d8482a70cf4004856d025a0e341e68005025204c43d687a702a60b146c9415382a61c3c0e681cf06863eb45d24319803e084a0b4c01f04ca084a002c33d11c2001409ec0091eb9001637d831906a20cf4002816906be0d8409e8d47069631321b0c351067a354c1a58c5e86bf0d4419e8d4f18ae0d2e079835c827b0d4419e834b04e603cc1ae8c5918aa2e942dc8c510686101409e435d80120e841ae881086970cf46a88c4b1a9a204419f834a82d30d4419e82651a96351c6a98c4b1e56108c33785be800b)) (q (ReplayFast.packedGroup 6 0x3ae1388cca81cf06c448181ca80db007c78083df05f610dc1cb80c500da09cc08b8d3481cb3c0421b819113f60322071c23b08b1038603482a881bf393c7258e470cca15ea06bc423031d035608c87e90271022e12782530115034e29385d480a7014c0d883850fe6044c7c9405380a6430c3f990968007000c1964033800600ca064c0030fed031e00181068047000c01140c58006204a057c0031ec902a6001893a8137000c07140998006037a046c00301c902160018531018901f669382e119c101ce61f88d11771014e0d682dc8017002c6dc403f80061e2201bc0031ee900961848210801705ac70540098006002a002cefb0007014c01b801f000600246d5829500fa009470b800501d203d437d80c7054a0a844db81ff0e8225b201bc07d01e60094004801f006e238471c4037804a007c004808d00fa03d40548e3b015e38fa012c053000603ac002400980fa188400280e9013200fc22a8307004a00240d387151f7602140c54025800a03a403e8099007e11540d08003080609cc01b80d70a6218841758009004a026c49c81ad043243c4064818b00e6039a064c03f010b068411e8084804b00fc0d0823d00a60e4c0c581cd004a014c22e805f017e3c0c35f828f036a0b2a042c22b010a014a01fc621007e030e11b82f113f1028e0b38370807f01f431081df006e062c0e6803f13f207cc0fa821f0146441403b817d0132000c201807d04e600dc00280e901ae025c29890e9076a00140298579038e1ccc1b8811c814701f4310803f13f207d40f98199031607340ef803701460cd40a840a38c42062c01f8fbb0e2a01f201fc07d0c4206b40c58273000a03a418381d703b20b34051830d069a046c0738423057200fc061807d07b624da061c07d000607dc16983d88147000c201818b059a01f431081ad006e0264139800501d2035c878821901cd026603e80f50186000c201807d04e600dc0298005001202640518dd30dce1c1c37d810b1d4e342c259841e8147030c31081ab00a6059c1fc8c65120a1a2c3d78dd90702337204cc0c304e60262046c037011a028c13980c90646030c61440c9811a01f401b805301923a6c15387151dbe0ad465d40c9806e030c37d8e9d00a60a5c01b800300fa028c1398403000a00246e7810b0dce12cc16d8d06818703cc03e40a3803e00dc03e8e11011a38c41a98beb00a61bec38a8e33056a31e2046c08d003e00dc0518e33003e00dc70880a9854e01f2051c08d00fa00dc31081a3014602a474e830d0e2a0cfc65e8139046634a2054c07d000a014c01b8009054e03d42b682f51d32098c68383b50c62373a051c07d04e600dc19182a7185502360298003088a001203ec025006e01f40468ec10006100c00f8e1d1cfe014c1398c15056a06e4653408d8006100c01b801f004a01f470e8e7f00a6001437d848d1bba0a547db8745037223847788ca707fa3aea03ec05300060014061861f0192009403e808d11c23b12046c07d01460014064801f004a03a47f880e11c3d01f6051805300060014061861f048e114c064807d004a055414580850c56108c115808d01523b2a061c0c301470094051805302d63792061c07d004a030c37d8ecc8187032401280c301a603540908dde81ab05ac02940d3804a238476340c380a604a477880c9003e0094046822b010a08f40618e230342077c1a48de28187014c064808d0456021411e85b9003e00942ee80c301a305ac6d640c3800604c43d380c90806188435180c28193009401380528153176430340a380fa009405180a91d0603247408003004a014c002844507da0e04743822b1a061ebc0b040c980fa009400180a91d06028c0298005025211147788e8707da0e04200822b1a0603bc64a40a980fa028c47080a90006100c0128053015e06e41398cab056a3062057c053026e0232054c00308060094054802500a60a5c02182b51f9206bc60b40a3803e009470680af03c2028c4708e1e815f009400f8037036e3832046c18b031207340c6407d803e0094029807d011a02bc71282970192388c068866b03c10346012801f1c1a014c00486190ad604b40698c74815f009400f8003011a014c00281ed12d202ba046c0030b3a0094029800504e603440468c1f05ce25a430f8c1a811b000c03e80d100a6001404680d501d7114c123844a811b03ac002808d01a2009407481ed01c23b42075c003080601f404680d1004a014c002861f01aa07b407581b9196103ae0128143081d03560028621035a09cc533859d004a03a4769868f021e115416381e303be32bc023840d20890236068802500a6000c0028e8903da25a404640d194ce01f42b7802500a60a5c06480d10cca035415a80eb1d0e325434a890481d700940018403000a06e407e8c67187a12cc0ae40d58006100c139802500a6002460181b90ad604b45d480d3871a0d6a068c273004a014c06882b5183619ac60e40d1804a03440698e851d0e035464a40d38006100c0dc80d281ab095413c40d3804a32b43358cae81a318840d6827314ce009485281a103ea0b1c4fc8c95026632b2064c05305260012057c1e10c3e388a051c01f004a000c02985851b5901f60018403003e0094029807d1c3e3a041398c1701463b2415a80a9837232a2051c003004a014c00281ed12d23b1c30f8ec480fb) (ReplayFast.packedGroup 6 0xa841db81e900320494094843b0ed23bc41978275067e00d46368e12806b073c2dc8e11102231e2016c035005a00640208e6f082624ac0f24041805a0004074816b00d900d601683df191e05ac635402d805a39240948ef100323a7c01a8d0b000a32740608dd2806b049402384d307d2374a016c01f1c2900ae0ea85ee804f007c7024019930a01a4013802b01c2007c00c8e248057009c034802b080e3902015c01700ee011c0348985004e050c2b08027130a01a40a18997080e32546018dcb001a03fa013c027000200b401582f300ed00ae2038027005a261401a910504560f2c0154035800209cc1028259193a0fe4605403184ba032a016c027080e007c4cb80170002261400582a1008e0fb4082822b005a0da2013c407003e37ec4c28075080e009c02f811f0fde1f4c0188fc7047a048c0d88e491c9a184c315819d0ab6077c1d940318246101c722802700be1fbc7258e4d0c22080c2238457047a35543788f14804f101c4c280690ac60c6c4be82731c9639345f981310f4e033472284d9012a18b40bd8d550a92068c14085b703b20612011c25b0305007613a8f110391006600c81f0801f0994000801f001e05047c68009039a08ac00e8005006a244c6d5401d828206fc018400f803e09940078019808e010c02482a1000a3182007c00f1256099400f800b06161da437180170542134c00c88d1003a0f7c63e401d876e07a420c832e80330a5c20e8bee802f0974000400f803e09945f2800f002e00141fc8c72802f007c0fc400f803e2f9470a800f054226dc1db814f055e31ca007c647003e03e2000c02304ca005c00e802700020014007807d0bbe004c00c8dcf052a154405a8e98803b0074007802300021a5401cc1bb1ee227e402e401d802e003c011802700020014139823f010e05ac6e9801b876e04a44c184cd181214846054017932e0002007c01b0032008c0138001002e00741238005001e00e449e82bb05ee02046944039801e006401180270002005c00e8273000a074c4bc401b855e000200bc00107be00040028d0f001f008c13982710002265c013800100a2006400b8457048e044c08f8ef512360cc407b801b04d2124c00786f70229007612381b1031208ac11287431dea1c6c08140178002005c1ef8c0e802f008c0138001000a00e419f83430036005c00e804118da3a6a020c1b102fe425c14288cc8073008c01c909501ca008c0138001212a07340d880051a1e240c28a80bb1d5900e601180390bb608d405480e280730004157800107be0004034836f1d423aa47568297028a1994152867f159d00060118027003203ac01c80a10002019c086810b0bc2010405f805f0dea20140448cc7197e1284662408988ae091c04489bb12f1010607580390142008c013800100ce043408585e100d20064051800d1e0210dc1c68327067e25e40208c3306b630b2086c1af1f963ef2085c02701d600e4050800100ce006403480130147069419b897905ee0de40224001804603ac00080a31f7a077c0d7819f047a03ce4f380be814708fc05140e785220d12051c0eb0146008a050c03901d6008c09f81b101e642540c481cd0456244c1b84039824600e2044cbab05ee2eb201cc0eb0046009c00c8089027e261408581b1031208ac09f80010142236419f801b0072039c6084089804e0064086845701120444636828d03dd044600c8449004d022600c8027011203ac00680190046009c0888c0705ee0a346064113853a0062088c70d045604f2086c02301d609cc085c407066d040e123843081e7013c0d8823f212a062412281b3133103ae0ac8553004d018e01e8008804f00fc0348027006e008c61e804700c606bc004883f052a0fa44ff817680c7009c0348037020e3252029c499031d013e49e823f00a5009e034804f004d014e0299094809f24ac031804e810b010c00681ca80c70444011404f804601a413983f9183d008e00f801901d603cc03184070ace040c14b8e150842008c1c48db680470a5c2108567080e1544150804f1c2e008c25e84b9010a0f72081c40701f2040c150406381e600dc00c80eb0216191c086893d05f6059411682a5021e018c0b58c6080c70a5c0218fc900c604d2087c16b1b61018e14b81cf0cca0d6c54b8063042e3f8c4eb410d82160a5c08680430592384a086c10b052e31f402d803f0541042e07c800b054224ac081cdab045e3852079c01901e6101c2348103130a002a081c9bf010103ce2b58fb300160e2401b80190252020477882471902100471c40eb80d20c42050c4570579006600c8347007e040c01b80a101d604741858103007e00dc075827101e503ae00383568033040c01f801901d603cc0238107179235d413282d7055e35ac2238359079d03ae00c803f020601a432382970216332c5e4804701ce0dbc6b5834301d60d644cb814500ea35b433f8d710cca0a9456740eb807e03aa085c103020f0bec21b807b07be157c062401980d2041c6be801918a20abc01f8d830702333200cc069003219b46c1401980d2040c5e5800d020e35f414b8019007e3332083c10300d22f2c00f821301fa3334023810718a2003408589850396360a085c06902062f2c6bd84111f66360a083c0690c32359a081c27302d103e6155800a81e719b466b40ef83d2056c1db87db0b49))) (q (q (ReplayFast.packedGroup 6 0x1da454085d70b7200bc5418343088e1524315862905da08f413c808107f2328a017cbb5182200142008ba6805300745408bf3006e0fe4642401d803a09947238e4b0052355472281290f5a00bc09780370b7232140e781b501be0bd4678402f8002017c794811f12363bd47218b7316ee00b4228851105fa12541448a83084a109c1a084f30eb600fc37c8cf11b7605341334029800239147218037190a04a408f8ef11dea41140ef80b11c9a0c5c0168065089e08f4541819b035e2fca00ec265003a00dc0928029005a018464d804311a200bc6044061805a04a47788125006e018c22d80c111a200bc5ee40339d2e32640608dce805304a477881bd02ce37546eb8dcf062e077c01490451ba100760008061006603d42b580fd003a019c0348d0480cf00b416c8067060101a605f815b0012019e0268167005e0dc200ecd6d1ae200740f68d7480c30004019826501ea15ac01682ff05de047c38d80611ad635c43088d7280c3000401682ff05b20c04026810d014500ce0948ef102ce37446e9803f19ba07a48228029806e319200ec0011ad2161469c401180a609940298067007e01dc00e802d00c200440e283070066111c227845100d200a417786fb1aaa0e046ba4029838a0c1c01f8077003a00b40638029001a03ba034cea5018e35ba019c05300ce004401f8077003a00b40198e99132e2a0c64e876b001a10fc6e9403380a6019c01f8077008e0074016856f03d20edc4d083330a3a1d942268ef1012609d405580a7055a074439b87dd044e0b0a014c997194100467b8802903b20a040ed8011030200ca014c563007e01dc00e802d0316061c11581a3038a07d4034806d001a04e4014829e80db158c1248997193101a61248e4480cf014c1398bf300a6265c5d38043050e2f7200ec009042a0acc03b8997012e03d42b3827304ca007410f81cd0b2e0dec0a440618002265c64b806700c23012033c0011c861c347d6822b039a244c6e640618002390c021806080bb44140194053803e0c746fd404f803e0c12025c01f1b510126269802c806300c40014035806e312a018c0b90d96248c06c84a707560dca016c031005a2f7c1fc883f001100c60188035009200040b58e50809301240b5802d07f22fd2024c04902d6321a024c05f1e52082c795842321e605ac72e4035800200b473e8c031d02012401f811f1a0602fc09481250dba1c243d6895d07f2325402687931ace05340388091011e0ed40ef81e91d0615ac2da9131070e16dc255838d038615f2018c02d132e00c460183f9192900c64cb8567005a007c1cf81e70d5e0ca421180311e3a12ac1c183f106e609941114031800202b44cb802d182632940068162805b007c016402fa09608f47de81df001200f4079402d84e60c42012d05102120292010c001201e1a3c2f14003888601540014019838a09dc0574017837618841bf89f90546009400b847704a63c5200bc0050c420c343ae88d300123dc413980130302005c0648f830105005e06e82e48027062c03780ae800f043c7014001800e006400081eb086e3c0419383df05f63d7409380c506fa0dec25380ed028e0404017846d1ec5003e14b829b1b51000600f800102d6003a000c0011b55003e6fd80018002177c8288006800309940038fb304e6001c00082810026003c11b807a8027001c0dd8280801f0b3c00380010502428c0d1800f088e01a40098529131a0b8a009c009007a039c082400f802e2b240c780010c42003c0cc86ed01b6062c0e681df001200f41e4400f800e299c00c800f01a6004a000c2cf0032000400b80690042397472d8e591caa394c316866502621ea42f885ef0456108c0c7809b093a0a0a010c2cf0002005c0108c011cd6089c22380ed1c9900860008125005a00845ff80951ac100b63b4800100d2356c5fc80b3020e1362010c019000204c43d481250c5a00845e38d5d1aca089c332844701ae17ba010c769000201a405981070909005e25e8013800e241c34e400f800e068401080a4800f007c0098007002e003c0168fc71bf500b60038019009e001c00f8017001e3814102821a8027007c0168007002e003c01885df002637ea018c007005a005c007801f04be0fbc6fd402d84ca001a00bc00704ca01a40298017055e007c00580bf0d7e038400085b10095005e00f801900d2387c63a81cf036a086a003c019005a01a40038e5502d6377a003c01900d200b400b893d006a395c75e8ecb0002001c018805d1d9a3b3c10481310c5a0fb43d387a90055001e0038e20806b01a4016803501c2007c068403580d200b400b80351ca605ac6ee40358b7200d4495893d00d2000401881310f4e002401e8067039a061c0c581a30456152c1f681791da5019e0348143044100d62dc893d00d239644958e5d026219941fa87a714f2064a00bc017005a01a47204017802e19b401a405d805a00640348ec302523bc41578de1018232aa01ac02d00d200d47678d17008e0a44029c01f1c4100d60168035003201a409483811de234542008037187900d6000801900d23b2468d81b5039e1e4c658402d803200b41d180670bb6178402e803504e6002421b8069064e0ca4181837d00a60dca033c66d074600b400c801300ea017609482051e9633c415d8d0909423442020c3f9193500d601f801f005a) (ReplayFast.packedGroup 5 0x3bc43d587b3003238bc71d8e350c5a199401585f08033007c00482a104ea07340c5818700fe08ac0d180191c5a083471c4019803e002433281cf1f7e064c63c4017800a005c07880188037002400f800b073e003c7bd859a8033002400f82291c11005e0008009003e004e6ff8001003e002410e401197e20fe464040038d96110c7a2823b000601e40464009801200f4008819f0342077c05f86bf038e0734061818a802300fc008801700260154008801300b2099413980228027004c00d8621033206ac11e8019002203d400986fb001200f4148862103460c3419f826504e605cc0b581528037004400b80110c4206ac0458253061a0d3c1398237038a09dc04c808d01f6110405b401988aa0c1c0ee83930315005e13280168027004431081a3061a0cfc132800904e603d4026871702fa0064009801d039e006c647401d82da2fea00dc1cf02ae322a00cc621061a03d438b817d04ca33e467b829919f5004e00982750e5a1b443d5839505be323455c8c8a8027323c06a8bfc802309cc000801b002600b423080190021006e004803d04ae0064009802d000209c405e4019802600b400c825704a600e400d80f106a90066009802d0032095401c801b0626003402b8c4c803700045fb800d191100660008013005a08f409287690de6027c5fb8e671ab2115c4dd80b28027006c7b8826104561c34004801904d6094c0094019805a0074130822b001200f40c58019039a08f44fa8295005200bc02b812901e23bc413a8025038a09340108da0804b062c00c8189033209dc7cf808d087a11040128df6805f1c3403b8277024a02343c584230f2a2f044688c46805300040c58189001200f40e681990e1a00a4129824d04d609dc7cf8125011a10f42208073000204a47788275004a37aa014c18b031206ac3868f71015e004c7f182cd00b900663868f7104ae09540e08018803b00ec3bd401b8f1e00c2008c125008e0122002c0530022099400e8029000a04a4778801b005a00bc5408c0b01fa25a45da838b182100be000805f1e06047c77a81291de20fe4017866b051e375c6e6829f1edd00be01b8c9c803703d43f28037193a3a7c2008ea6800b00a400e8265000a00dc10a8032800b001401b87e500360a5c0218041005e00b2020c0010656010420b84131811010e01f80970ac1010664b8ca1008a163a00dcca31d46073c0da803f1a21001637d8a81000a00dc00d802f19460fe4608402f85220204021823d03fa326a00dce9d180e021464c4005805a1bec0948ef1003600cc74e80050702341a00dca810b3a006c0178c091a120014020402f823e1eac0948ef1024a)) (q (ReplayFast.packedGroup 4 0x7a400886fb0016011c136805b0536012a000c01f000a0024000803f054200441a980f517de1bec005804718fa003409a80268003001401680370002007c004803f0542069c00a80031b6605ac0134003800a00dc000801f001200fc1508047002207b410a801a8003000c00f80050012000401f82a1008e004400381cf0442003c0ba800a800f001400f8009000d000e0028009009d00060168005003e00440048013054200dc001800103da033c005801700390006000801f000a002401b80130542011c0168019034e159c1cf81e70652005419f84231c4e31f45f7800d057d006600f8005001200dc00982a1005a0064005801d02523bc4010802707f631c2010c01f000a0024200838118f90076023801f000a00247018bed18f60f9c18540198df6004200bc1291de20494002801f0012013c1f38bdb07f9000e001800480270004016801700320014795881108460cfc00f80090b0e004a00cc005003e0024028825d0069005e002800904ba007c00b8c4b07f22f1200bc001000a007c004805718ee0fe45f44011802e00b40028009003e0d4c01f800303c2090400c809d003a00445f583f918f1004600f8009054206d40e6818b030e08ac0d1820d0021007607a82e917dd006600480f50482007c0f0803f001601ac094811f00be) (ReplayFast.packedGroup 0 0x1b8001003e0014004803f0542))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30300 : (runProg 6 (evenMask 217) (s30300,get4 s30300 0) p30300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115 h127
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
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s30300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1198 u85 85),Z5216,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),(R Z6837 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R Z7582 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z298 u66 66),Z4363,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1456 96),Z5374,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2239,Z6969,Z2239,Z2239⟩,⟨(R Z3207 u128 128),(R Z7736 u34 34),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z557,Z4811,Z557,Z557⟩,⟨(R u32 Z1636 32),Z6018,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7127 u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3443⟩,⟨⟨(R u82 Z920 82),Z5018,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1912 101),(R Z6533 u34 34),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2763,Z7368,Z2763,Z2763⟩,Z3684⟩⟩,⟨⟨⟨Z159,Z3995,Z159,Z159⟩,⟨(R u96 Z1247 96),Z5252,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2135 u97 97),Z6863,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3035,Z7601,Z3035,Z3035⟩⟩,⟨⟨(R Z351 u67 67),Z4531,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5539,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6999 u34 34),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z7761 u34 34),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z627,Z4921,Z627,Z627⟩,⟨Z1749,Z6106,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z7154,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3505⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5068,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1957 101),Z6682,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),Z7393,(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4131,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨(R u74 Z2180 74),Z6895,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3101 u128 128),(R (R Z7688 u34 34) u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z403,Z4687,Z403,Z403⟩,⟨(R u96 Z1547 96),Z5667,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2338 101),Z7030,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3330,Z7786,Z3330,Z3330⟩⟩,⟨⟨Z695,Z4939,Z695,Z695⟩,⟨Z1824,Z6270,Z1824,Z1824⟩,⟨Z2645,(R Z7304 u77 77),Z2645,Z2645⟩,Z3553⟩,⟨⟨Z1040,Z5127,Z1040,Z1040⟩,⟨Z2002,Z6746,Z2002,Z2002⟩,⟨Z2864,(R (R Z7438 u77 77) u89 89),Z2864,Z2864⟩,Z3793⟩⟩,⟨⟨⟨Z264,Z4231,Z264,Z264⟩,⟨(R Z1412 u89 89),Z5310,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2219,(R Z6933 u77 77),Z2219,Z2219⟩,⟨Z3156,(R Z7713 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4770,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1599 96),Z5764,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),(R Z7076 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3386⟩,⟨⟨Z767,Z4970,Z767,Z767⟩,⟨Z1857,(R Z6338 u77 77),Z1857,Z1857⟩,⟨(R Z2679 u115 115),(R Z7350 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3620⟩,⟨⟨(R u21 Z1151 21),Z5178,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2035 48),(R Z6786 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R Z7457 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3872,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),Z5227,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6843 u34 34),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2997 u114 114),(R Z7586 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z309,Z4391,Z309,Z309⟩,⟨Z1472,Z5379,Z1472,Z1472⟩,⟨(R u48 Z2243 48),(R Z6985 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3249 127),(R Z7740 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z563 u67 67),Z4853,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),Z6038,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R Z7132 u34 34),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3449⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5042,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z6542 u34 34),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2770,Z7379,Z2770,Z2770⟩,Z3703⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4019,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5258,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2157 u34 34),Z6872,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3049 u115 115),Z7616,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z357,Z4559,Z357,Z357⟩,⟨Z1519,Z5545,Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z7004,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3317,(R Z7766 u34 34),Z3317,Z3317⟩⟩,⟨⟨Z634,Z4925,Z634,Z634⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6134,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z7162,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3514⟩,⟨⟨(R Z1015 u18 18),Z5074,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1962,Z6722,Z1962,Z1962⟩,⟨(R u127 Z2821 127),(R (R Z7412 u77 77) u89 89),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4155,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1379,Z5280,Z1379,Z1379⟩,⟨Z2192,(R Z6917 u77 77),Z2192,Z2192⟩,⟨Z3115,(R (R Z7693 u34 34) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4723,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1557 96),Z5711,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z7057 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7790,Z3337,Z3337⟩⟩,⟨⟨(R Z721 u77 77),Z4944,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1843,Z6286,Z1843,Z1843⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7322 u34 34),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3560⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5139,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u101 Z2007 101),(R Z6769 u34 34),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2869,(R (R Z7442 u77 77) u89 89),Z2869,Z2869⟩,Z3810⟩⟩,⟨⟨⟨Z272,Z4247,Z272,Z272⟩,⟨(R u32 Z1425 32),Z5342,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R Z6939 u77 77),Z2226,Z2226⟩,⟨Z3166,(R Z7717 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z512,Z4775,Z512,Z512⟩,⟨(R u96 Z1603 96),Z5883,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z7081 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3395⟩,⟨⟨(R Z773 u77 77),Z4974,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1864,(R Z6410 u34 34),Z1864,Z1864⟩,⟨(R u113 Z2718 113),(R Z7355 u34 34),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3649⟩,⟨⟨(R u21 Z1164 21),Z5193,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2045 48),Z6811,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R Z7469 u77 77),Z2959,Z2959⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u96 Z1232 96),Z5233,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,(R Z6847 u34 34),Z2113,Z2113⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R Z7591 u34 34),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z322 u3 3),Z4407,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u21 Z1481 21),Z5405,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2255 48),(R Z6989 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3253 127),(R Z7751 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4905,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1649 96),(R Z6058 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z7136 u34 34),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3455⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5060,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6566 u34 34),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2780,Z7384,Z2780,Z2780⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4039,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5262,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u74 Z2166 74),Z6881,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3056,Z7621,Z3056,Z3056⟩⟩,⟨⟨Z372,Z4583,Z372,Z372⟩,⟨(R u32 Z1523 32),Z5603,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,Z7008,Z2311,Z2311⟩,⟨Z3321,Z7777,Z3321,Z3321⟩⟩,⟨⟨(R Z643 u9 9),Z4929,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6162,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),Z7167,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3522⟩,⟨⟨(R u82 Z1019 82),Z5091,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1969,(R Z6733 u77 77),Z1969,Z1969⟩,⟨(R u127 Z2828 127),(R Z7418 u77 77),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4195,Z247,Z247⟩,⟨Z1395,Z5290,Z1395,Z1395⟩,⟨Z2204,Z6923,Z2204,Z2204⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R Z7698 u89 89),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R u74 Z491 74),Z4745,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1561 96),Z5720,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),Z7063,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7795,Z3352,Z3352⟩⟩,⟨⟨Z737,Z4948,Z737,Z737⟩,⟨Z1847,(R (R Z6310 u34 34) u77 77),Z1847,Z1847⟩,⟨Z2671,Z7328,Z2671,Z2671⟩,Z3572⟩,⟨⟨(R Z1121 u18 18),Z5143,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u101 Z2016 101),Z6774,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2890 u128 128),(R (R Z7448 u34 34) u77 77),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3818⟩⟩,⟨⟨⟨Z282,Z4299,Z282,Z282⟩,⟨(R u32 Z1432 32),Z5355,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,(R Z6960 u89 89),Z2230,Z2230⟩,⟨Z3180,(R Z7724 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z531,Z4780,Z531,Z531⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5954,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2402 48),(R (R Z7118 u34 34) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4983,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1868,Z6446,Z1868,Z1868⟩,⟨Z2748,(R Z7359 u34 34),Z2748,Z2748⟩,Z3656⟩,⟨⟨Z1184,Z5197,Z1184,Z1184⟩,⟨(R u112 Z2061 112),Z6816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7473 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z155,Z3881,Z155,Z155⟩,⟨(R u96 Z1241 96),Z5240,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u97 97),Z6852,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3026 127),(R Z7596 u34 34),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z336,Z4515,Z336,Z336⟩,⟨Z1485,Z5511,Z1485,Z1485⟩,⟨(R u112 Z2273 112),(R Z6995 u34 34),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R u127 Z3258 127) u128 128),(R Z7755 u34 34),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z600,Z4911,Z600,Z600⟩,⟨(R u96 Z1655 96),Z6078,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),Z7143,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3465⟩,⟨⟨Z967,Z5064,Z967,Z967⟩,⟨(R u101 Z1953 101),Z6630,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R Z2785 u114 114),Z7389,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3719⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4079,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u82 Z1351 82),Z5266,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u74 Z2172 74),(R Z6890 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3078,Z7625,Z3078,Z3078⟩⟩,⟨⟨Z380,Z4635,Z380,Z380⟩,⟨(R u32 Z1533 32),Z5653,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2326 101),Z7021,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3325,Z7781,Z3325,Z3325⟩⟩,⟨⟨Z680,Z4933,Z680,Z680⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6250 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7297 u34 34) u77 77),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3531⟩,⟨⟨(R u82 Z1028 82),Z5107,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1998 u37 37),Z6741,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2841,(R Z7422 u77 77),Z2841,Z2841⟩,Z3769⟩⟩,⟨⟨⟨Z260,Z4215,Z260,Z260⟩,⟨(R Z1407 u89 89),Z5304,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2211,Z6928,Z2211,Z2211⟩,⟨Z3138,(R Z7702 u89 89),Z3138,Z3138⟩⟩,⟨⟨(R u74 Z498 74),Z4757,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1575 32),Z5738,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7069 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7823,Z3378,Z3378⟩⟩,⟨⟨Z741,Z4966,Z741,Z741⟩,⟨Z1852,(R Z6323 u77 77),Z1852,Z1852⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7346 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3616⟩,⟨⟨(R u82 Z1139 82),Z5152,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2020,Z6778,Z2020,Z2020⟩,⟨(R u113 Z2924 113),(R (R Z7452 u34 34) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3824⟩⟩,⟨⟨⟨Z293,Z4335,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5363,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,Z6965,Z2235,Z2235⟩,⟨Z3189,(R Z7729 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4802,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),(R Z5990 u34 34),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z7123 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5004,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 Z1900 101),(R Z6498 u89 89),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7364,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3675⟩,⟨⟨Z1194,Z5203,Z1194,Z1194⟩,⟨(R u112 Z2070 112),(R Z6833 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,(R Z7485 u77 77),Z2978,Z2978⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3869,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1199,Z5217,Z1199,Z1199⟩,⟨Z2083,(R Z6839 u34 34),Z2083,Z2083⟩,⟨Z2991,(R Z7583 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R Z299 u66 66),Z4379,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1457 96),Z5375,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2240,Z6970,Z2240,Z2240⟩,⟨(R Z3208 u128 128),(R Z7737 u34 34),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z559 u67 67),Z4818,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1640 32),Z6022,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2431 112),(R Z7128 u34 34),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3445⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5019,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R Z6534 u34 34),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2764,Z7369,Z2764,Z2764⟩,Z3688⟩⟩,⟨⟨⟨Z160,Z4007,Z160,Z160⟩,⟨Z1255,Z5253,Z1255,Z1255⟩,⟨Z2136,Z6864,Z2136,Z2136⟩,⟨(R u127 Z3037 127),Z7603,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z352 u67 67),Z4535,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5542,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2281 112),(R Z7000 u34 34),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7762 u34 34),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z4922,Z628,Z628⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6110 u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2472 112),Z7156,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3506⟩,⟨⟨Z989,Z5069,Z989,Z989⟩,⟨(R u101 Z1958 101),Z6686,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7394,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4135,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1374,Z5272,Z1374,Z1374⟩,⟨(R u74 Z2182 74),Z6896,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3103 u128 128),(R (R Z7690 u34 34) u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z404,Z4695,Z404,Z404⟩,⟨(R u96 Z1548 96),Z5669,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u77 77),Z7031,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3331,Z7787,Z3331,Z3331⟩⟩,⟨⟨(R Z697 u10 10),Z4940,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1828,Z6274,Z1828,Z1828⟩,⟨Z2646,(R Z7305 u77 77),Z2646,Z2646⟩,Z3555⟩,⟨⟨(R u21 Z1044 21),Z5132,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2003 u37 37),Z6747,(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z2865,(R (R Z7439 u77 77) u89 89),Z2865,Z2865⟩,Z3794⟩⟩,⟨⟨⟨Z265,Z4235,Z265,Z265⟩,⟨Z1413,Z5327,Z1413,Z1413⟩,⟨Z2223,(R (R Z6935 u77 77) u89 89),Z2223,Z2223⟩,⟨Z3158,(R Z7714 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4772,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1600 96),Z5771,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R Z7078 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3388⟩,⟨⟨Z768,Z4971,Z768,Z768⟩,⟨Z1858,(R Z6342 u77 77),Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z7351 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3644⟩,⟨⟨(R u21 Z1160 21),Z5183,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2038 48),(R Z6807 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2942 u89 89),(R Z7459 u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3873,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1218 32),Z5230,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6844 u34 34),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2998 u114 114),(R Z7587 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z310,Z4395,Z310,Z310⟩,⟨Z1476,Z5394,Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R Z6986 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3250 127),(R Z7748 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z564 u67 67),Z4854,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),(R Z6042 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7133 u34 34),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3451⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5057,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1923 u97 97) 101),(R Z6543 u34 34),(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2774,Z7381,Z2774,Z2774⟩,Z3704⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4027,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R (R Z2158 u10 10) u34 34),Z6873,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3052,Z7617,Z3052,Z3052⟩⟩,⟨⟨Z359,Z4567,Z359,Z359⟩,⟨(R u32 Z1520 32),Z5546,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z7005,Z2295,Z2295⟩,⟨Z3318,(R Z7767 u34 34),Z3318,Z3318⟩⟩,⟨⟨Z638,Z4926,Z638,Z638⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R u112 Z2477 112),Z7163,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3517⟩,⟨⟨(R u82 Z1016 82),Z5077,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨(R u127 Z2822 127),(R (R Z7413 u34 34) u77 77),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z5287,Z1380,Z1380⟩,⟨Z2193,Z6919,Z2193,Z2193⟩,⟨(R (R (R Z3126 u53 53) u57 57) u63 63),(R (R Z7694 u34 34) u89 89),(R (R (R Z3126 u53 53) u57 57) u63 63),(R (R (R Z3126 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4734,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1558 96),Z5712,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R Z7058 u34 34),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7791,Z3339,Z3339⟩⟩,⟨⟨Z724,Z4945,Z724,Z724⟩,⟨(R Z1844 u34 34),Z6290,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7325,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3561⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5140,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2009,Z6770,Z2009,Z2009⟩,⟨Z2879,(R (R Z7444 u34 34) u77 77),Z2879,Z2879⟩,Z3813⟩⟩,⟨⟨⟨Z276,Z4259,Z276,Z276⟩,⟨(R u32 Z1426 32),Z5344,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,(R Z6942 u77 77),Z2227,Z2227⟩,⟨Z3167,(R Z7721 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z518,Z4776,Z518,Z518⟩,⟨(R u96 Z1604 96),(R Z5895 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R Z7096 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3397⟩,⟨⟨(R Z774 u77 77),Z4976,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1865,Z6414,Z1865,Z1865⟩,⟨(R u113 (R u101 Z2719 101) 113),(R Z7356 u34 34),(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩,Z3651⟩,⟨⟨Z1167,Z5194,Z1167,Z1167⟩,⟨(R u48 Z2048 48),Z6812,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z7470 u77 77),Z2962,Z2962⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨Z152,Z3877,Z152,Z152⟩,⟨(R u96 Z1235 96),Z5236,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2115,Z6849,Z2115,Z2115⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R Z7592 u34 34),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R Z323 u3 3),Z4411,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1482,Z5423,Z1482,Z1482⟩,⟨(R u48 Z2260 48),(R Z6990 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3254 127),(R Z7752 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z590,Z4907,Z590,Z590⟩,⟨(R u96 Z1650 96),(R Z6062 u34 34),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z7138,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3456⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5061,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u37 37),Z6574,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2781 u114 114),Z7386,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4043,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5263,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2167,Z6883,Z2167,Z2167⟩,⟨Z3060,Z7622,Z3060,Z3060⟩⟩,⟨⟨Z377,Z4607,Z377,Z377⟩,⟨(R u32 Z1530 32),Z5610,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,Z7016,Z2314,Z2314⟩,⟨Z3322,Z7778,Z3322,Z3322⟩⟩,⟨⟨(R Z644 u9 9),Z4930,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6166,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),Z7169,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3524⟩,⟨⟨Z1022,Z5097,Z1022,Z1022⟩,⟨Z1976,(R Z6737 u89 89),Z1976,Z1976⟩,⟨(R u127 Z2833 127),(R Z7419 u77 77),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3764⟩⟩,⟨⟨⟨Z249,Z4199,Z249,Z249⟩,⟨Z1403,Z5293,Z1403,Z1403⟩,⟨Z2205,Z6925,Z2205,Z2205⟩,⟨(R u127 Z3132 127),(R Z7699 u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R u74 Z492 74),Z4751,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1572,Z5726,Z1572,Z1572⟩,⟨(R u48 Z2361 48),Z7064,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,Z7796,Z3357,Z3357⟩⟩,⟨⟨Z738,Z4949,Z738,Z738⟩,⟨Z1848,(R (R Z6311 u34 34) u77 77),Z1848,Z1848⟩,⟨Z2672,Z7331,Z2672,Z2672⟩,Z3613⟩,⟨⟨(R u82 Z1133 82),Z5144,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z2017 101),Z6775,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z2891 u128 128),(R (R Z7449 u34 34) u77 77),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3820⟩⟩,⟨⟨⟨Z287,Z4303,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5356,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,(R Z6961 u34 34),Z2231,Z2231⟩,⟨Z3181,(R Z7725 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4781,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5966,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2403 48),(R Z7119 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3428⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4992,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1869,(R (R Z6493 u34 34) u89 89),Z1869,Z1869⟩,⟨Z2749,(R Z7360 u34 34),Z2749,Z2749⟩,Z3658⟩,⟨⟨Z1191,Z5198,Z1191,Z1191⟩,⟨(R u112 Z2064 112),(R (R Z6829 u34 34) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7478 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z156,Z3979,Z156,Z156⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2131 u97 97),Z6853,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3029,Z7598,Z3029,Z3029⟩⟩,⟨⟨(R Z347 u67 67),Z4519,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1486 21),Z5534,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2274 112),(R Z6996 u34 34),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R u127 Z3259 127) u128 128),(R Z7757 u34 34),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨Z616,Z4913,Z616,Z616⟩,⟨(R (R u96 Z1658 96) u128 128),Z6090,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2463 48),Z7144,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3500⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5065,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u101 Z1954 101),Z6642,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2786 u114 114),Z7390,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3721⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4091,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5268,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2176,(R Z6891 u34 34),Z2176,Z2176⟩,⟨Z3080,Z7628,Z3080,Z3080⟩⟩,⟨⟨Z386,Z4639,Z386,Z386⟩,⟨(R u32 Z1534 32),Z5658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2329 101),Z7025,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3326,Z7782,Z3326,Z3326⟩⟩,⟨⟨(R Z692 u10 10),Z4934,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6254 u34 34),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2515 113),(R Z7298 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3533⟩,⟨⟨(R u82 Z1029 82),Z5110,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1999 u37 37),Z6742,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2843,(R (R (R Z7434 u34 34) u77 77) u89 89),Z2843,Z2843⟩,Z3771⟩⟩,⟨⟨⟨Z261,Z4219,Z261,Z261⟩,⟨(R Z1408 u89 89),Z5305,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2212,Z6929,Z2212,Z2212⟩,⟨Z3141,(R Z7703 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z501 74),Z4760,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1577 32),Z5743,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3382,Z7826,Z3382,Z3382⟩⟩,⟨⟨Z742,Z4967,Z742,Z742⟩,⟨Z1853,(R Z6326 u77 77),Z1853,Z1853⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7347 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3617⟩,⟨⟨(R u82 Z1140 82),Z5160,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2021,(R Z6780 u77 77),Z2021,Z2021⟩,⟨(R u113 Z2927 113),(R Z7454 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3825⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4339,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1450 96),Z5365,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,Z6966,Z2236,Z2236⟩,⟨Z3190,(R Z7732 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z548,Z4805,Z548,Z548⟩,⟨(R u32 Z1631 32),Z6002,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),(R Z7124 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5007,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 Z1901 101),(R Z6506 u89 89),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7365,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3677⟩,⟨⟨(R Z1195 u85 85),Z5205,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2071 112),(R Z6834 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R (R Z7578 u34 34) u89 89),Z2979,Z2979⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3870,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1200 u85 85),Z5224,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2084,(R Z6841 u34 34),Z2084,Z2084⟩,⟨(R Z2994 u114 114),(R Z7584 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z300,Z4383,Z300,Z300⟩,⟨(R u96 Z1458 96),Z5376,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2241,(R (R Z6982 u34 34) u89 89),Z2241,Z2241⟩,⟨(R Z3210 u128 128),(R Z7738 u34 34),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z560 u67 67),Z4838,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),Z6026,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R Z7130 u34 34),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3446⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5031,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R Z6535 u34 34),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2768,Z7377,Z2768,Z2768⟩,Z3699⟩⟩,⟨⟨⟨Z161,Z4011,Z161,Z161⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5254,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2139,Z6865,Z2139,Z2139⟩,⟨(R u127 Z3038 127),Z7604,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z353,Z4539,Z353,Z353⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5543,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z7002,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7764 u34 34),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z632,Z4923,Z632,Z632⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6126 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),Z7157,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3510⟩,⟨⟨Z999,Z5070,Z999,Z999⟩,⟨(R u101 Z1959 101),Z6715,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),Z7395,(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1375,Z5274,Z1375,Z1375⟩,⟨Z2183,Z6898,Z2183,Z2183⟩,⟨(R Z3104 u128 128),(R (R Z7691 u34 34) u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z405,Z4711,Z405,Z405⟩,⟨(R u96 Z1549 96),Z5674,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,Z7034,Z2348,Z2348⟩,⟨Z3333,Z7788,Z3333,Z3333⟩⟩,⟨⟨(R u74 Z715 74),Z4942,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1839 u34 34),Z6278,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2647,(R Z7306 u77 77),Z2647,Z2647⟩,Z3557⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5133,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 Z2004 101),Z6766,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2866,(R (R Z7440 u77 77) u89 89),Z2866,Z2866⟩,Z3795⟩⟩,⟨⟨⟨Z267,Z4239,Z267,Z267⟩,⟨(R u32 Z1414 32),Z5337,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,(R (R Z6936 u34 34) u77 77),Z2224,Z2224⟩,⟨Z3163,(R Z7715 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4773,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1601 96),Z5776,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z7079 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3393⟩,⟨⟨(R Z771 u77 77),Z4972,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1859,(R Z6346 u77 77),Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R Z7352 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3645⟩,⟨⟨(R u21 Z1161 21),Z5184,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2039 48),(R Z6808 u34 34),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z7460 u77 77),Z2946,Z2946⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1221 32),Z5231,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6845 u34 34),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2999,(R Z7588 u34 34),Z2999,Z2999⟩⟩,⟨⟨Z320,Z4399,Z320,Z320⟩,⟨(R u21 Z1477 21),Z5397,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2249 48),(R Z6987 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3251 127),(R Z7749 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z565,Z4889,Z565,Z565⟩,⟨(R u96 Z1646 96),(R Z6043 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),(R Z7134 u34 34),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3452⟩,⟨⟨Z936,Z5058,Z936,Z936⟩,⟨Z1924,(R Z6550 u34 34),Z1924,Z1924⟩,⟨Z2775,Z7382,Z2775,Z2775⟩,Z3706⟩⟩,⟨⟨⟨Z186,Z4031,Z186,Z186⟩,⟨Z1311,Z5260,Z1311,Z1311⟩,⟨(R (R Z2162 u10 10) u34 34),Z6876,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3054,Z7618,Z3054,Z3054⟩⟩,⟨⟨Z360,Z4575,Z360,Z360⟩,⟨(R u32 Z1521 32),Z5548,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2302,Z7006,Z2302,Z2302⟩,⟨Z3319,(R Z7768 u34 34),Z3319,Z3319⟩⟩,⟨⟨(R Z639 u9 9),Z4927,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1770,Z6150,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z7165,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3519⟩,⟨⟨(R u82 Z1017 82),Z5078,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1967,Z6728,Z1967,Z1967⟩,⟨Z2823,(R Z7414 u77 77),Z2823,Z2823⟩,Z3761⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4171,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1383,Z5288,Z1383,Z1383⟩,⟨Z2202,(R Z6921 u89 89),Z2202,Z2202⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R Z7695 u34 34) u89 89),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R u74 Z488 74),Z4735,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1559 96),Z5714,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z7059,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7792,Z3341,Z3341⟩⟩,⟨⟨Z735,Z4946,Z735,Z735⟩,⟨Z1845,(R Z6298 u77 77),Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),Z7326,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3564⟩,⟨⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u101 Z2014 101),Z6772,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2887 u128 128),(R (R Z7446 u34 34) u77 77),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3816⟩⟩,⟨⟨⟨Z277,Z4271,Z277,Z277⟩,⟨(R u32 Z1430 32),Z5346,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,(R Z6943 u77 77),Z2228,Z2228⟩,⟨Z3175,(R Z7722 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z519,Z4778,Z519,Z519⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5943,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2390 112),(R Z7097 u34 34),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3399⟩,⟨⟨Z775,Z4977,Z775,Z775⟩,⟨Z1866,Z6422,Z1866,Z1866⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7357 u34 34),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3652⟩,⟨⟨Z1173,Z5195,Z1173,Z1173⟩,⟨(R u48 Z2050 48),Z6813,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R Z7471 u77 77),Z2965,Z2965⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z153,Z3878,Z153,Z153⟩,⟨(R u96 Z1236 96),Z5237,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,Z6850,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7593 u34 34),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4415,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1483 21),Z5459,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2261 48),(R Z6992 u34 34),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3255 127),(R Z7753 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4909,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1652 96),Z6066,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),Z7140,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3460⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5062,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u34 34),Z6582,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2782 u114 114),Z7387,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4055,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u82 Z1348 82),Z5264,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u74 Z2169 74),Z6885,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3075,Z7623,Z3075,Z3075⟩⟩,⟨⟨Z378,Z4615,Z378,Z378⟩,⟨(R u32 Z1531 32),Z5611,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2316 u37 37),Z7017,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3323,Z7779,Z3323,Z3323⟩⟩,⟨⟨Z671,Z4931,Z671,Z671⟩,⟨Z1796,(R Z6234 u77 77),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R Z7294 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3525⟩,⟨⟨Z1025,Z5100,Z1025,Z1025⟩,⟨Z1977,(R Z6738 u34 34),Z1977,Z1977⟩,⟨(R Z2836 u115 115),(R Z7420 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3765⟩⟩,⟨⟨⟨Z258,Z4203,Z258,Z258⟩,⟨Z1404,Z5298,Z1404,Z1404⟩,⟨Z2208,Z6926,Z2208,Z2208⟩,⟨(R u127 Z3133 127),(R Z7700 u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R u74 Z495 74),Z4753,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1573 32),Z5727,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z7066,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7819,Z3372,Z3372⟩⟩,⟨⟨Z739,Z4952,Z739,Z739⟩,⟨Z1850,(R Z6314 u77 77),Z1850,Z1850⟩,⟨Z2673,(R (R Z7343 u34 34) u89 89),Z2673,Z2673⟩,Z3614⟩,⟨⟨(R u82 Z1134 82),Z5145,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z2018 101),Z6776,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z2892 u128 128),(R (R Z7450 u34 34) u77 77),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3821⟩⟩,⟨⟨⟨Z288,Z4315,Z288,Z288⟩,⟨(R u96 Z1444 96),Z5358,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z6962,Z2232,Z2232⟩,⟨Z3182,(R Z7726 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4782,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1627 32),(R Z5970 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),(R Z7121 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4994,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1870,(R (R Z6494 u34 34) u89 89),Z1870,Z1870⟩,⟨Z2750,(R Z7361 u34 34),Z2750,Z2750⟩,Z3660⟩,⟨⟨Z1192,Z5199,Z1192,Z1192⟩,⟨(R u112 Z2065 112),(R Z6830 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7482 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z157,Z3983,Z157,Z157⟩,⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),Z6854,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3031 127),Z7599,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R Z348 u67 67),Z4523,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5537,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R Z6997 u34 34),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7758 u34 34),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6094,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2466 48),Z7152,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3501⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5066,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1955 101),Z6646,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2787,Z7391,Z2787,Z2787⟩,Z3724⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,⟨Z1360,Z5269,Z1360,Z1360⟩,⟨(R u74 Z2177 74),Z6892,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3092,Z7631,Z3092,Z3092⟩⟩,⟨⟨Z400,Z4663,Z400,Z400⟩,⟨(R u32 Z1535 32),Z5665,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2332 101),Z7026,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3327,Z7783,Z3327,Z3327⟩⟩,⟨⟨(R Z693 u10 10),Z4935,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6258,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7300 u77 77),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3536⟩,⟨⟨(R u82 Z1030 82),Z5116,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2000 u37 37),Z6743,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2852,(R (R Z7435 u77 77) u89 89),Z2852,Z2852⟩,Z3773⟩⟩,⟨⟨⟨Z262,Z4223,Z262,Z262⟩,⟨(R Z1409 u89 89),Z5307,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2217,Z6930,Z2217,Z2217⟩,⟨(R u127 Z3143 127),(R Z7704 u89 89),(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨(R u74 Z504 74),Z4762,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1578 32),Z5744,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R (R Z7072 u34 34) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7829,Z3384,Z3384⟩⟩,⟨⟨Z748,Z4968,Z748,Z748⟩,⟨Z1854,(R Z6330 u77 77),Z1854,Z1854⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7348 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3618⟩,⟨⟨(R Z1145 u85 85),Z5167,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2028,(R (R Z6783 u34 34) u77 77),Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R Z7455 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4351,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1451 96),Z5368,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,Z6967,Z2237,Z2237⟩,⟨Z3191,(R Z7734 u34 34),Z3191,Z3191⟩⟩,⟨⟨Z550,Z4807,Z550,Z550⟩,⟨(R u32 Z1632 32),Z6006,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),(R Z7125 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5013,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u101 Z1906 101),(R Z6510 u89 89),(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7366,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3680⟩,⟨⟨(R Z1196 u85 85),Z5211,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2073 112),(R Z6835 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z7579 u89 89),Z2984,Z2984⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3871,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1209 32),Z5225,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2105 u9 9),(R Z6842 u34 34),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2996 u114 114),(R Z7585 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z308,Z4387,Z308,Z308⟩,⟨Z1466,Z5377,Z1466,Z1466⟩,⟨Z2242,(R Z6983 u89 89),Z2242,Z2242⟩,⟨(R u127 Z3248 127),(R Z7739 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u67 67),Z4843,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),Z6030,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7131 u34 34),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3447⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5033,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6541 u34 34),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2769,Z7378,Z2769,Z2769⟩,Z3701⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4015,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5256,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2142,Z6868,Z2142,Z2142⟩,⟨(R u127 Z3044 127),Z7614,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z354,Z4547,Z354,Z354⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5544,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z7003,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7765 u34 34),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z633,Z4924,Z633,Z633⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6130 u34 34),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z7158,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3512⟩,⟨⟨Z1014,Z5071,Z1014,Z1014⟩,⟨(R u101 Z1960 101),(R Z6721 u34 34),(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R u127 Z2815 127),Z7397,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4151,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1376,Z5275,Z1376,Z1376⟩,⟨Z2189,Z6899,Z2189,Z2189⟩,⟨Z3105,(R (R Z7692 u34 34) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4715,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1556 96),Z5710,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z7036,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7789,Z3335,Z3335⟩⟩,⟨⟨(R u74 Z716 74),Z4943,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1840 u34 34),Z6282,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2648,(R Z7321 u89 89),Z2648,Z2648⟩,Z3559⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5138,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u101 Z2006 101),(R Z6768 u89 89),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2867,(R (R Z7441 u77 77) u89 89),Z2867,Z2867⟩,Z3799⟩⟩,⟨⟨⟨Z270,Z4243,Z270,Z270⟩,⟨(R u32 Z1419 32),Z5340,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,(R Z6937 u77 77),Z2225,Z2225⟩,⟨Z3165,(R Z7716 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4774,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5879,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2387 112),(R Z7080 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3394⟩,⟨⟨(R Z772 u77 77),Z4973,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1860,(R Z6406 u89 89),Z1860,Z1860⟩,⟨(R u113 (R u101 Z2713 101) 113),(R Z7353 u34 34),(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,Z3647⟩,⟨⟨(R u21 Z1162 21),Z5185,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2041 48),Z6809,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z7468 u77 77),Z2958,Z2958⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u34 34),Z3875,(R (R (R Z61 u10 10) u18 18) u34 34),(R (R (R Z61 u10 10) u18 18) u34 34)⟩,⟨(R u96 Z1229 96),Z5232,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R Z6846 u34 34),Z2110,Z2110⟩,⟨Z3009,(R Z7590 u34 34),Z3009,Z3009⟩⟩,⟨⟨(R Z321 u3 3),Z4403,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u21 Z1480 21),Z5403,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2254 48),(R Z6988 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3252 127),(R Z7750 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4904,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1648 96),Z6050,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7135 u34 34),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3454⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5059,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1945 u34 34) u37 37),(R Z6558 u34 34),(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2776,Z7383,Z2776,Z2776⟩,Z3708⟩⟩,⟨⟨⟨Z187,Z4035,Z187,Z187⟩,⟨(R (R Z1328 u10 10) u18 18),Z5261,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2164,Z6877,Z2164,Z2164⟩,⟨Z3055,Z7619,Z3055,Z3055⟩⟩,⟨⟨Z365,Z4579,Z365,Z365⟩,⟨(R u32 Z1522 32),Z5588,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z7007,Z2305,Z2305⟩,⟨Z3320,Z7776,Z3320,Z3320⟩⟩,⟨⟨(R Z640 u9 9),Z4928,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6158,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),Z7166,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3521⟩,⟨⟨(R u82 Z1018 82),Z5083,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1968,Z6732,Z1968,Z1968⟩,⟨(R u127 Z2827 127),(R Z7416 u77 77),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4175,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1394,Z5289,Z1394,Z1394⟩,⟨Z2203,(R Z6922 u34 34),Z2203,Z2203⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7696 u34 34) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z489 74),Z4739,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1560 96),Z5715,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z7062,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,Z7793,Z3351,Z3351⟩⟩,⟨⟨Z736,Z4947,Z736,Z736⟩,⟨Z1846,(R (R Z6306 u77 77) u89 89),Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),Z7327,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3566⟩,⟨⟨(R u21 Z1105 21),Z5142,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2015 101),Z6773,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R Z2888 u128 128),(R (R Z7447 u34 34) u77 77),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3817⟩⟩,⟨⟨⟨Z281,Z4275,Z281,Z281⟩,⟨(R u32 Z1431 32),Z5353,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,(R Z6944 u77 77),Z2229,Z2229⟩,⟨Z3176,(R Z7723 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z522,Z4779,Z522,Z522⟩,⟨(R u96 Z1606 96),Z5951,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,Z7100,Z2401,Z2401⟩,Z3424⟩,⟨⟨Z777,Z4981,Z777,Z777⟩,⟨Z1867,Z6442,Z1867,Z1867⟩,⟨Z2734,(R Z7358 u34 34),Z2734,Z2734⟩,Z3654⟩,⟨⟨Z1181,Z5196,Z1181,Z1181⟩,⟨(R u112 Z2058 112),Z6814,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7472 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨Z154,Z3879,Z154,Z154⟩,⟨(R u96 Z1238 96),Z5238,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2125,Z6851,Z2125,Z2125⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7595 u34 34),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z334,Z4507,Z334,Z334⟩,⟨(R u21 Z1484 21),Z5462,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2269 112),(R Z6994 u34 34),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3256 127),(R Z7754 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u74 Z593 74),Z4910,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1653 96),Z6074,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),Z7141,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3462⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5063,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1951 101),Z6594,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R Z2783 u114 114),Z7388,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4067,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5265,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u74 Z2171 74),(R Z6886 u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3077,Z7624,Z3077,Z3077⟩⟩,⟨⟨Z379,Z4627,Z379,Z379⟩,⟨(R u32 Z1532 32),Z5612,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2319 u37 37),Z7018,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3324,Z7780,Z3324,Z3324⟩⟩,⟨⟨Z679,Z4932,Z679,Z679⟩,⟨(R (R Z1812 u97 97) u115 115),Z6242,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7296 u77 77) u89 89),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3528⟩,⟨⟨(R u82 Z1027 82),Z5104,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1996,Z6739,Z1996,Z1996⟩,⟨Z2840,(R Z7421 u77 77),Z2840,Z2840⟩,Z3767⟩⟩,⟨⟨⟨Z259,Z4211,Z259,Z259⟩,⟨Z1406,Z5303,Z1406,Z1406⟩,⟨Z2209,Z6927,Z2209,Z2209⟩,⟨Z3137,(R Z7701 u89 89),Z3137,Z3137⟩⟩,⟨⟨(R u74 Z497 74),Z4756,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1574 32),Z5733,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z7067,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,Z7822,Z3375,Z3375⟩⟩,⟨⟨Z740,Z4958,Z740,Z740⟩,⟨Z1851,(R Z6322 u77 77),Z1851,Z1851⟩,⟨Z2674,(R Z7344 u89 89),Z2674,Z2674⟩,Z3615⟩,⟨⟨(R u82 Z1138 82),Z5146,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z2019 101),Z6777,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u113 Z2921 113),(R (R Z7451 u34 34) u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3823⟩⟩,⟨⟨⟨Z289,Z4327,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5360,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2233,Z6964,Z2233,Z2233⟩,⟨Z3184,(R Z7727 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4787,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),(R Z5986 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R Z7122 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5002,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1899 101),(R (R Z6495 u34 34) u89 89),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2754,Z7363,Z2754,Z2754⟩,Z3674⟩,⟨⟨Z1193,Z5201,Z1193,Z1193⟩,⟨(R u112 Z2067 112),(R Z6832 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2976,(R Z7484 u77 77),Z2976,Z2976⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z158,Z3991,Z158,Z158⟩,⟨(R u96 Z1245 96),Z5249,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),Z6855,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3032 127),Z7600,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R Z349 u67 67),Z4527,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5538,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6998 u34 34),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R u127 Z3261 127) u128 128),(R Z7759 u34 34),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6098,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2468 48),Z7153,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3503⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5067,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u101 Z1956 101),Z6670,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u63 63),Z7392,(R (R (R Z2808 u51 51) u53 53) u63 63),(R (R (R Z2808 u51 51) u53 53) u63 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4123,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1363,Z5270,Z1363,Z1363⟩,⟨Z2179,Z6894,Z2179,Z2179⟩,⟨(R Z3099 u128 128),Z7632,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z401,Z4679,Z401,Z401⟩,⟨(R u96 Z1546 96),Z5666,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u101 Z2335 101),Z7029,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3328,Z7785,Z3328,Z3328⟩⟩,⟨⟨(R Z694 u10 10),Z4938,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1818,Z6266,Z1818,Z1818⟩,⟨Z2628,(R Z7302 u77 77),Z2628,Z2628⟩,Z3542⟩,⟨⟨(R u82 Z1031 82),Z5122,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z2001 u37 37),Z6745,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2853,(R (R Z7437 u77 77) u89 89),Z2853,Z2853⟩,Z3774⟩⟩,⟨⟨⟨Z263,Z4227,Z263,Z263⟩,⟨(R Z1410 u89 89),Z5308,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2218,Z6931,Z2218,Z2218⟩,⟨(R u127 Z3145 127),(R Z7712 u89 89),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4763,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1580 32),Z5745,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R Z7075 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,Z7842,Z3385,Z3385⟩⟩,⟨⟨Z749,Z4969,Z749,Z749⟩,⟨Z1856,(R Z6334 u77 77),Z1856,Z1856⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7349 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3619⟩,⟨⟨Z1148,Z5173,Z1148,Z1148⟩,⟨Z2030,(R Z6784 u77 77),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7456 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4355,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1452 96),Z5373,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,Z6968,Z2238,Z2238⟩,⟨(R Z3205 u128 128),(R Z7735 u34 34),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z554,Z4808,Z554,Z554⟩,⟨(R u32 Z1633 32),Z6014,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R Z7126 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5017,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u101 Z1911 101),(R Z6526 u89 89),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7367,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3683⟩,⟨⟨(R Z1197 u85 85),Z5212,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2074 112),(R Z6836 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R Z7581 u89 89),Z2985,Z2985⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30300 ok30300)
