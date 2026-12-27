import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40104 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473695) (lf 76974940848136) (lf 548875)) (node (lf 1351717) (lf 954870335466537012) (lf 15570108466) (lf 1351717)) (node (lf 963883583378350274) (lf 7527091322972686172188) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990891) (lf 9298113876334496874550) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3490125) (lf 9076473701182937939980) (lf 95118293049483)) (node (lf 1433647) (lf 6198808649475800924176) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 7379517371482252951582) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344681134) (lf 9298122900026426048596) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 130851414065166) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 9297861658262689251352) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 7600842279266732589100) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 10805690382) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407060603019) (lf 1116976278525206552) (lf 107762474844186) (lf 120407060603019)) (node (lf 8523341871) (lf 9298059816646293913624) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 9150539919346505515054) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 13154656324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3195179) (lf 675614714251886600) (lf 1122313)) (node (lf 1425576) (lf 963880284506996808) (lf 9076689904751377694788) (lf 1425576)) (node (lf 99135164195684672269221896) (lf 7822338307344378200092) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 8043708259921224646714) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 891789697536802828) (lf 7527046286980775231620)) (node (lf 3288670225) (lf 7526983229984559317008) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 8043681222930297585694) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1135026961321525338) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 3383707) (lf 84672461881366) (lf 1252030385236410391)) (node (lf 16711622809) (lf 711652312464211992) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101206) (lf 7379517379178834346028) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827377979451) (lf 141297311170582) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 4093878299) (lf 107212853723164) (lf 9003056027753991962650) (lf 4093878299)) (node (lf 466977) (lf 963853891597418520) (lf 466977) (lf 466977)) (node (lf 16980353181) (lf 9297978767246163886132) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 17248600134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187435657) (lf 3326259) (lf 1044909887320375304) (lf 110511187435657)) (node (lf 15637749897) (lf 1135023667417153620) (lf 130855172161606) (lf 15637749897)) (node (lf 7969930299079227113608) (lf 1116978477951549468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175161517) (lf 9298276008120105762874) (lf 16175161517) (lf 16175161517))) (node (node (lf 96217938927759) (lf 3228003) (lf 82472901722126) (lf 96217938927759)) (node (lf 168229171806259) (lf 7822230214356251344912) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033618231379) (lf 7379508369780556333096) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 10805641224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386017198226) (lf 878304191582781456) (lf 9076680872263355498518) (lf 963870386017198226)) (node (lf 137451571470490) (lf 7600842268271616311320) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 8855364991469339918380) (lf 14564384981) (lf 14564384981)) (node (lf 1130536563082215610) (lf 1157559254988521498) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 34636696870935) (lf 783718698635870248) (lf 891802891676336164) (lf 34636696870935)) (node (lf 1450145) (lf 7895918118056491204636) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9298077846437966217268) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 17248878696) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403029131) (lf 3260741) (lf 1098953083654389768) (lf 10403029131)) (node (lf 1342130966965370924) (lf 138551552360572) (lf 130857453863016) (lf 1342130966965370924)) (node (lf 121509793800333) (lf 7822194193255813709854) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 9298113888429124780108) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854089) (lf 3408241) (lf 1107963581577969678) (lf 26939175854089)) (node (lf 34638307680279) (lf 1134986279391297552) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269854716100) (lf 7822338313941447966760) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1684415537855774774) (lf 882782501436162060) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 774702703288090648) (lf 9224470997635414523926) (lf 50029859676187)) (node (lf 16980091067) (lf 7600878297068635340824) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844770185298) (lf 9297969756748374245422) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243729007) (lf 1107975676205760545) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 122608365592731) (lf 878300894926897196) (lf 9003083054849314373668) (lf 122608365592731)) (node (lf 117111747322053) (lf 8043555121041219354652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1116991672091082804) (lf 1827033) (lf 1827033)) (node (lf 3473689) (lf 134148203888673) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 5534662808028219293704) (lf 1597573)) (node (lf 160532187676709) (lf 107214464335924) (lf 16778215474) (lf 160532187676709)) (node (lf 1646665) (lf 7379535384781250838556) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 981884782781349942) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 3539279) (lf 9002704739286475030540) (lf 112709673787525)) (node (lf 16040468655) (lf 7600761199080276983824) (lf 16040468655) (lf 16040468655)) (node (lf 131406606491791) (lf 8043600158137004769310) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991730552880) (lf 9298239993616737894484) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3557007385) (lf 3539321) (lf 1044913185855520782) (lf 3557007385)) (node (lf 3825541145) (lf 6420178589958019465240) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 6715425585324827770924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 1071945231530573838) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120407194820747) (lf 107212585287704) (lf 108861986488346) (lf 120407194820747)) (node (lf 12819325087) (lf 9298077831044803428376) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 9150666020136072118318) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 107762944720964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 7305604282303086018568) (lf 40134926082057)) (node (lf 57727112224777) (lf 954875284275494988) (lf 130855037943876) (lf 57727112224777)) (node (lf 119310502125765) (lf 8043708243428550230044) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033337000) (lf 7896161328929044070458) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 25840603766799) (lf 3490139) (lf 127552744914956) (lf 25840603766799)) (node (lf 11879702697) (lf 9297870661063897497616) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 7896161313535881281566) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 88519813898248) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 3506559) (lf 738672807764066326) (lf 87421443301523)) (node (lf 4228341787) (lf 756688308737998872) (lf 4228341787) (lf 4228341787)) (node (lf 1777753) (lf 7379535393577343860780) (lf 1777753) (lf 1777753)) (node (lf 69827243499579) (lf 1157560354231730198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 878297595452440606) (lf 11006263332) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 1116976278928293912) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 7896044232040197341236) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 1157552660871446598) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900803498022609028) (lf 3391803) (lf 9076680864566774104072) (lf 900803498022609028)) (node (lf 128105521160357) (lf 1135024766928781398) (lf 1044943972181098566) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 7379454321087469649950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980517069) (lf 8855365006862502707272) (lf 16980517069) (lf 16980517069))) (node (node (lf 113810124955787) (lf 3178857) (lf 9076473702282449567758) (lf 113810124955787)) (node (lf 7852171315) (lf 819734305474789392) (lf 7852171315) (lf 7852171315)) (node (lf 1744981) (lf 6863008542915004121128) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 1157552656710696968) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1677910025) (lf 963849490866397200) (lf 9076689879462610255894) (lf 1677910025)) (node (lf 4094124077) (lf 9297942723055982067736) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 9298113870836938735660) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 90163309215777) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 52231030431771) (lf 900827139132686376) (lf 11006525476) (lf 52231030431771)) (node (lf 1597507) (lf 9297870667660967264284) (lf 1597507) (lf 1597507)) (node (lf 778321) (lf 9298086853637220974644) (lf 778321) (lf 778321)) (node (lf 3195157) (lf 17248927854) (lf 3195157) (lf 3195157)))) (node (node (node (lf 15944059559947) (lf 3211591) (lf 5682236762817187397644) (lf 15944059559947)) (node (lf 1417261) (lf 6346364587667236257808) (lf 134156391448686) (lf 1417261)) (node (lf 1695823) (lf 6862972508620426952734) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 1080976069211586636) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44533509398537) (lf 3506545) (lf 8560172033800502018062) (lf 44533509398537)) (node (lf 11437512784544570728470) (lf 6420169582758764707864) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134155184283844) (lf 927833890671411240) (lf 134155184283844) (lf 134155184283844)) (node (lf 135805995245751) (lf 141296640081932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738740763) (lf 878300893584719896) (lf 90170288537626) (lf 50031738740763)) (node (lf 12684992669) (lf 9297978751853001097240) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 837765196658720814) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186097745982) (lf 409633) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140627843104918) (lf 954870334929666092) (lf 13153894450) (lf 8191210140627843104918)) (node (lf 954875284611965122) (lf 8043564128240474112028) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810649) (lf 7896044233139708969014) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 141304022384722) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 106662426919044) (lf 3326245) (lf 7305550239107557474312) (lf 106662426919044)) (node (lf 99517413499013) (lf 107214598553654) (lf 1099005860212703282) (lf 99517413499013)) (node (lf 40136939708425) (lf 8043618171436002656284) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 7822320309438543102010) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049477) (lf 3277139) (lf 891789696731332620) (lf 95118293049477)) (node (lf 1071961176731410574) (lf 9150287701274697891856) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1071978771065200782) (lf 7822257243650597011486) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16175194289) (lf 9298140915524447191126) (lf 16175194289) (lf 16175194289))) (node (node (lf 151738242007064) (lf 3375485) (lf 1125977980356149262) (lf 151738242007064)) (node (lf 12416639145) (lf 7526983234382605828120) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 7600869300864496861228) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 1157515274254319638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6862900449933387776138) (lf 900827138327379996) (lf 10335436826) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 9298086838244058185752) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853197) (lf 1116988373556199470) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 1098986072023400516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188989886728962057) (lf 3359023) (lf 7231862342004387381256) (lf 1188989886728962057)) (node (lf 11879653541) (lf 112158642372675) (lf 1044942872669470788) (lf 11879653541)) (node (lf 128107668906183) (lf 9298113862040845713436) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255299691) (lf 8043744288718243676218) (lf 8255299691) (lf 8255299691))) (node (node (lf 43433863667727) (lf 3408225) (lf 137448349712396) (lf 43433863667727)) (node (lf 11879686289) (lf 6641602564839673528336) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 8855419026968287068190) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 141303619682337) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118208171548823) (lf 702640711203520528) (lf 10066739222) (lf 118208171548823)) (node (lf 67623924949019) (lf 7822194189957278826520) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 837764097147093036) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 141297579343898) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 121508719730829) (lf 918841536971112478) (lf 107763145932836) (lf 121508719730829)) (node (lf 2105535) (lf 6420178592157042720796) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 7822320306140008218676) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1126008769299300422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3408193) (lf 9224263824355973709832) (lf 1138699)) (node (lf 7181033517) (lf 119855223881795) (lf 9003056051943247773766) (lf 7181033517)) (node (lf 1495245659191222340) (lf 8043537107742221467678) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 138554573144268) (lf 963880279876485192) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 927828394321764490) (lf 3309929) (lf 9002749776382260445198) (lf 927828394321764490)) (node (lf 134702859460773) (lf 8043681215233716191248) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852433491) (lf 7379535391378320605224) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 1107974028146950152) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 1116971880478695440) (lf 130851950936086) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 7527082313574408159256) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 981879285223211052) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 11006148641) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550798358) (lf 954870334661230632) (lf 135250937036836) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 756690507761254428) (lf 1614019) (lf 1614019)) (node (lf 1056861) (lf 9298113875234985246772) (lf 1056861) (lf 1056861)) (node (lf 3162391) (lf 16509747233) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217707533) (lf 3342663) (lf 7305550241306580729868) (lf 42334217707533)) (node (lf 97318390243469) (lf 7600743184681767469072) (lf 137455329034356) (lf 97318390243469)) (node (lf 61028197523471) (lf 6715425577628246376478) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 954876379156611150) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 82209907429036952849055752) (lf 3309941) (lf 108861181181966) (lf 82209907429036952849055752)) (node (lf 16577454263) (lf 7379400274593406222360) (lf 16577454263) (lf 16577454263)) (node (lf 65426915254355) (lf 8043744278822639026216) (lf 65426915254355) (lf 65426915254355)) (node (lf 136356019486902) (lf 1157555955514064908) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10404369013426501148682) (lf 918817891968114712) (lf 882790193923768346) (lf 10404369013426501148682)) (node (lf 1564735) (lf 7822257240352062128152) (lf 1564735) (lf 1564735)) (node (lf 1126021967399051418) (lf 918829989951537198) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056893) (lf 10805198898) (lf 1056893) (lf 1056893))) (node (node (lf 270367) (lf 963877534318641198) (lf 1098986069003108402) (lf 270367)) (node (lf 954875284410613892) (lf 7527082315773431414812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1777873) (lf 7822320307239519846454) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 1126030756914511905) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074117765) (lf 3457321) (lf 8781289765007005958152) (lf 11074117765)) (node (lf 98967322140804) (lf 1116994970222878778) (lf 1108019656671526962) (lf 98967322140804)) (node (lf 57729259986953) (lf 837755301054070812) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598065704) (lf 7822338323837052616762) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 1098955282677383180) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 6420178585559972954128) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 9150422816960100646942) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 9298239996915272777818) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 3473789) (lf 9076870019049658892302) (lf 30238650343447)) (node (lf 12416622745) (lf 8043492068447412797464) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068439) (lf 8855247897879028072492) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302006923448) (lf 10066599958) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618171440365453450) (lf 981870486714081308) (lf 135250265948186) (lf 8043618171440365453450)) (node (lf 499769) (lf 9298113859841822457880) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 7527091336166825705524) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1126007669787672644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001325701) (lf 3195187) (lf 882780298319118344) (lf 92919001325701)) (node (lf 11879653513) (lf 113258154016835) (lf 9224444001326417690692) (lf 11879653513)) (node (lf 128107668906181) (lf 9150566931048665137180) (lf 128107668906181) (lf 128107668906181)) (node (lf 2056427) (lf 9298140900131284402234) (lf 2056427) (lf 2056427))) (node (node (lf 9961593105864873598986) (lf 3514795) (lf 9076842996352382992396) (lf 9961593105864873598986)) (node (lf 16174686353) (lf 774698309201002512) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1080950780444147742) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 1157502079175065608) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 878294295977984016) (lf 1125982378402398230) (lf 118209782145171)) (node (lf 138001528610971) (lf 774702707247513624) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 900814491930394668) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048913082) (lf 10805788698) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 8117414157133615939724) (lf 1080950779504255006) (lf 9002893903664964468772) (lf 8117414157133615939724)) (node (lf 2105533) (lf 7379409283991684235292) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 900818889976905780) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 2105426) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1812062219) (lf 3522881) (lf 134149546344456) (lf 1812062219)) (node (lf 3959808011) (lf 131949851967555) (lf 15972810834) (lf 3959808011)) (node (lf 12249052440094493409292) (lf 6862963501421172195358) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554572898476) (lf 1135017065716875336) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1187857) (lf 3285391) (lf 891790796242960398) (lf 1187857)) (node (lf 134152768102564) (lf 7822347307946563190800) (lf 134152768102564) (lf 134152768102564)) (node (lf 7852433477) (lf 7822320299542938452008) (lf 7852433477) (lf 7852433477)) (node (lf 69826975031351) (lf 738667307118895116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161576584) (lf 878287699444989976) (lf 1098960780235784214) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 9297969744653746339864) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 7822230230848925761582) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980549853) (lf 1157552658589745188) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014032031895) (lf 1080956277062393896) (lf 1098968476817178660) (lf 105014032031895)) (node (lf 11953868503918762827842) (lf 7379472334386467536924) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1056849) (lf 963869284760207412) (lf 1056849) (lf 1056849)) (node (lf 3326231) (lf 16778535034) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9887797121270329483274) (lf 3539273) (lf 9076437672385918910476) (lf 9887797121270329483274)) (node (lf 12684992677) (lf 8855121781696298680336) (lf 1099009158747635794) (lf 12684992677)) (node (lf 12322920488879407095822) (lf 7822230222052832739358) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 131957436268750) (lf 1080977168723214414) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 97316510998665) (lf 3277175) (lf 9076689875064563744782) (lf 97316510998665)) (node (lf 1515577) (lf 7895909108658213191704) (lf 1515577) (lf 1515577)) (node (lf 65427317907539) (lf 1080956278002286632) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440295513) (lf 1157515273717448718) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407194837147) (lf 954870333587488792) (lf 1044919782925025306) (lf 120407194837147)) (node (lf 4228309039) (lf 837753102030815256) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 9298086850338686091310) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 137449758998578) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 1135014320159031342) (lf 1098987168514752562) (lf 1319071)) (node (lf 1468216364308684866) (lf 9297969746852769595420) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 7822347328837284118582) (lf 1712289) (lf 1712289)) (node (lf 3522845) (lf 5239505895649074839560) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 17314627594) (lf 3490079) (lf 630578720125583368) (lf 17314627594)) (node (lf 29140078370853) (lf 981891933230809140) (lf 15972810802) (lf 29140078370853)) (node (lf 113263121064130) (lf 7822239228152575868956) (lf 113263121064130) (lf 113263121064130)) (node (lf 1925315) (lf 954863185017077814) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3539277) (lf 693631311784656908) (lf 112710479093899)) (node (lf 7449468943) (lf 6420169578360718196752) (lf 7449468943) (lf 7449468943)) (node (lf 131406606491847) (lf 7600878300367170224158) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 963886876946251860) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 134149948997646) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 702645113209454616) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 7895990184446622285868) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 9530515470) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102815008776339) (lf 1134990677303123992) (lf 882790194863439898) (lf 102815008776339)) (node (lf 8523341855) (lf 900803496814116888) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9298113871936450363438) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 13154394180) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3244331) (lf 82472499068936) (lf 22541666230281)) (node (lf 1491112) (lf 1080973874818842696) (lf 9224263857341322543172) (lf 1491112)) (node (lf 99135754527527676485877768) (lf 8043699236229295472668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 8855364999165921312826) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 9002902897670079692812) (lf 7527046286980976582788)) (node (lf 7583703081) (lf 7822131135164449013776) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 8043699237328807100446) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 1117024657439916144) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 3408255) (lf 7231862349700968775702) (lf 1252047977422454807)) (node (lf 1531963) (lf 6346436649659320827928) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 7527091331768779194412) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727731871803) (lf 1157552657650221078) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6241361947) (lf 878294296917508126) (lf 9224470999834437779482) (lf 6241361947)) (node (lf 401441) (lf 9298140881439586730008) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 819754096684089396) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 108857154650145) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261177481) (lf 3359031) (lf 7305793433487435923464) (lf 110512261177481)) (node (lf 97318121808009) (lf 116556688949315) (lf 134153707094086) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 1134992876461064220) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980467917) (lf 1116994970625966138) (lf 16980467917) (lf 16980467917))) (node (node (lf 113810124972175) (lf 3260771) (lf 675618014934253582) (lf 113810124972175)) (node (lf 1482805) (lf 810727106220032016) (lf 1482805) (lf 1482805)) (node (lf 1522263958689046594) (lf 7527082322370501181480) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905641074869) (lf 17248092168) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419859607) (lf 900827137522073616) (lf 108861718052886) (lf 963870386419859607)) (node (lf 137451705688218) (lf 7822203197156533583896) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 927836089694666796) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1107974029354909722) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 878297596123529256) (lf 8560181053094384680996) (lf 52228882915351)) (node (lf 2105521) (lf 8043492070646436053020) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 918833288486420532) (lf 14966972575) (lf 14966972575)) (node (lf 3490065) (lf 15972810785) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10403045515) (lf 3293509) (lf 1107960283043348488) (lf 10403045515)) (node (lf 1342130966160048138) (lf 5756068777307456864272) (lf 134155988795496) (lf 1342130966160048138)) (node (lf 13758931085) (lf 7895981169550786134046) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 954875279644983372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 3441009) (lf 7305793436785970806798) (lf 44531361898505)) (node (lf 65424633258007) (lf 5829873772398985314328) (lf 65424633258007) (lf 65424633258007)) (node (lf 120960776315076) (lf 7896125290236420390952) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775538391) (lf 891789696731193356) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738724379) (lf 878296495538143256) (lf 9224480004834669281302) (lf 50031738724379)) (node (lf 12685058221) (lf 7822239225953552613400) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955625000986) (lf 810743598894448686) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 69826975227999) (lf 1107975679092113444) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592727) (lf 878304193461829676) (lf 9076870031144286797860) (lf 122608365592727)) (node (lf 112713432342661) (lf 9297933718055750565916) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 1135006070600597556) (lf 1827025) (lf 1827025)) (node (lf 3490073) (lf 141303619682386) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 5682236760618164142088) (lf 1204363)) (node (lf 99517413531813) (lf 900827140072210486) (lf 130849266352178) (lf 99517413531813)) (node (lf 44535120453701) (lf 7527109337371195686940) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1080963974583681078) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293082253) (lf 3162451) (lf 9076491715581447454732) (lf 95118293082253)) (node (lf 12819226767) (lf 7822122127965194256400) (lf 12819226767) (lf 12819226767)) (node (lf 1071978771065200838) (lf 9297978755151535980574) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13577380161131920359472) (lf 1080980467258097748) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 5704491033) (lf 3187075) (lf 1071934784022396942) (lf 5704491033)) (node (lf 8120639529) (lf 6641539518842936737816) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 6862999537914772619308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 1098966829294845966) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073901723) (lf 711654507528044572) (lf 891797394118197274) (lf 120409073901723)) (node (lf 12819292335) (lf 918817895323631640) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9298239972726016966702) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 107760797237316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188972293469110281) (lf 3391789) (lf 84671522357256) (lf 1188972293469110281)) (node (lf 10920724719606218129416) (lf 981896882039767116) (lf 134153572876356) (lf 10920724719606218129416)) (node (lf 128106595147973) (lf 927827293601644572) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355079848104) (lf 8043735281518988918842) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 43432789811215) (lf 3539291) (lf 130851279847436) (lf 43432789811215)) (node (lf 11879702673) (lf 6346436645261274316816) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 8043735266125826129950) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 88520082333708) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 100615582834835) (lf 3539327) (lf 8560027923010472411158) (lf 100615582834835)) (node (lf 8254906427) (lf 6641602569237720039448) (lf 8254906427) (lf 8254906427)) (node (lf 5973401685) (lf 7527109346167288709164) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 1125988427595989014) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 103914386186381) (lf 837756396606275614) (lf 90165456814116) (lf 103914386186381)) (node (lf 1564857) (lf 1134990677437808664) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 8043618184630142189620) (lf 6376087583) (lf 6376087583)) (node (lf 3326217) (lf 1098987168514752545) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294115631236) (lf 3522875) (lf 108860778528776) (lf 900812294115631236)) (node (lf 128104447385737) (lf 117660831432790) (lf 1098987168514850886) (lf 128104447385737)) (node (lf 1679437) (lf 7600815249972386922526) (lf 1679437) (lf 1679437)) (node (lf 16980517037) (lf 927851482857455688) (lf 16980517037) (lf 16980517037))) (node (node (lf 113811198697611) (lf 3211625) (lf 9224047654872394416142) (lf 113811198697611)) (node (lf 4094074917) (lf 8043618164838932889616) (lf 4094074917) (lf 4094074917)) (node (lf 6241820755) (lf 7379517376979811090472) (lf 6241820755) (lf 6241820755)) (node (lf 1117027414004367540) (lf 1071945231127920648) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3825410071) (lf 963877532305375248) (lf 9224263832052555104278) (lf 3825410071)) (node (lf 4094124061) (lf 6715425574329711493144) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 954857687458938924) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 90168610930724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882882575) (lf 918826688061136936) (lf 127554355527716) (lf 52228882882575)) (node (lf 565315) (lf 711654511487467548) (lf 565315) (lf 565315)) (node (lf 778273) (lf 927840487741177908) (lf 778273) (lf 778273)) (node (lf 3277077) (lf 16375513121) (lf 3277077) (lf 3277077)))) (node (node (node (lf 24740957888523) (lf 3227975) (lf 6051171644292049518604) (lf 24740957888523)) (node (lf 3288703013) (lf 6420151563962208682000) (lf 135255903092846) (lf 3288703013)) (node (lf 61028331806791) (lf 7379481342685233922078) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 1117004866230616140) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907356971112272592904) (lf 3539313) (lf 8781532962685419290638) (lf 82209907356971112272592904)) (node (lf 12416639127) (lf 6641530511643681980440) (lf 12416639127) (lf 12416639127)) (node (lf 1098999269854716100) (lf 7896161319033439420456) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136356019716310) (lf 1044912086343491596) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 50031738707979) (lf 819738699561877528) (lf 738675006787321882) (lf 50031738707979)) (node (lf 16980091053) (lf 819738703521300504) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 7600959373956556062766) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711701987074490430) (lf 1318962) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104910) (lf 981891932693938220) (lf 107757643006002) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 783712105525526556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 8043618185729653817398) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 1157559260223012968) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 9463472261) (lf 3375401) (lf 78074452492296) (lf 9463472261)) (node (lf 810742502202318980) (lf 900827140340645946) (lf 1108013059601662002) (lf 810742502202318980)) (node (lf 57729796874311) (lf 8855274910680699322396) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361844068098120) (lf 8043681238323460374586) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112710479093893) (lf 3293523) (lf 9395650572) (lf 112710479093893)) (node (lf 3288719405) (lf 702640715162943504) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 7896044219945569435678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175145169) (lf 1080981566769725526) (lf 16175145169) (lf 16175145169))) (node (node (lf 151738242203672) (lf 3391869) (lf 8781695092272004923406) (lf 151738242203672)) (node (lf 12416639129) (lf 7600770210677578252312) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 7822230229749414133804) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812360920) (lf 141297310908438) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043492070650799079562) (lf 918841536836894748) (lf 127553684439066) (lf 8043492070650799079562)) (node (lf 516153) (lf 927825094578389016) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 1135002772065714222) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1157559257807093828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432581) (lf 3457327) (lf 7305649318299359805448) (lf 84122371432581)) (node (lf 12416524453) (lf 112163273293900) (lf 1098986069003223108) (lf 12416524453)) (node (lf 119310502125705) (lf 954848891365916700) (lf 119310502125705) (lf 119310502125705)) (node (lf 909419) (lf 963872583295090746) (lf 909419) (lf 909419))) (node (node (lf 9961448981879765196810) (lf 3440993) (lf 1044912086343893004) (lf 9961448981879765196810)) (node (lf 16174686381) (lf 7379472327789397770256) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 9150566932148176764958) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 134151224172660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782161559) (lf 878287698908119056) (lf 82468875419670) (lf 118209782161559)) (node (lf 8254873627) (lf 7895981166252251250712) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 7822320301741961707564) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 882790198017556506) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 846764701413228684) (lf 954870333990141982) (lf 882795692421578788) (lf 846764701413228684)) (node (lf 1548473) (lf 6641539521041959993372) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 7896107282434980642868) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 671777) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006739467) (lf 3440961) (lf 9127477256) (lf 1006739467)) (node (lf 3959791627) (lf 119859854688346) (lf 9224416980828165046342) (lf 3959791627)) (node (lf 12249052440094493409292) (lf 9297915704756752678942) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554573144236) (lf 9298140907827865796680) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 927837190414786698) (lf 3342697) (lf 9076536752677232869390) (lf 927837190414786698)) (node (lf 103366442524836) (lf 900799098767605776) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327672045637) (lf 8043618178033072422952) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511255) (lf 1125988426656464904) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 828750302635278472) (lf 1134986279256612880) (lf 134150485868566) (lf 828750302635278472)) (node (lf 8389107765) (lf 7822230218754297856024) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1080958477025542188) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 11007172644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798350) (lf 963862685005930536) (lf 137449960325156) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 6641602571436743295004) (lf 1630403) (lf 1630403)) (node (lf 761889) (lf 954862085505450036) (lf 761889) (lf 761889)) (node (lf 3211543) (lf 16510099574) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42334217805837) (lf 3424585) (lf 78074720927756) (lf 42334217805837)) (node (lf 11879686309) (lf 7822104113566684741648) (lf 137455463252086) (lf 11879686309)) (node (lf 61029271330831) (lf 6862999530218191224862) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192090831) (lf 9298140911126400680014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 79724190736521) (lf 3342709) (lf 891790797048430606) (lf 79724190736521)) (node (lf 135802505322647) (lf 7526974227183351070744) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587159) (lf 963862687690440744) (lf 48934106587159) (lf 48934106587159)) (node (lf 135805928128694) (lf 1098966829160628236) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 87421711769747) (lf 918841536568459288) (lf 891797393312727066) (lf 87421711769747)) (node (lf 4228341815) (lf 7896044216647034552344) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051418) (lf 8043708253324154880046) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056889) (lf 141302814277682) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 981891932828155950) (lf 13288128562) (lf 270365)) (node (lf 1630279) (lf 7822230220953321111580) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 8043681236124437119030) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 1157562559160598638) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221601413) (lf 3506473) (lf 9076437670186895654920) (lf 13221601413)) (node (lf 98967590576260) (lf 102263037648954) (lf 108864805060676) (lf 98967590576260)) (node (lf 57729796874309) (lf 7822320292945868685340) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605859799080) (lf 7896125300132025040954) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 1107962482066341900) (lf 7526974222789667537028)) (node (lf 3288703017) (lf 6641539514444890226704) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 9297996769550045495326) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 1080983765792981082) (lf 16846332147) (lf 16846332147))) (node (node (lf 47830836387863) (lf 3506557) (lf 9224443971639603740686) (lf 47830836387863)) (node (lf 16711622837) (lf 8855148807692109463576) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 9150395803058917769260) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854496202495295672) (lf 10805755926) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618172539877081226) (lf 981891931620196380) (lf 137449289236506) (lf 8043618172539877081226)) (node (lf 499761) (lf 954846692342661144) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 7600878312461798129716) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 13288128545) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 3227955) (lf 891787497708077064) (lf 110511187370117)) (node (lf 15637815465) (lf 963886881576763476) (lf 9076897070334237114436) (lf 15637815465)) (node (lf 128106595131529) (lf 9298140883638609985564) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 981886981804605498) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 3539297) (lf 675618012786769934) (lf 87420906365067)) (node (lf 32439284441139) (lf 7379481334988652527632) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 1134993975972691998) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 725157614459142152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 774698305241579536) (lf 107762206408726) (lf 118209782210711)) (node (lf 104466222637210) (lf 6641611576436974796824) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 7822338316140471222316) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 17248239642) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 990895282853224588) (lf 1116979577060089886) (lf 9076680879959936892964) (lf 990895282853224588)) (node (lf 1515697) (lf 7526983236581629083676) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 7822338320538517733428) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 15570108449) (lf 3375377) (lf 3375377)))) (node (node (node (lf 122891) (lf 3547567) (lf 135249057988616) (lf 122891)) (node (lf 7181033483) (lf 131954482593904) (lf 16375513170) (lf 7181033483)) (node (lf 14027432133) (lf 7379472335485979164702) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 927853681880711244) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 3309935) (lf 9529868302) (lf 9346855575561)) (node (lf 134153036538020) (lf 7896161305839299887120) (lf 134153036538020) (lf 134153036538020)) (node (lf 102762974726248130400632900) (lf 8043681228427855724584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537923154006) (lf 738678858970333196) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454280) (lf 711652308504789016) (lf 1125982378402660374) (lf 972878685320454280)) (node (lf 12685107381) (lf 810731504266543128) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 7896017207143898185774) (lf 67626341195859) (lf 67626341195859)) (node (lf 16980549821) (lf 1098968476816801825) (lf 16980549821) (lf 16980549821))) (node (node (lf 122606218076311) (lf 1135014319756378152) (lf 1107975676206137380) (lf 122606218076311)) (node (lf 1459208065542299714) (lf 7527046286976412385308) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 663585) (lf 9298140896832749518900) (lf 663585) (lf 663585)) (node (lf 3375385) (lf 17249026170) (lf 3375385) (lf 3375385)))) (node (node (node (lf 86321394720907) (lf 3375437) (lf 675616913275142156) (lf 86321394720907)) (node (lf 11611185293) (lf 9297843639466133225488) (lf 1126030756914511954) (lf 11611185293)) (node (lf 100949364644900102929432590) (lf 7896017198347805163550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436268718) (lf 1117005965742243918) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 114908697043081) (lf 3309943) (lf 9224263827654508593166) (lf 114908697043081)) (node (lf 3825655861) (lf 8043483061248158040088) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 1134999473530830888) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528306077785) (lf 882783596853862414) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 102814874558611) (lf 963877532842246168) (lf 1098962979258777626) (lf 102814874558611)) (node (lf 4228309023) (lf 7822320290746845429784) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 927837189206294574) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 141304022384690) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 878304193998700596) (lf 1107994367903711282) (lf 1319069)) (node (lf 1468220762355195970) (lf 810733703289798684) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 7896134305132256542774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 5534653800828964536328) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1138821) (lf 3522847) (lf 8559919828922833928200) (lf 1138821)) (node (lf 160531650773029) (lf 1080962874132160564) (lf 16375513138) (lf 160531650773029)) (node (lf 117661167575234) (lf 8043600157037493141532) (lf 117661167575234) (lf 117661167575234)) (node (lf 1990851) (lf 8043744286519220420662) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3359055) (lf 84671790792716) (lf 112711552835723)) (node (lf 11142328850567662002190) (lf 6862891436130552741904) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609439662223) (lf 7822239229252087496734) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132323209296) (lf 9298140914424935563348) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403111059) (lf 3473785) (lf 135249460641806) (lf 10403111059)) (node (lf 3825639449) (lf 6198817661073102192664) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 8855220876281263800364) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 17248141326) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407194820755) (lf 1135014318682636312) (lf 9002893898167406329882) (lf 120407194820755)) (node (lf 12819325111) (lf 7822338305145354944536) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 954858786970566702) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 17248583748) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3260715) (lf 675614716399370248) (lf 40133852274697)) (node (lf 1491118) (lf 1135017070347386952) (lf 13154009156) (lf 1491118)) (node (lf 99135754527527676485861384) (lf 9298077833243826683932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355549880520) (lf 9298086856935755857978) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1171471) (lf 3440987) (lf 9224263826554996965388) (lf 1171471)) (node (lf 7583703057) (lf 7895918111459421437968) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 7896134291938117009438) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 1135039055949430896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 3441023) (lf 7305649325995941199894) (lf 1252047979033067543)) (node (lf 4094124059) (lf 6715371531134182948888) (lf 4094124059) (lf 4094124059)) (node (lf 9076798002144061472918) (lf 7822239236948668891180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243630683) (lf 1098966829831716886) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 33537051025421) (lf 774706001822973982) (lf 882795691481907236) (lf 33537051025421)) (node (lf 1056817) (lf 981868290106933272) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 7379535397975390371892) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 141300532396102) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 107761266884616) (lf 110512261243017)) (node (lf 128104984289445) (lf 116561319805012) (lf 135253218738246) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 6420223629252828135454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980467885) (lf 1135009369135480890) (lf 16980467885) (lf 16980467885))) (node (node (lf 113811198713999) (lf 3309923) (lf 8559964868217642598414) (lf 113811198713999)) (node (lf 3557187621) (lf 7600878292670588829712) (lf 3557187621) (lf 3557187621)) (node (lf 1522266157712302146) (lf 8043591156435308150824) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104664330421) (lf 141296371646472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851410) (lf 918813493921603600) (lf 8560181045397803286550) (lf 963870386419851410)) (node (lf 1548349) (lf 7895990173451506008088) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 7896161321232462676012) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084829) (lf 1157560354500165658) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 34636696870927) (lf 878300894658461736) (lf 9002902910864219226148) (lf 34636696870927)) (node (lf 2105505) (lf 8855148809891132719132) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 7822347327737772490804) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 15973228654) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84671925944459) (lf 3342661) (lf 9076842994153359736840) (lf 84671925944459)) (node (lf 1342130966965354506) (lf 5829855753602429288464) (lf 135255500439656) (lf 1342130966965354506)) (node (lf 14832738445) (lf 8043555122140730982430) (lf 14832738445) (lf 14832738445)) (node (lf 62129856700463) (lf 9298140910026889052236) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175837705) (lf 3457393) (lf 107761669537806) (lf 26939175837705)) (node (lf 11437260579666835947542) (lf 6198808653873847435288) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134155184308437) (lf 8043699242826365239336) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775538359) (lf 10805673996) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 32437673615371) (lf 783709902542848024) (lf 738675004639838234) (lf 32437673615371)) (node (lf 12685058205) (lf 7896026202248525037592) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 819750798149206062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634747966) (lf 1125990074983677985) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7010483411371519295630) (lf 900827139401121836) (lf 9224443983734231646244) (lf 7010483411371519295630)) (node (lf 117111478853765) (lf 774704906270769180) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105567) (lf 7379535399074901999670) (lf 2105567) (lf 2105567)) (node (lf 3522841) (lf 141303753916498) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3260709) (lf 639585917232857096) (lf 1597579)) (node (lf 95119098552453) (lf 963877534855512118) (lf 134148203888690) (lf 95119098552453)) (node (lf 48933166964805) (lf 7600896313666168111132) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 1116992771602710582) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479126669) (lf 3195219) (lf 9224065668171392303116) (lf 112710479126669)) (node (lf 16040583343) (lf 7895909104260166680592) (lf 16040583343) (lf 16040583343)) (node (lf 999913480378695822) (lf 7379535385880762466334) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175194345) (lf 1117009264277127252) (lf 16175194345) (lf 16175194345))) (node (node (lf 5704687641) (lf 3219847) (lf 1098956382189273102) (lf 5704687641)) (node (lf 8120639513) (lf 6862900447727854010392) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 7379508371979579588652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 1157559254183215118) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073868947) (lf 878288799225069596) (lf 8560181047596826542106) (lf 120409073868947)) (node (lf 12819292319) (lf 7822347312344609701912) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1080959576537169966) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1157552660737228868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989885655154697) (lf 3457325) (lf 8559982879317617229832) (lf 1188989885655154697)) (node (lf 10920940896786848227336) (lf 1117004865827602499) (lf 135253084520516) (lf 10920940896786848227336)) (node (lf 110514274869385) (lf 7896161312436369653788) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621220008) (lf 9298113878533520130106) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43433863553039) (lf 3318163) (lf 134149814779916) (lf 43433863553039)) (node (lf 16174686383) (lf 7822176171160722800656) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 954849990877544478) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 1319041) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118207768879251) (lf 684626312694005776) (lf 9076536757075279380502) (lf 118207768879251)) (node (lf 3959840795) (lf 7379472332187444281368) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 8043618180232095678508) (lf 5973401673) (lf 5973401673)) (node (lf 13946306040904549089338) (lf 738675003700289562) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 121506572230797) (lf 878304192522305566) (lf 1098968476816916516) (lf 121506572230797)) (node (lf 1564849) (lf 6198817663272125448220) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 9297996781644673400884) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 1098987171535028294) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900812294652502148) (lf 3350935) (lf 891787498513547272) (lf 900812294652502148)) (node (lf 8560118009301034107016) (lf 1117012562409111619) (lf 1107994367903809606) (lf 8560118009301034107016)) (node (lf 44535388872717) (lf 7822176178857304195102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174915757) (lf 7896161336625625464904) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198828687) (lf 3228009) (lf 84671925010446) (lf 113811198828687)) (node (lf 7852171301) (lf 7600959357463881646096) (lf 7852171301) (lf 7852171301)) (node (lf 64327135158341) (lf 7896026211044618059816) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513849524) (lf 1098966828892192776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972893719) (lf 981863889644314640) (lf 10067001366) (lf 5972893719)) (node (lf 8389107771) (lf 6862999526919656341528) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 963864886713696300) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 882795691481792545) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86440483642843358226989070) (lf 918841537642201128) (lf 130852890460196) (lf 86440483642843358226989070)) (node (lf 581699) (lf 6862945485923151052828) (lf 581699) (lf 581699)) (node (lf 761945) (lf 7896161325630509187124) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 16375881844) (lf 3293461) (lf 3293461)))) (node (node (node (lf 24740957921293) (lf 3260743) (lf 639588116256112652) (lf 24740957921293)) (node (lf 3020201997) (lf 6641512492847125954576) (lf 137454926381166) (lf 3020201997)) (node (lf 61029271330887) (lf 7527055295275178770462) (lf 61029271330887) (lf 61029271330887)) (node (lf 13503584177088541573166) (lf 1135019264740130892) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 82209907429036952849072140) (lf 3178869) (lf 9076680867865308987406) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 6715317487938654404632) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 8043735271623384268840) (lf 1761367) (lf 1761367)) (node (lf 136356019716278) (lf 1044923633632083980) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 10404224882845128286218) (lf 878304192119652376) (lf 9002749782979330211866) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 7379535382582227583000) (lf 16980091037) (lf 16980091037)) (node (lf 137453853442267) (lf 8855337970971087274030) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105473) (lf 1056818) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843072142) (lf 900827139535339566) (lf 1044942872669356082) (lf 8191210140627843072142)) (node (lf 918844288368394372) (lf 6862999529118679597084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105565) (lf 9297996782744185028662) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 1157560359734657128) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 11074084997) (lf 3408169) (lf 639585919380340744) (lf 11074084997)) (node (lf 98967590600869) (lf 954870335869190202) (lf 1108016358136594482) (lf 98967590600869)) (node (lf 44535120453641) (lf 9150422815860589019164) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361844068098088) (lf 9298059835337991585850) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 112711552835717) (lf 3342675) (lf 76971317280780) (lf 112711552835717)) (node (lf 3288719401) (lf 6198817656675055681552) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770998018190) (lf 8043618172535514284062) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175145137) (lf 1117010363788755030) (lf 16175145137) (lf 16175145137))) (node (node (lf 151738242203676) (lf 3416479) (lf 9076842997451894620174) (lf 151738242203676)) (node (lf 16711622839) (lf 7822131139562495524888) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 7896017206044386557996) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 882787994900373526) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539944263826) (lf 954870333855924252) (lf 130852219371546) (lf 8043618172539944263826)) (node (lf 516145) (lf 7896161310237346398232) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 6863008549512073887796) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 1107993268392067105) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92918464454789) (lf 3522863) (lf 90169080578056) (lf 92918464454789)) (node (lf 11342749833) (lf 981897981551394894) (lf 1107993268392181828) (lf 11342749833)) (node (lf 128106595147913) (lf 963856090620674076) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007723) (lf 8855419042361449857082) (lf 1007723) (lf 1007723))) (node (node (lf 9961593097067841052682) (lf 3473761) (lf 1098955282677645324) (lf 9961593097067841052682)) (node (lf 11879653521) (lf 7822194185559232315408) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 9298140884738121613342) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320661) (lf 137449759055994) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100615985488019) (lf 878288798419763216) (lf 1044917583901769750) (lf 100615985488019)) (node (lf 94905178124558541550665754) (lf 9150359763266782461976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 7896107278036934131756) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 891797393312587802) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 990879889489084556) (lf 963877533244899358) (lf 8560172045895129923620) (lf 990879889489084556)) (node (lf 1548465) (lf 6715326497336932417564) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 8043681235024925491252) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 1318994) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1812045835) (lf 3473729) (lf 127552476479496) (lf 1812045835)) (node (lf 7181131821) (lf 1117024657037197379) (lf 9224471024023693590598) (lf 7181131821)) (node (lf 1495239061920055308) (lf 6420241643651337650206) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957100478636) (lf 981894678385999944) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 927837191354318991) (lf 3211631) (lf 9224110705267177717774) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 7822338300747308433424) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241820741) (lf 9297996775047603634216) (lf 6241820741) (lf 6241820741)) (node (lf 69827109511223) (lf 725157614727577612) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972865490711134344) (lf 79173293465616) (lf 135249997512726) (lf 972865490711134344)) (node (lf 4094009373) (lf 7896017195049270280216) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1116987274044571692) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 17248321572) (lf 16980599005) (lf 16980599005))) (node (node (lf 86441664369572614550765582) (lf 981877083783847976) (lf 1044925280483426340) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 6715389547731715719196) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 8043744285419708792884) (lf 729169) (lf 729169)) (node (lf 3277079) (lf 16509837430) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887652997286160605194) (lf 3457353) (lf 639588118403596300) (lf 9887652997286160605194)) (node (lf 11879686285) (lf 7895891089861657165840) (lf 1099005860212703314) (lf 11879686285)) (node (lf 12322920488879407095878) (lf 7379508364282998194206) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 132507191861423) (lf 981897976920883278) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 97316511015049) (lf 3211639) (lf 8560181040999756775438) (lf 97316511015049)) (node (lf 16577388695) (lf 7600761203478323494936) (lf 16577388695) (lf 16577388695)) (node (lf 65426915254295) (lf 9298140890235679752232) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 1157559254048997388) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769739) (lf 927825091357073432) (lf 10335174682) (lf 87421711769739)) (node (lf 4228341791) (lf 8043618169236979400728) (lf 4228341791) (lf 4228341791)) (node (lf 137453719216282) (lf 8855364992568851546158) (lf 137453719216282) (lf 137453719216282)) (node (lf 1056881) (lf 141303619682354) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 1116988373153112110) (lf 108857154650162) (lf 270361)) (node (lf 47834058006599) (lf 7896017197248293535772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 900819989488533558) (lf 1777825) (lf 1777825)) (node (lf 3473693) (lf 1108019656671526945) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221798021) (lf 3522857) (lf 9224011622776840503304) (lf 13221798021)) (node (lf 12282355881) (lf 927851487487967304) (lf 8781541999571487998020) (lf 12282355881)) (node (lf 57729259970569) (lf 8043681221830785957916) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 8043699252721969889338) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 107761535320076) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 6862900443329807499280) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 837756400565698590) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 9298276025712291807322) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447000599) (lf 3539325) (lf 9224480000436622770190) (lf 47832447000599)) (node (lf 12416524441) (lf 9150296712871999160344) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101254) (lf 9297969755648862617644) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056315) (lf 17248206870) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1116978477548462108) (lf 1044919782925287450) (lf 1286173)) (node (lf 499745) (lf 8043744270026546003992) (lf 499745) (lf 499745)) (node (lf 16980353229) (lf 7822239241346715402292) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 13288874054) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111941) (lf 3277107) (lf 9127215112) (lf 110512261111941)) (node (lf 12416524425) (lf 981901280086278228) (lf 13288226886) (lf 12416524425)) (node (lf 128107132035209) (lf 981870489130188828) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980517099) (lf 9298239979323086733370) (lf 16980517099) (lf 16980517099))) (node (node (lf 96216999387275) (lf 3162467) (lf 7231799294908138962958) (lf 96216999387275)) (node (lf 168228903354419) (lf 783705508455759888) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027399313) (lf 6641602578033813061672) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 725162012505718792) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 819742003801809042) (lf 878296495001272336) (lf 882787995840184342) (lf 819742003801809042)) (node (lf 137451705696443) (lf 7379481339386699038744) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 8043699245025388494892) (lf 8120901657) (lf 8120901657)) (node (lf 1135045110511911098) (lf 1157552657918656538) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 9224254832549881741348) (lf 1302559)) (node (lf 1515681) (lf 7600770212876601507868) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 7896125296833490157620) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 15570575464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 221195) (lf 3178821) (lf 137448081276936) (lf 221195)) (node (lf 7181131787) (lf 1135043453861691459) (lf 16509747282) (lf 7181131787)) (node (lf 14027432077) (lf 7527046288075924013086) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574827) (lf 7896161338824648720460) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175854093) (lf 3342703) (lf 78070828908558) (lf 26939175854093)) (node (lf 1098981675520925860) (lf 1080943083862753296) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 900812292907139112) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923153974) (lf 1157515273583230988) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 878288798956634136) (lf 9224416954439885979670) (lf 1269787)) (node (lf 12685107373) (lf 6863008534118911098904) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 8043591159733843034158) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980353213) (lf 1098968479837356068) (lf 16980353213) (lf 16980353213))) (node (node (lf 105014032031887) (lf 92367432998952) (lf 1125990074984054820) (lf 105014032031887)) (node (lf 1459212463588810818) (lf 7822194192156302082076) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 106390194915959185433296928) (lf 981883683269722164) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 127550328815649) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95117487743115) (lf 3391821) (lf 82472767504396) (lf 95117487743115)) (node (lf 12684992653) (lf 684626316653428752) (lf 1108019656671526994) (lf 12684992653)) (node (lf 131405666967751) (lf 8043591150937750011934) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080995317913600174) (lf 1135020364251758670) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 9530130446) (lf 7674566190327676371080)) (node (lf 3825655849) (lf 8855139800492854706200) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 6641611587432091074604) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 891790796242821134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120407060603027) (lf 981868287690825752) (lf 1125984577425653786) (lf 120407060603027)) (node (lf 8523341879) (lf 7896107267041817853976) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 7896161322331974303790) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 891820483057057825) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 900827139937992756) (lf 1126008766681628722) (lf 1319065)) (node (lf 1468220762757849154) (lf 6863008536317934354460) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 927841587252805686) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 5682227753418909384712) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 9002641686692668473352) (lf 1204357)) (node (lf 160532187643941) (lf 98964502765620) (lf 16509747250) (lf 160532187643941)) (node (lf 117661570228418) (lf 819740902544556060) (lf 117661570228418) (lf 117661570228418)) (node (lf 16242262210) (lf 9298140897932261146678) (lf 16242262210) (lf 16242262210))) (node (node (lf 86321394720901) (lf 3457359) (lf 693631313932140556) (lf 86321394720901)) (node (lf 11879702671) (lf 7379400270195359711248) (lf 11879702671) (lf 11879702671)) (node (lf 131405532684431) (lf 7896026205547059920926) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323012656) (lf 981901275455766612) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10335994003) (lf 3506553) (lf 137448483930126) (lf 10335994003)) (node (lf 8120639541) (lf 6346391613663047041048) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 783720901618548780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 1157552657113350158) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102815008776331) (lf 83571339976728) (lf 9076680874462378754074) (lf 102815008776331)) (node (lf 12819325103) (lf 8043699234030272217112) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 981880384734838830) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 107757643005985) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 3309867) (lf 693629112761401352) (lf 40134926016521)) (node (lf 1384489) (lf 109964250038344) (lf 127556503011396) (lf 1384489)) (node (lf 114912455614661) (lf 918820094346887196) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549880488) (lf 927843786276061242) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 17043571204107) (lf 3473755) (lf 9395912716) (lf 17043571204107)) (node (lf 11879702701) (lf 8043492064049366286352) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 8043708244528061857822) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 1135043453995942008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116695) (lf 3473791) (lf 90170020102166) (lf 1252047979033116695)) (node (lf 4228341811) (lf 7895963151853741735960) (lf 4228341811) (lf 4228341811)) (node (lf 1108007568553853078) (lf 819749698637578284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827243630651) (lf 1157559254720086038) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 51129237069837) (lf 878296495940796446) (lf 891802890870865956) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 1080947481909264408) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 7822257255745224917044) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 1044943976006484038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 756688309946753156) (lf 3522871) (lf 9002893888271801679880) (lf 756688309946753156)) (node (lf 101716168319113) (lf 981902379597906006) (lf 137452242026566) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 6862945487022662680606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772262573) (lf 918844283602698312) (lf 15772262573) (lf 15772262573))) (node (node (lf 96217938911371) (lf 3342691) (lf 8781325797102559870990) (lf 96217938911371)) (node (lf 64324987412517) (lf 7896026197850478526480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846519874) (lf 810740300359565352) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135043461982863572) (lf 1044923633363648520) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1253401) (lf 954842291477438480) (lf 9002902903167637831702) (lf 1253401)) (node (lf 4094124085) (lf 8043564126041450856472) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 8043735273822407524396) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619420) (lf 1157562553523453978) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882915343) (lf 878304193193394216) (lf 9224263839749136498724) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 9150296715071022415900) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 7896134304032744914996) (lf 778329) (lf 778329)) (node (lf 3178773) (lf 15972966510) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3162439) (lf 5534662810227242549260) (lf 1155085)) (node (lf 1342130966965370890) (lf 6198790635077291409424) (lf 137454523727976) (lf 1342130966965370890)) (node (lf 990906280989720716) (lf 6641611579735509680158) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438324303) (lf 981896877409255500) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361882121) (lf 3482023) (lf 882783597793673230) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 6346382606463792283672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154915848388) (lf 918826691416653864) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905775308983) (lf 17248124940) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859659787) (lf 878297595049787416) (lf 7231862351899992031258) (lf 50029859659787)) (node (lf 16980091061) (lf 8043600154838469885976) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185242) (lf 8043618181331607306286) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 115457138711704186634616894) (lf 108856349179937) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191075032088930599054) (lf 918841537910636588) (lf 891820483057057842) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 6862972507520915324956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826977) (lf 7822257256844736544822) (lf 1826977) (lf 1826977)) (node (lf 3195163) (lf 137447141425185) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 7231763262812585050120) (lf 1597587)) (node (lf 99517145063557) (lf 1135014320695902262) (lf 135247849734194) (lf 99517145063557)) (node (lf 57729259987013) (lf 7822257242551085383708) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 1135007170112225334) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552868493) (lf 3227987) (lf 90169349013516) (lf 112711552868493)) (node (lf 16040452239) (lf 8043483056850111528976) (lf 16040452239) (lf 16040452239)) (node (lf 1071971074416623758) (lf 7527109338470707314718) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194321) (lf 1135023662786642004) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704687645) (lf 3244411) (lf 1107963581578231822) (lf 5704687645)) (node (lf 12416639157) (lf 7379409281792660979736) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 7527082324569524437036) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 1107974028549603342) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073868939) (lf 837755297094647836) (lf 9002902905366661087258) (lf 120409073868939)) (node (lf 12819226783) (lf 7896134288639582126104) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 9298276001523035996206) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 1098986069003108385) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989886728896521) (lf 3506477) (lf 9002704737087451774984) (lf 1188989886728896521)) (node (lf 89464347826477860678565896) (lf 1135019269370642508) (lf 137452107808836) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 8043735265026314502172) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 954865384040333370) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794827) (lf 3375457) (lf 135249326424076) (lf 43432789794827)) (node (lf 11879686313) (lf 756683910691487760) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 8043744273325080887326) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 141302814277665) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100615985504407) (lf 878285499884830736) (lf 9224110709665224228886) (lf 100615985504407)) (node (lf 8254873651) (lf 7527046284777389129752) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 9297996777246626889772) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229403) (lf 738678859909857306) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 121508719730843) (lf 900827138461597726) (lf 7305793448880598712356) (lf 121508719730843)) (node (lf 1564833) (lf 6346391615862070296604) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 837768495193604148) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 1157559257941311558) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900812294652559497) (lf 3375425) (lf 9002902895471056437256) (lf 900812294652559497)) (node (lf 3959808045) (lf 1135026965952036954) (lf 1126008766681727046) (lf 3959808045)) (node (lf 51132458639373) (lf 7895963155152276619294) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980222125) (lf 954873080621727816) (lf 16980222125) (lf 16980222125))) (node (node (lf 783713206245908618) (lf 3260777) (lf 90169483231246) (lf 783713206245908618)) (node (lf 134702591025317) (lf 7822320286348798918672) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933445) (lf 819747499614322728) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982617780) (lf 1157559253780561928) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 5972893705) (lf 1080943082922860560) (lf 127553416003606) (lf 5972893705)) (node (lf 4094074925) (lf 7379508360984463310872) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 9298140892434703007788) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 891802890870751265) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664234464075638292494) (lf 927833887450095656) (lf 134151425392676) (lf 86441664234464075638292494)) (node (lf 680003) (lf 8043537106642709839900) (lf 680003) (lf 680003)) (node (lf 761937) (lf 8043735278220454035508) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 17248977012) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42333143965709) (lf 3293511) (lf 7231763265011608305676) (lf 42333143965709)) (node (lf 11068316686594672459788) (lf 6862873421732043227152) (lf 135256305746036) (lf 11068316686594672459788)) (node (lf 52232104501263) (lf 7822203200455068467230) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503521126143666798638) (lf 7896161339924160348238) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 9224254820455253835790) (lf 82209907429036952849072136)) (node (lf 12819292311) (lf 6862891440528599253016) (lf 12819292311) (lf 12819292311)) (node (lf 48934106587207) (lf 954855488435683368) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117028513516011702) (lf 1157552656979132428) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10404369013426366930954) (lf 900827138058944536) (lf 9224110711864247484442) (lf 10404369013426366930954)) (node (lf 9298010295745849426076) (lf 7527109335172172431384) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122060556427418) (lf 900815591442022446) (lf 122060556427418) (lf 122060556427418)) (node (lf 1056895) (lf 2105394) (lf 1056895) (lf 1056895))) (node (node (lf 1318945) (lf 954870335063883822) (lf 1071964470836232242) (lf 1318945)) (node (lf 954873085387358340) (lf 7379508363183486566428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1810593) (lf 837769594705231926) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 1157562558757945448) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 13221568645) (lf 3424553) (lf 8559928836122088685576) (lf 13221568645)) (node (lf 94569275629700) (lf 981891933633462330) (lf 1126030756914511922) (lf 94569275629700)) (node (lf 48933166964745) (lf 9297996768450533867548) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551554600) (lf 900822188511789114) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 112711552966797) (lf 3391829) (lf 1044912086343630860) (lf 112711552966797)) (node (lf 3288719377) (lf 6346391609265000529936) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 8855274911780210950174) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 1135024762298269782) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1237015) (lf 3441021) (lf 9224416950041839468558) (lf 1237015)) (node (lf 12416622761) (lf 7895918115857467949080) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 8043591158634331406380) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812229816) (lf 891795194289332246) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263818) (lf 963877533110681628) (lf 134150754304026) (lf 8043618172539944263818)) (node (lf 516129) (lf 8043735262827291246616) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 7379517383576880857140) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1126007667169984545) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499205) (lf 3162419) (lf 8560027915313891016712) (lf 110510650499205)) (node (lf 15637749925) (lf 1117005965339246659) (lf 9224416979728653418564) (lf 15637749925)) (node (lf 128107132035269) (lf 8855419025868775440412) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958123) (lf 9150566947541339553850) (lf 1958123) (lf 1958123))) (node (node (lf 9961593105863934074890) (lf 3490145) (lf 1107962482066604044) (lf 9961593105863934074890)) (node (lf 16174686377) (lf 9150359758868735950864) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 981871588641816606) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320629) (lf 725156514947497992) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118208171532435) (lf 756683906732064784) (lf 1098960780235522070) (lf 118208171532435)) (node (lf 138001394393243) (lf 9297933715856727310360) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 8043681230626878980140) (lf 5973385241) (lf 5973385241)) (node (lf 1135045111048913114) (lf 10335035418) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 990895282853224602) (lf 981891931754414110) (lf 8781532974780047196196) (lf 990895282853224602)) (node (lf 1548449) (lf 6862900449926877265948) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 9298059832039456702516) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 1056850) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3506497) (lf 130851011411976) (lf 106507)) (node (lf 7181017099) (lf 1135039055815114819) (lf 15570108498) (lf 7181017099)) (node (lf 1495245659191222284) (lf 6641602572536254922782) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 138554170245292) (lf 1080973870188331080) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 927837191354310794) (lf 3244399) (lf 882783596854001678) (lf 927837191354310794)) (node (lf 134153036562613) (lf 918813497277120528) (lf 134153036562613) (lf 134153036562613)) (node (lf 7852499029) (lf 837761898123837480) (lf 7852499029) (lf 7852499029)) (node (lf 66528440148023) (lf 1157507577001721868) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454294) (lf 702645109250031640) (lf 137449020801046) (lf 972878685320454294)) (node (lf 8389107757) (lf 8043591147639215128600) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 1135001672554086444) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598973) (lf 90165456699425) (lf 16980598973) (lf 16980598973))) (node (node (lf 87421577519247) (lf 981891932425502760) (lf 1071946878650302500) (lf 87421577519247)) (node (lf 46734412161093) (lf 6862963500321660567580) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 9298122882434240004148) (lf 729121) (lf 729121)) (node (lf 3293463) (lf 17248993398) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9887797112474236461066) (lf 3490121) (lf 8559928838321111941132) (lf 9887797112474236461066)) (node (lf 103915460010125) (lf 8043465042451602014224) (lf 1126027458379579474) (lf 103915460010125)) (node (lf 12322848423588720590862) (lf 7600869293167915466782) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131407411798191) (lf 9298239990318203011150) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 114908697059465) (lf 3252619) (lf 8781541969884674048014) (lf 114908697059465)) (node (lf 1107989974287310998) (lf 7822122132363240767512) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 52232641470535) (lf 981877086199955496) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 1107974028415385612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 102815008792731) (lf 954846689523949592) (lf 84667898675226) (lf 102815008792731)) (node (lf 8523341883) (lf 9297996766251510611992) (lf 8523341883) (lf 8523341883)) (node (lf 137453853434010) (lf 9150512897748741242926) (lf 137453853434010) (lf 137453853434010)) (node (lf 2105597) (lf 135247849472033) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 1135002771931029550) (lf 1044943972181000242) (lf 270353)) (node (lf 12027664488512367419458) (lf 8043591149838238384156) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 918834387998048310) (lf 2105553) (lf 2105553)) (node (lf 3490077) (lf 1126035157578367094) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 882795696314450053) (lf 3162411) (lf 6051207670890045292552) (lf 882795696314450053)) (node (lf 12215238824) (lf 954873085252239432) (lf 9002902928456405270596) (lf 12215238824)) (node (lf 57730333745161) (lf 900805695837372444) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803241) (lf 918836587021303866) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980976582794) (lf 3293529) (lf 108861046964236) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 7379409277394614468624) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 7600959365160463040542) (lf 5436465169) (lf 5436465169)) (node (lf 137455464251635) (lf 1117012562812010586) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 47832447049751) (lf 3359103) (lf 693636809342795798) (lf 47832447049751)) (node (lf 16711622825) (lf 9297870665461944008728) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962077846) (lf 810742499382820908) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827377979483) (lf 82468875280406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1946378253) (lf 85770363232284) (lf 1098962979259039770) (lf 1946378253)) (node (lf 466993) (lf 9298122867041077215256) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 7896026217641687826484) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 13288611910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001391241) (lf 3309875) (lf 74772294025224) (lf 92919001391241)) (node (lf 15637881001) (lf 1117009263874179139) (lf 127556637229126) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 1080949680932519964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175161549) (lf 1080966173606936634) (lf 16175161549) (lf 16175161549))) (node (node (lf 113809185431691) (lf 3195235) (lf 7305586271203111387150) (lf 113809185431691)) (node (lf 168229171789875) (lf 7379508356586416799760) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948497) (lf 7527055300772736909352) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 891801246032773128) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963857191877664914) (lf 878297594512916496) (lf 9002893895968383074326) (lf 963857191877664914)) (node (lf 1126004373065261210) (lf 7527055291976643887128) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103972048106303450790821912) (lf 918828890439909420) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9298289549712696230074) (lf 1157555956453589018) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044242358287) (lf 86869874860062) (lf 108862657576996) (lf 17044242358287)) (node (lf 2105529) (lf 7822131141761518780444) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 8043699249423435006004) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 15570313320) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597722763) (lf 3195205) (lf 1044909887320637448) (lf 9597722763)) (node (lf 1342104577880981514) (lf 136347898544195) (lf 16778215506) (lf 1342104577880981514)) (node (lf 14832738501) (lf 7600833264370896437278) (lf 14832738501) (lf 14832738501)) (node (lf 62129856929839) (lf 8043735291414593568844) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 44531361898509) (lf 3375473) (lf 1044913185855258638) (lf 44531361898509)) (node (lf 1499191) (lf 1116971880881782800) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 7600977385056530694184) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684412239320891446) (lf 882782497342234636) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 878294296514854936) (lf 9224443976037650251798) (lf 32437673631771)) (node (lf 12685107357) (lf 7379517368183718068248) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 9150395804158429397038) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 1157559255659610148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 810742495423397932) (lf 9224416962136467374116) (lf 122606218076303)) (node (lf 1459212463857246274) (lf 7895981168451274506268) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827037) (lf 1080962875072053300) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 141302814277714) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112709673787531) (lf 3457357) (lf 675616915422625804) (lf 112709673787531)) (node (lf 846773498580074636) (lf 5829873768000938803216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858267791) (lf 6863008537417445982238) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957436039342) (lf 8043744303011894837332) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 127552879132686) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 9150287705672744402968) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 6862972516317008347180) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 9529729038) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102814874558603) (lf 1080947480969371672) (lf 7305793443383040573466) (lf 102814874558603)) (node (lf 4228243487) (lf 8043681219631762702360) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 8043735274921919152174) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 13153894433) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 918841538447507508) (lf 671794) (lf 1319057)) (node (lf 118211393167559) (lf 7379517370382741323804) (lf 118211393167559) (lf 118211393167559)) (node (lf 23757406274) (lf 7896161326730020814902) (lf 23757406274) (lf 23757406274)) (node (lf 3440927) (lf 630578717978099720) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p40104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382c3bc8e0d0c1637d441587771c12194c3288fe308c60f843bb8e0f0ef2383470186a3258628427f1c77b1c161de4706860d199e0efc1dc8fe32683082c16e529b8f3a1f927f1c7791c1a1ddc7078da30d4a3f8c2f985ed09c23e4c2678e029c131dec41587770ca64a6c2f985ed09c61de4706877b1c1618346678777077e0ee4704529b8ef61ddc41586510ca6382c3bc8e0d0c1637d43068ccf077e0ee41f08e098d9e37de10582d290571de43bb83bf07721804415936b05a61b226f7c46301352b263058fc090570efc1dc8ac91056359635082d6905737dc56482010c721dec70587771c1e1db42fb85f30bda019c13d8d270cb237bc14f835704de118c415882d0f2a1e6447089190e9e173c2c6857f0d0e1a2c6038e091aca18249a0929b089137de56486390c021de4706877b1c161ddc707876d0bee17b41e283b90376301c2c683590e9e244c3ca88e125a61b1c6f793350cb237dc10584a3199e0a8c306868a959318043bc8e0d0eee383c2f683c50772368c36486a526da3bd40dd8ac9142137be1d883b9067a37bc3bc8e0d0ef6382c6fa86250c163fbe7b9832f1fdd4dbe0b187231e8d4db603387791c1a1dec70587771c1e1db42f985ed26d6080413d8d270cb20a7c1ab826f08c620b427587991c06246435185850e9d4dae3bc8e0d0eee383c1df83b905ba368c35293699ebe0b147ba5367a5e623fa7a0c3db10bb17fc42e8dfd921622f26b2c77b1c1617dc2f283c30762196c14884911aca19946fe4a11877217b41e281bb180e3bd40cf8a111e814b0e77a92c315932b2460352c38bda0f141dc81ba95932b242f983c5077e0ee408282d702ae368c0848b6a9593067c7a04a11942217b41e283b90376301c564801126ce17cc1e283bf25860054701815b02162daa9b3cef507860ee49b48f5e95933bd42fb83c507860ee403180ff26ce088c564823500da09fc693536984fe09b469353679e1a17dc1e283c31d9e040406d8ac8a6cb0cbc965536380c6066a9b0c77b0eee18dc3284891898e1e26001889111b21e229afc1d703254d76945888ea6b717dc2f9801b002611223bec00300621df43d0c90b0f414d660318010a6af0b3410453558712061c0f553538c3e1c6a5f1d353069a0d245f1535397ae0d5c60b53518ee614bc2d285dca69f0e9c381932110a5101e1e98406a67312d499c534d876217940f5417b82fe05ec008534b80c202729a4c1fb036d225e44b85dca68f1dbc2bd8729268717749a18766a68b177497a9343a63222ba9a0c36503f605f40db491f923e2484488533f83f60d7c1c283c6a67b02b40558b08a6771a6c303533987c211020cbc54909c906560cb800b03294c9e1e885bb26664c9a99bc5e50bce0f1a99ac3e10b2e119a999c58f0b220fc25a0cb1301522d02998c851074d4a1e2ff928704c54c9e25793270bf54cbe00684050919327e64f80ad015631aa64fcc9f015235aa996c3d107dd4c6e98d83a6a657082c12653298d321bb2993c42909194c961e98010a647018404c52c78f3a22ea3e9d2c70fa54c863cb89008fe317743f889151161225e4588915112d22de3cd88b70bb94c7e2f0848c905f16241378459105e220645c8880a63b0bec36c83a725ea4c6e42793199242247a98bc90d0fa54c562a787188fd323dc3f453138c72195a988c6230e352c7658f86a516394c3e31c86549dbb0abc1b1820b1dba3b6c1e3530d855e0d8c105827ea6171a74303530984160d8c16a530786c60abc1e3415383fa054a0f2c1f903c94c1631c8606a6071e6c42b5301851a1a0297fc38506754b7e96f87d2a5fb2364412415983fa056297dc3d121391ede47b87b68ed71dbc2d7876aa5f313ec27985dc88030f4c20052f78ede16cc3b552f58ede1daa979c9150fe14bc61d388e511ce2152977c88f121f23dc487489b9242226a442c921110922fe45f85fe8fab23643ea4e778ef61ddc73e86631ced4bb62fb83c50786023c07f486f915a21ba962c05d10d24a5a414c05f25891e4e3c9882890d31e3441347838f060f3443483fca5c70f3c97147e78fce1ed648687b48f1720f43c592eb8f12000a974c01700214b961e792e4a5cf18ec3bd8678a5cb13f4971c3fd098e4b8643492df921a223296ec3df0eff21743bf88238efa000a405c4e51c051e1e41182050f0e202a96dc3cf099a230a408c79310214b66319928c898b0f3c26252d7a576207a96ad2a311154b4e1df83b905ad4a76001929d04111f1e48587c6a5a301540cf816e912722b444948c38bfe131446192cf91b22242966c42b0c494b2e1e784c705824b2644988ad107d4b1e4868838a56317fc95882c0a58b006c00852c38be617b400e84eaa583067c08a52bf918617fa95ec8372577242c40352b9a56a4ade95885fea56b0b1c15f47ad92161eb2959c2c90bfe0afc958c8c3255f236441e52ad81e64aae02f80d2a55318347e052a787720ec419d52a58dee3f023c2c78500054a8e485885ca5430cb4160478f8bfe23143c6c78f0f1a000a94fc20700064a76403890b0ef94a6e00986032533017c008529780ba099a94ac3fd252721a43c187818f02000a948c8bf251f2434434528d8bfe4a1c133528b91ee208a460c8c10bfd4a262ff9287904623dc4605285879a3e82941c4a70546183c34452818bee17cc93fc3ff087d) (ReplayFast.packedGroup 6 0x3a943b68843187e4f6c2c683590d4206a49b38700826f1dec7a28ba70ef204dc376869927b71dec2f985ed077e0ee416b84e527b504de09b880aa7bb042461f53a790a60e9a09bc77b26f6296c09b8011067f0ee41df801905a6377c7a28ba70eee042461f80910126196209bc7790ef63a8c2f985e5067e1b5c74981370a414dee1e2805f274d0cfe3bd8f45174e17cc2f2833f020a3ca429093dc867f17941e283b1067e07a2421c5ed078a0ee40b981b6867f045c3bc877b1d463d145d3830d0a7a1ddc752876d0bda0f141dc83b126f606dc3508c3f0e0216341ac88fd11fe1e7c3ca884312260ba43a58373067d4dee3bd85f30bda0f141df83b9020a0b5c27281b726f63a2a9eec11d1d254f6e745810d1bbd4f5e31b8678a7ab18dc33d53cd8b1217729e5c7df12061efa7a2d3c9279a1dec3bc8ea302524f2c096812b020a32e461f8e9310161bc436b93d71e894f4648482e9108f1e7442353cda79a4f2408b80670ef6296c1e283b90762004402f80611c8e4d3461f8cb927a24f6440581331d2616c49ea87770ef63a941ac858d03e61db41dc83b103521fbc3fb879f0f361fec48d81d10e960dd419fc71d067e38fa9ecc7770ef63a941ac858d03e61db42f685e506f64f640d487ef0fee1e7c3cd87fb123607443a585ab0e3a15cc74d53d98ef64f5e1dc83b127ab057c19d8e3ea7a7248442153d18ef61ddc75287791d460efc1dc86a10d4a0b5c6ef53cf82c23cea9e6c5f3078a0efc009815aa79717b41e283b9279204140db4e478bda0f141dc8e46a7930f141df85f302ad4f1e0f981610b561fc63f881a8a78b17dc9e1c5ed08cd4f0614c868aa77f3b3c2088f92a747183c9d153bd8ef60a3c33d53bb8ef6128c24c8e7891c31a9447053a58ef61de43bb86c70c02194a66ec77b19ba182c9d24cdd8ef6337472b53b987860efc9954fef8c1a3fba9dbd3b3115d4ed62ee87df120622ca3ccc7990f814ece49087faa7631b849d7c83911eb243447a53ad846a08629d5c7790eee1a6437586ed0d9213b416f82c309864ea696482bca74f01849a653a58c2233e266ec60d19b94e8e0138ec8a7432ea436b8ba0a73f182c0128ec8a73b1b5c749539b8ef21ddc75386d71d2d4e661869370a72f1dec3bc862d1d462e9c67c8e570c2200a476453958ef61de42fb85f3088218929c9c43b07d94e3e7f18206a7171dec3bc82410c4d4e1e3ce87c49fdf008c7644eb1a52217fa735c7790eee17cc2f68e6989c61b3a733c5f7078a0f0c05180a100be0402723c061036d35c62fb83c50786010c0814ce78ef61de411b8626984f21741ef4a33917a17fa056c7791cd61dec734877707720ec432c80ad1466194431c930d0c4e339c19e860d1fde387a519c0ad27161ddc3bd8a330ef239ac7368e690bee17cc2f68dc3271a1a942ea8219046a08dc7f5860b1c8e112427283f08bab1ddc3bd93870cb102b69c587770ef6196451987791cd639b4734876d0bda0f141dc806704f617540108d71015a399c6e18353060e4e347f58eb10c1618347238ce700862b5c15284ab01e21ef43e087950f32244c42a874f0e920e9c2c6832b184e06dc0bd8e1ea71b1dec3bc87770d9218043284e678eee1dec32c827b1cb70efc1dc82d29ae31de473587771cda0efc1dc86a10d4a0b746e145d58ef239ac3bb8e6d0baa1a949c68dc28bab1ddc3bd865904f60f0c1df80ad049a175467340ad8eee1dec32c80671cd21db42fb85e507860ec4304865126c218e47338c2701162b5c0fb82a509561a2c474879b0f8603b40528291092235c40568e5a9ccf1ddc736876d0bda17941dc83b103e616341ac874f12361e6c3fb81a902ba0cfc2b98e1f02c6399a2eac7770ef619643bc8e6b1cda39a43b6830b054618349c7808b184e16341ac93710e9e175448c868b27231e64472538f8ef239ac3bd8e690c1a0a8c185876d0be60f141df8ad709561a2c471879712021c1429e815b17154e363bb83bf0ef6196413d83b90d420b729c5c7770ef619643bc8e6b1cda1db42f983c5077e0ee49c58091184e4e3c009815b271a2e2c6e1853d061a4dc4350801905b94e3e3bc8e6b0ef639a4304860b26b6391a9c6c7791cd60c1c3bb8e6d0d4a1db42f983c5077e4e2c0488c2702b64dc429e8b8aa7171de473587771cda1dec734876d0be617b41e283bf07724e1c00a8211041a370c673815b03761a94183860d1716309c9c4c53d26e14e1e1e183b904fd4e163bd87790c4e01143124f5f8ef61de47f58f5f049618b29c1c7790dd94e063828425120a4dfe4738874a6fb09ec329537b821a042c5fd5379803200429bbc01300214dd600b824ca6e710941ea84ea9c1b1e7440e4e0b8ef21ddc1df83b90d9e0fc400e82d29beb04140084ccfa546219a415c2a5095603c2405c82b0ef238343bd87770be617b4328880b0a6a14e47018df5180f0f842714a11854a12ac34548e186a61d3a405c77b0eee20ac32886530bda0f141dc880b11c2301c04b81ba91c328443bc8e0d0ef6382c3bb8e0f0eda17cc1e283bf0b1a0d643a7937112260e7c185830d0f2a333c5b588e102b61a2c02284a71be9202e3bc8e0d0eee383c2f985ed0d421a8c405537186b21634382874f26db23fc9b5c91512254b0e2fb83c50786023c0814fe3901e218e45688629c13196c1484a118ef6)) (q (ReplayFast.packedGroup 6 0x214e3bd8851174e04249698dde839b1dec4288ba70212377c1df83b91aca1fdc3cd891b0ef607323cfc129022e1dec2f985ed0bca0f141df83b102ba07a465c815f02c238fc74d85730e6a1e7a417c77b0252045c2f983c5077e042c417437986020de41d348518252045c9e4479f8f3e20be0ab8ba68f3f1dec1d885e50252045c1e281e91972296c2f9811b02323a4c40585210dd2181a3cbd36d0e01073e3bd87770cb104b679d81051e3904a6094879512261ddc3bd8ea50b1a1de4751876d039e04b219fc0631be9073e0e786a125a5073e3bd81290f2a244c0e6c7771d4a0d642c6876d0e9d04b64708dde82531ddc3bd8ea506b207cc09b87791d461db42fb85f30bda0f141e187dd11fe1e5c6ef8129174e14f418681510042042c0818e8b15ba008c0128cf91cae0734100820b1aa601b40e78449025a13aa0e7c29d07aa0f8405684a5105d07363b683c3077e0ee416e824d025b1a843048704825317cc1e283bf02ae23fc09b87790ef63a8c3b685f7078a0f0c0e68e930a5e04a456e81030f3e00fc0208cf90c5a0c2c7778703033e073a094c7790ef63a8c0e68e930f2e377c66e812d061604a467c412d8ef61e5c6ef81cd1d2621440f987770ef63a941ac876d11fe1de4751852f19ba0e9c45885f3078a0efc1dc815b025204b400a833f05ba1a84382412d878a0efc2f9815b01b21de43bd8ea30a5e296c3b683b90096214c008812d05ae1a8438048538ef21dec751852f0eee3a942c681f3026e1db42fb85e510a632e42d8837f0bba3634252849f015a39e49e280cb085a1232429c77b0bca0f14097880b06e60de471f8d8d018e4d52094c3c5077e17cc0ad80210ef21dec751852f11621ef43bb8ea50b1a07cc52d876d008a00e472b84a90bba4d4407785b11d36029465c8129269a062400841cd8ef621443bb8ea506b207cc3bc8ea30eda04c40998cb910160c041bd83a70ef61e5c6ef87fd03e604dc3bc8ea30bee17cc1e283c3077e056c4298cdd15ba00fc07f879f0c5a0294777819f0399337609b877b05420a7467c930d1aa5214e3bd8041008a2b741508cf88f2f21443fe87770ef63a941ac81f3026e1de4751876d0bee0f141e1830702122e9c3cb85c70a5e14e47498e57279204c40998cb910160dec1d381d5014a03fc56e88530ef617cc1df83950542037467c81d5008a32e4098815890a71dec3bc8ea30f2e14e472b852f1d26171c0848ba7060e21443fe87771d4a0d640f981370eda3b5c09881331972202c1bd83a703aa0a840708cf9008a3ae23cbc77b0ef23a8c0848ba7060e1ddc75286a5058623fc3de81f30eda17cc1e283bf0e0a043c0ad8e8b00420cfc3cb879f15ba337442980f099bb04dc3bd84a5095202b472b83e12789214e09b877b07860ee414e8d53275a09fa3cfc03f008233723cbc3c5077e1dec3bc8ea302122e9c2f98157060e1ddc75286a50eda23fc38088510ffa0d640f981370bee0f0c0cf81cf1d2604c40998cb910160dec0e683a7014a03743cb41cf91621ff43bb877b1d4a16340f981370ef23a8c3b685f7078a0f0c36b880b025e32e42d885dd039e029406f879781fe2b72096c7790ef63a8c096812b1d261b5c405433f807600e466e41378ef63d145d387971bbe4f74429833f0ef604dc65c8f45174e07d452d85ed078a0ee40db815d00c205ec97680111c7e24440be83750f3e3a6c3fd85ab03a14bb63bb877b1d4a1de475187971bbe1a941a9833f14b61db4030817b002238fc0be8e9b0afe1c8c3a548538eee1dec3bc8797026e32e47a28ba7077e0ec408b811b02323a4c40582f70dd21b249ed47978ef61de44298627077e0ee416b877b10a617dc9cb85f325da111c1108223273a33e409b8cb90ef23a8c7a28ba7061a14f40fa87771d4a1db41df83b10d42396c100936705ee1b4434c86eb0e021b1c1ff890107c239e43cb80ad0b6a126445993cca6cf1de43bd8ea31e8a2e9c186853d03ea296c08b936715ba008c150815104561f844738818a6cf17dc1e283c302024d9c4148139080d4bb69ce8853067e3d141df83b9008e4b4c07982d310a60cfc3bd8a5b042e022c9768c3f015a382c35e87770ef63a941ac858d026e32e43bc8ea31e8a2e9c29e806714b61db42f685e507860ec41108607052218ec33b856d27764f1c74d539d90a64e5c3bd833f1e8a2e9c2fb85f30bda0efc1dc8449008e0b4c10b808b187e042c2718e8aa72f0cfc7a2804d272d214e3bd813719723d145d380670bda0f141df83b905a60b5c10586a11aa6214c405811926524e7409e8105036e4f6461f53298ef24ca29cec7790ef63a8c2f985e51e5214849ce48538eee1dec7528357067e04dc65c87791d463d145d3830d0a7a07d452d876d077e0ee41d8821d1b1a0dfc14983a710a61e5c4808701049e1b4471f82f706764f7e08293bf80c200429b4c3a702a2214c3efc9030fbd4d9e2fb83c507860314080433f8ef60cfa734c2d31cd504de9bd877b0eee3a9452d87791d460efc1dc83b1026e39a417b81350022006400d82d31bbe1a9473593689cd304dc9bd877b1e8a2e9c52d85e5078a0efc1dc83b105ea07b49b38011105200641698e689f5f4efc7d74e698ef21ddc2f985ed1cd24f6a9b3c77b076217941e2813705ea07a40ae86d10ef23a8c7a28ba7061a14f40fa80670eee) (q (ReplayFast.packedGroup 6 0x3ea43fb8fed0dfe1a6448086c712060f843df8e6d00de03c23fbc7770be6179436884fd0a3a3a5a3cdc77718861a843bc8ea702521db41e285f3077e0b0c1838e6b0d9e0f540848bab02b600843cd879f894e182c29c93808f3739641f0938c8e770bdc39d47979f1a133c7ef473b8f2e383a108d3a31cb1032e3bb87791d4e17cc2f283bf0762148417b8e9710161b5c08f8f28815b02b439d80cb07a61dec3bb8211020a19649e283798ef21ddc1df83b900220f9c00e82d30d9d084677385ed0bee02b41dc83c50376073c108880b077e0ec49e282f70d322fac3bc86eb0eee1b1c1f0879f014a0f0c3648e5b07ce085c11a8103043a1dec31285f302ae1a843cd8379105e01b43fb80251a7120be094877918824e7c60f437995722a4c1bc8abc8fef02b41dc85ed078a06ec0e793c502521de41df8d5517ca04240858d1f1a960f8469c860b1d92339c169479b96722c0c0368a7c8f2b0f4c00b842d07d9084616f9329078a0efc2f98157077217b40dd80ad0d421de42f2852104221e546208c350dae20ba3cac2df265217cc2f285210d4202b41dc85ed078a06ec1df815704221e5c39d815d07a61dec3bc87770f2a042c74684e310a619623cbc777273620bc74b47958a7a0bfc0fa81290eda17cc2f6858d06b230fc085874f0c1a182c489891b0f2a1e6c47f87f70e0206a436b8d4d1d0633cc728806d00e6138c6b883e115ad08463bc87770eda2ce45818ba917562e8456983570b1a0c0429787970e9d02b639d80cb0d420f4c3bc87770eda17cc2f685e5078a0f0c1df83b904fe06ec1088011020a296c0ab8d5316062ea45d5858d06b21d3c489879511fe02b44059329060214845d08ad30a5e1c02056c3c5077e0f4c065873b07720f0c13f85f30422004408281570bda06ec52d8d53160607cc3bb8bab0b1a0d640ae86a10eda1d3c48d879b0fee06a42fb83b105ee2b7c34c80210c0e040c3238a7d00de02b252dc73b01960f4c1dc83c304fe084400881050ef21ddc1df83b11e263c841e78cf90be6179416f93290a42088c986938d14b639aa6a9c14707720f0c13f83d301961cec1088011020a17b41e281bb0d4204a43bc87770eda17cc2f2814915be202c994811d0a423a5c74a8c35187e04243068dd9261a33ca56fc3b9078609fc10887790eee17cc2f683bf07620bdc34c86c90d8e4c342718adf1d8533e640582f70d324eac26486c699bb22e43fb4c3f861a4e2261ec3cb1e8130ae34c860698331dec3bc862695bf10b40264ad38ef24e8252dc3d30ef21ddc367885387c21012108c211003a39aa417c11d1e511cee953873a900b201461e8c1902d22f2a402ca5b193a058471d473b8bda179439d85730eee1a6c39ec6390e711cee39e87770d361cea39ec1370bda0ee41e281b90e7a3cec71d8fdb0abe067c774413795be0ccc09b473d8eee310c61e8c190e462b7c09bc32d1ef5032e35085ed078a0ee41d881370372214c19d8cb919ae032c402873d018e20bc61e8c19179605a456f482f87720ec419d8cb919ae30fc569480587720ec419d85ed078a06e4094877b050219fc402882f1c4e1994778819f1e7d20be2f683b9078a06e41d8833b100a1dec140867f02522b7c0b18e750cca067c77848058ef60a0433f81290eee310c6158c3d1832199441740cb87720ec419d8cb919ae02943bb80c901961cf44028c43179630f460c872302d23d1a66bc777039932e62f685e50add20161dc83b106761ddc40281cd187d20160f987770eda391471d8c9d0b1a0d643a785ab06fe058448e81d30f3b1e744024c3f94b62b7e7a3832f1e612b4e71d93cf19390de609487790eee1db42f983c5077e0de40ad806d15be2b845698a7d0c1614e49cc437983e604a414c87790eee1db42f983c5077e008402481570266202c61f84ab00da03bc6ab8d550f860d649818378987f04a43bc87770eda2b7c5708ad30602182c29c937097d71dec3bb865297a318341858ba7a5e21a2a56ec42d00952abe09487791c86183466b4a5b82c6057c65b4853826e019239ec73d17d521461998264905f1c8c7f9473d8eee364c6c3936f1ad104de3bd877707860ec40318137271a196498693610522088209bc3b90bda0f140dd85f70786018c07f800507a604a43bd87790eee17cc2f283b1026e4cd43cf86530e7a1b2434d86990c4a10142b6833d0a4206540988fc1105e182c6f08c4102122ea2417cc1f170604246dc479f87a617dc2f286370922100a39ec6bd07a6191c30341378bda17dc23383b9078a06ec35083d30ef21ddc2f983bf0d9e4e941f7930d085a10ac0ad81370e7a3a340858ba88e7b0f141df85f302b604a43bb876d105e14f4186873d15c21e7c557482f82521ddc3b68b9b16522eac29a830b0f3f18349b8473d82523fbc0858cee826f04a43bc8c4117a22a4c7f78b0282531dec2f683c5077204dc09481bb187d17562168048839b18e439e41298252045c3bb877b1d4a0d642c6813714b61de4751876d0bee17cc2f2882f1d1621445d3853d061a214c35081cd015a4cd43a789130f2a23fc38086d10a423a4c2808505080a3e920e6c1370ef607cc3bb8ea50b1a0d643cf81cd035201cc6a9844b10a22e9c3bc8ea30a7a0c340848ddf10a61a8409481170eda0efc1d885d50e9e082c489879511fe1c0436882f70445) (ReplayFast.packedGroup 6 0x3fac31680210eee1de475383bf0772239447588e710b620743808bab008a33ec185822f04021e7e16e82cd1bc51c063f089051d5e3ea43bb87791d4e1db42f985e5061a14f438181510da2141408b87008c5b04a43bb82a3054a33ec0218ae08397008401e87770ef23a9c094876d1cb2129c29c81cb1756032c7f58f071f5211bc2128877117223a426b868925060a9467d803f15c1135e3bb85f70bca196c23884931cf911be01e87770be617b41ea84d90f85072e0e581170eee1de47538e590a7204a425380210ef61db40fa830d02a21f8c3f288b910b6241c43c8705084a0f54237862d0496134e01e87770ef23a9c2f985ed077e0ee416e84eb1bc61a9c747446f8eee1de4753876d061a396429c80210396045c0fa81510fc622e409484a70fca216c43c8423117623a42fb85e51e0e134c2ee846f1cfa124c32d868489a704a43bb8e59094e00843bc8ea70a72045c0fa830d02a21f9442d8879084a0f543b687e31172241c382803d0be617b426987c283971ddc72c8021007a0f142f283b103da32ec9e48bab09ae3fac78381cb1e45135e3bb93c917563964010877b0ef218b412584d70eee1de4753830d007a04a43b685f30bda0efc1dc82dd1bc60b343cf83d5021a1f0a26bc77727922eac2f283b1078a07b465d8e59004200f47af8f111df2072e0e581f10eee1de475385390252182c253803d0eda17cc2f685e5061a046c74b85250da21c0c48089051206239c45988750bba109426b83d50f8713ac747479b91721f0a281c2a5095603b21bcc1ed039632ea01ec03d0c121a843bb87791d4e1dec3b685030f360de45d5830d0a7a1c14480890311c620ac6b886269057182409487770eda28445704379807a4e141bc4819917223a4508479b807a0de43bb879b270a2eaa3cdc06706f2008401e86090d421ddc3bc8ea702521db40fa830d0a7a1c1448089030f7e1e6c4158ae08f371de41bc803d0a061dec02186268e03149474b40cb8ef2032a1bcc3c50bee17cc1df83b902b6140c38083791cd61104056873b00320b4a39dc777175629841e285f30bda0ee49ef81b71886042c2718e8e86f31ddc3bc8ea7078a0efc2f9815b175614f418686a1007a18243b68705120e22e43f181f50e02045c0a8850311fe245443e8a610bee17b41e183b907aa1cec1bc83e11cda1e6c0dd810318862b8408480231bc633ec98681ce8f3704a4251877714c20f142f683b900ce4f7c0db8c430b16114a1bcc77714c2140c39d83c5077e17cc0ad8bab0e0217b41dc8e8f07e2042c62181b70376020c08283788e770f8c1f28e0a8e03140c3bb87791d4e1a841e283bf0be6056c5d5830d007a18243b6853d0e0a240448188e30e7610ac60c870107fe39f4094849d1cd600f430487770eda0efc1dc82d30416355c14f868a8e031ddc1e283bf0be6056c3808baa8e771ddc1e283bf0be6056c5d585f30bca147c380c7790e021a6437547018eee0efc1d8873a8a071de401e80cb8ef6189201ec7770ef23a9c5308129078a17cc2f683bf077200f40db81bb00c2140c0ad8bab019639643058ec9004a05245708f23010e37d2065c7770ef23a9c1e283bf0be6140c0ad8bab0a7a0c341dc85ed007a06ec03381b700c21a8453081290eda17dc224935b07aa0044421817d020a32ec75080cb0da21a6438086c711fe0f8448a8e6d10fa128c3cbc57d08a5140e1dc85ed078a00f40dd81b700c2057435087770ef23a9c53081290eda17cc2f283bf0042004c008817b108605f40828e4519763a840ab80cb06ea07c42d58bab0da21a64186853d0e021b1c47e84e312420f543fd879f03a2396408d842d0fed00f63bb87791d4e04a42fb85f30a0600f42aec4491cb2182c3cb403d8a061ddc3cd8de3188607cc3bc8ea714c204a42fb85f300421574186853d1032182c3068e5919f610fc01e8043015a2b8403382a5095603c43dd87c11242239c41887e102a220bc008937b1976046c08c8e971c1e4a0410e8e7d1b2602ac1bf8665050920be1df83b9001637dc04c481990321ddc3cd8de3077e0ee411a82d290331ddc3bc8ea70d421574186853d0eda1c1448288e7103200843cd8de302520efc1dc8cfb054608bc10082d28abb140c3bb87791d4e04a45d5855d008a33ec30687968abb1ddc2ae47978eee17cc2f684e30f2e3a3a281c7770a06157672c81290eee1de45648ea68a071ddc3cd8de3188607cc35087791d4e2984094876d078a17dc2f985ed0bca0efc281815b088e2eac056830d0a7a006c4178e6d1cce128c2c593b919f618347f78ec91fbe1c145708149120201f47918903002222cc08285dd1e7a15742b78ea0905f1ddc52d45038eee1de475385030dff0c2c1868cfb008a2eaa281c42d00421a843bb87791d4e04a43b685f30bca1bfc5d5853d105e183467d804315c20a9425589130e021b4428e8e970a06214a52dc3e102163a3a281c1f30b1601bc07887c50f82216c47388bb0fc217742818150922704a425582a50eee07cc48089030f7e03c40378853821639b41f08e8e905f1ddc3bc8ea70dfe2eac29e842d004207cc35081290eda17cc2f28fdf0e0a042c48089071d1e240c45c83e111661f8c73681510946162c08b92f90fef147c74b46ff885a00840f986a10eee1de475381290eda01040228ae119f60a94255860d1fbe)))) (q (q (ReplayFast.packedGroup 6 0x2ae60eb80d691ab243446a48c7918e17fa52dc777101637ac38f8dec92271ca4391803c920b23fc73a87211ce5240619992c491ff1ddc7108e270e3e3892472cd050cc2340243cc26507964a2243ac66b0cca04a2429c5ff25220fe2421cd6b1c96198c724482f993e2b32415c6b90c0d20761b487c090331dd4151860f0d1506ee2fa85e906ca06ea3fdc2b101fd19b6336860d0db9111625f82b90201110e22185f108891fde00981b48fcb12d42c885fa8d131dd434447e3897a03fa3e2c6c50b321d7a3e1c77706361b0438b47c183f606ea3cfc3590e991cee34e93048e03005c9c944d782660c4c0db44d38a8616fc25785fa88df18dc34043c587ae128422c42118bba4edc0ea41cb8ee21614354874e836f151c0ab403d89ae1c040e5805f014a1ddc5308129078a17b41dc803d004203cc0088ae108de07dc15284ab01de310c3dd81b702f6210c0be892102ba391465d8ea10ff60dd42d581d2807b00f41df83b90eee17cc10885ed09d63a3c3bc8ea709a61ddc1e283bf0be6056c5d5803d042217b42758e8f0e0229841dc8ecf021605246218f2727be06da380c2110026006438044d78bda17dc108846709ad157634e873888df084401e87770be617b41df83b909d63a3c087846e89af1ddc26b877b07860ee432c827f046a1ddc3bc8ea702521dec67d86272551135e10887770ef23a9c09485f70be615743bb84d707861dec1dc86590dff339c13f44d78bee4f0c108c21109ae10ec3e144d78196084601e87770ef23a9c09485f70be60efc1dc821109ae3a3c39d860b0c1a396467d8447008a2eac086846e89af00f42f985ed09c9084609487770ef23a9c26b8e590c1600f453085f30bda084400e84e507dd135e0e5877714c20ee41d8842d0dfe007426b801100c60cec72281370edb32e466b44d7807a1ddc1e285f30bda0efc1dc84d7020a055c16b84e509a9135e01e8777078a17cc2f683bf0772056c0db82d709ae2eaa39dc03d1fd61ddc1df83b905ae3dcc1648de28dff1ddc3bc8ea702520f0c1df824d19f6183410843798ef61de496641cf84fe119c32c41cb839e072c1bc86ff086a10ac380c03d0eee0f142f985ed077e0ee416e815b09d6135626a8de28dff0de40e781cb007a1ddc3bc8ea7025217cc2f683c3077e0ee416e82111bc6183467d824d085a011427584d5975604347474379839e1ddc3bc8ea70252396430580cb042300f47f58f590eee0efc1dc879e839f08040e5803d0eee1de47538a6102520f142fb83c3077e0ee40e78ae1020203fc00a83791cb2182c7af821107da023c16b821a86f300f43bb87791d4e04a421684350086084467d860d1fd5073e0e5803d0eee1de47538129078a17cc2f683b9039e00541bc81bb18861354216843509d608447478feb1dea043c306806d1bc633ec1058d5689ab1ddc0e78021025212ac0e583f30ef23a9c3b68e590c1614e4211881910ed0de6010812909560a940fb81cb07e61ddc3bc8ea700ce03c43e287c110b6239c45d88790fc20de472c860b0a72108a1bcc021039600f43bb87791d4e04a43b683c50be617b42f283b1085a10d42758e8f0a6a08447868feb1f26183426a8cfb0bba01145d5873b061a0de40a842118eee1de4753803d0be617b42758e8f077e0ee426941cf8422073a269c6a708df0b5c6f142118eee019c10887c31cb108463bb83c5077e17cc0ad8bab007a1de47538129004a1fdc2378ece839f1ddc1e283bf0be6056c5d58201007a04a42f683b90376310c08581091d1e378c27581cf00da01bc6ab8e6d04160f8467d8c190421073e1ea87770ef23a9c09483bf07623ae43fb80231cb233ec1f08edd039d072e3bb83c50bee17cc1df81cb09a6056c5d586ff0e02339c223470189a61ddc2fb83c3078a072c0808ae10ef23a9c0948e590c16032c7838ec901b63bba269c1cb0eee17dc1e183c502022b843f18c430e0217cc09487791d4e019c1df815b17560f543fb8e59088e134c3bd87e50c4d1fde29e84ab054a07dc305802501e210943e2885b10f11c063bb83c5077e17cc0ad8bab007a17b438044d3807a1ddc2fb85f30036006422084d31f5e39623f1c77714c21fdc7238011012602443f18d568fef1ddc3fb8e590bee0f0c1e281cb02022b84003803d0eee29841e285f30bda17941df83b902b606dc5d593df02fa0094272851f1d423b1474784c11d2d1fde0e587c3807a1ddc1e285f30bda0efc1dc815b1756065c16b8e8f0c5b04346f141cb8eee1de47538129078a17cc2f283b10042072c305860d1cb233ec316804500862eac57081f5061a14f425587c301e21f0447387e102a2045c0f68cbb02361fda3f2c03d0eee0efc1dc8c43021604247478de307c20b7410580a28f871ddc09487791d4e072c3068cfb046a019c09487770ef23a9c0e5860b1cb2183467d804517561bfe01e8777078a17b41df83b903760b7426bcc430212378a0e5c7770ef23a9c0e586ff039618b426b843b0f861ddc40e88e511ce24143bc8ea70eda1f9467d804504962eac29e84d30e092076094876d0d151f961138c188fc71ddc3bd82690cb11f0e01e877702520f142fb85f30bda0f0c25584a315c239b407f8041011a2eac621870182161f0a26bc1cb0c5a04a43bb876d0bee17947838fa909ae1c04344849d091a39f2380c1cb007a) (q (ReplayFast.packedGroup 6 0x8129aad28b04c920f6132883d057d4d4e2168404a6a3103c1ed534d8976152421f534780360fb299ec77f07b54ce611f933585d6088a999c1ab03214cbe16182bca65318ec733531d85124c5611d8220a623064c0fd81ad0bf54c2626884c2a60f0b8c9415303861a216297ec42708054be62158402a5e30a0c131528785064a1a977c01726594bb620483f6a5a74d7413152cda62e049a963c803074d4b1670788faa55310ac20252a79d620fea94ac555098d4a461e88606a5070b1c15e5281881213249964f3d88123cf499651b99c8a1da2892c0f3009540a620c83fa9fe73cf41f74fef85be3fb611382229fd710748144faf846a084a7d4c6f70d5d3e9670785fe9f270fb41f8840909923e361fd8f7ba5c2130a7b9c1491ebf04947acc7d525d53d1e1718ea29e8b1e3441f82bc9e7f075c0674f3d8992130a798c22504420774794c31105ed3c4e19b8f129e4f1a6c31d87409e470b3c11982189e430b2415e4f1d89720402789c339078d3c462d0836d0f813c361448f078462088277cc6af116620da77ac46107e13bc642082bc9ddf0e340f64ee988220fea76ec4fd0a02449276bc4cf23713b3e11482049d930b7c1124ec5844e081275cc469080d3abe449880e9d4f0a3c1104ea5858a39f2751c4d105923a6e9d484c29d2f08941118281044e3a5a74cc28104c53a5e3c382629d2b1a0c33e4e93899e2ea2745c0db0f0a1ec403c4e7d857a39e695e82089cef0cb460c4e75840a098c739c2271cdb0a041104e6b80c2006c1e880109ccf0f4499d4e59865a395e15f8265058609a410d4e518dee392e45f88f50dbd392631d83d32675391e26684c29c8b22dc4944e3f803a0fc2713c6f71c4b13443574e23879e000a56ec3d315b9383e44984c29c17007410d4cb98f022f4694783fa9753130c96a83de96831aa415f47d3857a1f4c0924add80324f7a490c3cf0f1d2456343890da72222ba485c37d2639240e1e78ba885470a8c5e848f786ee4d1a477c77126e123b61e793aa91cf16049e348e18cb632e246cc063265d232e99e8b409193005c56e43c58b060f123cfc7710f3d23163b988e091731dd49e048ad8ef24d4a454c317260d216e3bc931087bf0f2c1ef47058ee61c12381c7730e0506a60f981a88ecf1dbc3b347698ede1da23b2c76f0ec903ae0fb80ea87b30f2c1ec43dd87960f721edc3cb07b51d263b8874887ef0f341fb43fb879a0fea078c1f701e103b60fb80ec8d0b1dd4342468b8eea1a2a0a8c1f502a11d2e3b8874a8e9f1dc43a747478ee21d1a3a6c7710e991a1e3ba86869097216c425483590b620d23fcc85b0ff121de45c88a8909b22e443b48039172200a001c84d0005210642688408fb321343ec47cf909a1f3a3d5c84d0f5514fe456853e8fdb22b43f647d7915a1f5a3e6c8ad0f991ea645687a8910f239c443487f91ce21fa419c8e7106520b6473882c913b240c44e489992062262439c90310e52116481884491472454451487d922a21f2424c9151091228649088a09177236447747eb91b21faa3e5c8d90f951ec647b87b0916b243446547a3921a1e8a459c90b11d922c648588c88bff23142ff45dd91761772457c8b50bb9227e45985dc90af22c42ee4855915e177229fc89f0a7d0e9e42b83a68f2321541d340038f22000a261c3cf0985131e1e784c690530f4441441d183e207420e9c1f103a503be0fb80ee87fb0f341fe41d583e2075240cc4a710311fde0fd87f6903b024440e47c58eee1f126fec77926291fee0ff87fa8fc707fc3f141b783fa06da1f7c01d07dd072e1a981ca8a0707dc2814a118eea28426fdc015275937de1e893329beb152499c4ded83f24d526f0c4b52669377e18b93089b2721d473b410383fe040a07ec1ff01f904060ff810087db0f441f640ff83fe03fa0dac1fb036906ce0fd81b2837307ec0dc41ed83f207b20f4c1f903d11a5e3bd869687d70f441f543f187a20fc26c6c77525050fa61e883e8880b0f4c202440387a6100a0adc1fd02b505560fe815482af07f40ab471b8ef21c6a38cc7790e311c5e3bc87168e2b1de438a47138ef21c4a0f3c1f903cd07ae0fc81ea8ebf1ddc3af444583fe1112380c3d10e01135e0fe84d6902f240c40b4c19858220f41324859874e17749638858917b17fc60c88bc909f213c1d34d87874e216c42c4d778582099c41ed2fd107935d60eb80d09ae3121c2034d6b80be03cc04e4ab9820a075c9b1449580c62ae2247c4950bc6123a6b4d38b27292b363188acc906324844184d65a51e20226abc2df058135567eb84fd1f7132e665c8f04920b18c47e4455d8eee157247fc8ff12261ddc4824d5380264f7a682d28f10710fe694983f8990f14141fe4ac7990e02ac5634cfb8dee1b7a67cc3cd07fa33de36f886d11f3236447c4cb999723f22679c3cd07fa32ee9478820997311c47d04c43879a0fe2403c2090bfe37f44034c419f72157c79d4c3f8ef204a474f860d19ed296e2f685e50ad9202e52d89130eee202c52d87211c0d30d63bd877702523a643908e3490d7235c43548438ef6210a46bc8f711ad3066485880704092fae27f8ad297531cb497784c6967304140eb814495c314145694adf90ea1dec71186631c4d2b5e16f92b095a70f3494a4acd8ec219c2564c50505c637ea55ec77b0ef235dc6ba860b1ad5) (ReplayFast.packedGroup 6 0x17cc2f684e2815b0f9c09483d307720ec43038639067a22c4472822505be08846a187610d4a02b44fb8f74815b0f9c094877b0ef21ddc36480ad1cb6082c502c4630cb127de3b0812907a60f9c303862f065e286c95848e582520f4c1f386070c723f6a352c8b10da21a92458c12907a60f9c30386391fb63f5c09483d307ce181c31783e727060b7c7b78fb9065e0f3c958488fa70a1862352c12907a60f9c30386390c5e0de43bc8fc11fae3f6c37b876114be1bdc3b086dd11f24afa334c3cf27b90f9e6a189f70eee1dec300822505be194c13483e71ede18cc02882831e0a018c73b8f3a87cf350c3bb877b0c0219446b98653025208841dc8463078609fc11a92c3003a0f9c3508ddf044e08944fb83d3280600443198f6f06f20b7c43a877b111e198c4728a05146622c433486151f8119a63bd87770bee179435286a71b2619a47444a058ef61de43bb8a550d4a295a472c2bd140a4ada447c2df111e0af450392b6911f00f43bc85f70bca1a943548e7b1d1a19a624883e1019e101409a86e911c90f9e7e78cbb02523e141bc81290442089434c869b13ee350c3bd87770c02194c134865128061de423180ad0cd2355c6c483b1077e0bdc1e985f70bca357c201840509920f9c24884ed02720cfc0088051098604dc9aa888e93ef1dec3bb86010ca619440948779044235cc23189f7007a36440568d631f9d27de4fb87770ef618043288d7302520de411082251a86194c1348779077e0ec47e78e670d320bdc6c08d89885a0f849dc86ce9b03355c1bc83d3080a357c276813909920f9c0088051098618cc9694d5f87860efc1f79375265927de6b98129044208943bd87770c02194c32887790d4227dc3748ddf080a0f846ac8d8f1ac21a9c6c14d599abe35646c049f78d421ddc3bd86010ca235cc094822505be08846a186531bbe3f5c1bc877b0ef21ddc6c48d8b1b1e27dc6b0865d0da61bdc35385ff1c1e3f7a6c4c379254a1de46af877b13ea36246c0865d07c24afc20288f909da1b7a6afc6a31abd35ce65d8f849abf1aa46af4d638d421a946ef8d629ad3014c7454d598d4a35626abcfe50ec23fa265dc3d50eee1dec30086510bee17b4233865304f609a465d8d570dd208926abc7790de20b7c7b78ea51ea932ee09483d50eee1dec30086510bee17b42338653012a02141e9801119760ee41d8869f1aae041419d876c9aaf0efc1d88d4185ee089265dc3d50ef61ddc30086530ca217dc2f6846704f630661df83b91cd12b7e32e85fe957b0cbc02b8c1892034b2426248e5877e0ec417b47a7917e22d430c4129a8063f243bc877b0252189c1138625081217dca0185e509160f0c1dc8fa119ce239413f87a710ea0a0c78292ad25563b0c06c802f188623863d588708f4f0ee40948ce70786239413f82690c663e843bc877b0c4e089c31284090bee500c2f2848b0eee4e2c6b48ec308c6194431c8fdb0f4e3c14470805b188632ec13147a7a556089406c802f1ede1e9c19792af1aad23960948ce71eaa1dec2fb94030bca122c3bb865911ca09b477384631ad123963bd88e4908709a413d94091dcd04a62fb94030bca122c3bd877707860ee47e494110252194c13f8d791f423f042fb85f31d86111c20c88428253500c7e485f70bca122c1dc83b10c72502c32381291a82093c19e8ade825318e47ed94111dce015ca018fc90c663f0494285f70bca122c3bd87771202210c55e940d0c1604a4a078d8a920317dca0185e509163f2411086391fb618cc94285f3088e010c6b980d300c6240479d540ba81650442fb877b0eee17cc1e183b90cb209fc9fe844704420ee41e1877b0eee196411a827e9ae735cc7ed5411a806502c7e485f70bca122c3bd87770be6006c231865107da18e42238fdb255a35ce78288e1050635ca6bdd391124d35e611a82209ae71ddc6bc8d7b0e3e296c6b9540f8e424a32a06c8750ef61de46c486611b21502e2fb94030bca122c2f9843f1a8635b44214d6f8c724cea6b6cfc11f42103c7c24d43a8063f22683c6390e6d073e3bd87770bee17b41e183b9039d23966a088e51a0d350643a877b1a82198c6a148438ef6210c43a8d6d0cc235baa04c05704c5501e13688bca80b333c6214f41881e3d02a01c77b27a9500618a8718a7ff0aac07f8d5302014ff600e83eca7f70a441548222a7f30e3c0f553f7808a0c740ad53f58dee18529f9c4090c514fc606b80d127df0aac08153ed85023b229f5c4490bc614829e3c281049e4f1a9f4c4fd07f94f9e68282bca7cb08dc9cb822304320c3c1c582f6a7c7102420253e183ba0a2c06b53dd8a023dca9edc145027a4f662a3815aa65f0b7c99753cf85be088a9e6c7b10f094f2614082df1aed4f1e56b8224a78b0ed41dd82d6a7870b8c16053c186c60a9c1e350b589b242d29ddc63b051a19ea9dbc6f70c311b1634d86c50e7d4eb626686b0a757147409f53a98a9a055a9d1c2c304314e869978218a73f04f42a3851ca73b1a0c30b502d882240b29cdc4fd07f54e662588402a72f08dc110531ba6361da29cac4ed080d0b3e1678218a727006494c4f478a023d1a9c4c4c3270b10242768404a703355c11252ef88764bba051c2e32541027e0518005013d4dee23e92fca6e315ec1ef536f802601329b6c3150e2d4d9e23e842f08054d6e1ed8fe39fc6))) (q (ReplayFast.packedGroup 6 0x1bfe3b089028db70f343c745f7992631fc08e8b0c8be71c7c64e45ed89920f722f2c32f256115761718e4a878715540e643bf8da21d9a1dcc06f0fe10ec600a877886f307cc1aa80730fe1073e0e881378f3a1772096c7610db5032e4598a32807b032c7e0837908121dec3bb85f70bda04dc7ed8639039e3f5c1d887390eda0734302869b02ba155432886531f9e3dbc7dc88250dee0f3c43484c70c6622344458fc911ea22cc66a8cfb05be0b8c09686ff117a00f411184670576357c26486ae87633dbc19181371fb618e43bd877707720ec419d83bf0c0a19443298fb90aba18cc7e48cd50dfe00f64128cd504d23ee40e78379081200f414085f70be617b42f283c30772121c2028f050a42016c082825f117a209c233827f11263fca412c1cf06f21024276840518810efe09b8fdb0c721ddc39b9291026e3f6c31c80cb1f820de46b68f851aaa0f4c20e8905077d15761e781371fb618e446088c7251621045028c3f104a3d520e7c1371fb618e42ae8cd71edd04de52b863501963f041bc8409007a0a043bd87771182231c9458811026e19646a1826910863e140e782631eaa107402d82051d863c1411389138026449209bc635118e2104460928b026d22f60658fc106f2118c0308d6d1f0a0f4c20e88bc920b004c76148bda6ee3b0a09bc6350bee17b47b7832f140a119c09b8c191eaa4ad47e7486984d2032c7e08379081200f414083c307722304463928b1022210c13f8f55012a023c7678205120a3b0a412cd571aa91de611a82168dff17dc2f2848b091a18dc9de40cb86f2102406543d990d250221bcc3c3104a0f641dc877b0eee0de4329865108c61bfa1bcc8bd07b220943bd87790c4e089c1bc92850c5e339c7e78f55118e2044476c2cd040d22f641283d90ef61de431286271226296c1058e5a87b30f647e0482587b23f04412844b19ce1dec3bc8627044e1ddc45e862f0ca609a47c2935b1ea922f6412844b187a3e12412c7790ef6189c67382270eee196432882690c5e3e141e588bd1ea90f661ec88ed155e3dbc66b8fcf1f7215747ed8635065e00f4140877b0ef21ddc56b86f109da194c1348261104e209444992af09860afc35486a71c812b5e1e78ad699af1de43bb83b907620c8c19e869d0e6e1bac376855509da0b7c9658fb8955f0f6401e87790bda17941dc83b10c0218e4376821d067a3f6c2b68aae91db1de43bb86990d8e13247dc88ed1edd240648082be99ab1dec9eb4a1b90824ad21ecca1b07b23f6c7c283cb0c7235546ab8f5519aa2194431881110823dbc31c87770bfe30fc19182550e72082434d82c71f9d33563bd877707b6112c3284c3f8ef21ddc15f92b505863f3c61ac69b0d91286e1ec8fdb0eee18e47eb83d10ef6194c328846326763f3c37b8a1b1ede335c2aa8ee7089609a401e828107860ee402b827f003a30fc13186331f924b9c66a888d112a22d44208c3499ab3ee41e783d1098e131462084c9090e0fbc782842d1d163b0a65dd3cf057930fe1dc877b0eee0f647ed86390ca6194423183c304fe00747eb83d126763f3c37b8f6f1042209445a92af186b18641138219265e088a50dc6390ef61ddc329865108c63b9c134803d05020f0c1dc832304fe015c00e825f104220947b788b5255e186415f880b844e4e8a1ecc3b907621c7465d83d9067a202a502c03d05021dec3bb826704c2015c1348a051dcd286631b8606901718d401e82810ef61de43bb8a1b1fae1bdc40587611f9218dc9b0865308c609a477394092516230450c872114b9286e52b8a1a94b71de43bb938d07c21b3a52bc3cf1f71286e31a871d007a0a042f685e5118e20443c98fcf122615b41348843155e3b147aa49138ef61ddc32c83e12749202e3bc8a571c850f6638e803d14b63564557821d10160f644898a1b1ae5244e3bc877712261c7c7208a1b8daa3f5a1ecc71d1ab2296c6b18a1b14a20f6250dc71d14b635646b1891314360f661ec86f71fad2abe61a8aaf122630fa61ac77b0ef21ddc61a89130e3e38f4720860d19a930d63bb8c351ae6183467a872119a535ce3bc87771d3a1c8471b4d638ef23a7c4898e429ab30ee41d8833c9aaf1dec3bb937c9aab1dec3bb85f70bda119c3284d438ef61ddc1e183b90cb24ff41f6801b04fd32ee38e85ed0bca0ee41d8856d19760cf46a14cbb8e3a0ee41d8833d12261ddc65d4d438eee384c72a87211ca532ee70b871f1c2931066aa8fa087b318d401e82811466231c95187931f0a3f3c1ec826904c2295e1978f6e87b31dec3bb8659274a112c26483d8940f35ec34349f79ef60ff2429c40f10a52416113804a91ff1bdc36d48e590de310a458c44b07b521d602c878c8d4b21741ee43e787a6181a1dfc18d277d00f601e88e485ab1e1c132403da80600f47e44137803209ec10d85f30bda0efc1dc82d709c64e92094c037020502b69b58856807b500c48280ad07ce00f47eb938305be3dbc7c2832f07964ac201ec3b9015a500c1df86d10ec21a947e7812905aa08941df83b105ee00f438e83b907620cf43bc85f70be617b42f284e10ada356443a88ff09222ae409b41298ec21b44056812928060efc1d8822505ee339c38e83b907620cf42fb85f30bda179411082350892100c2028491027604e42b69363026f04dc6208e3a8d4b1de41f387770d8e) (q (ReplayFast.packedGroup 6 0x7e454e82a5192d52ce0fc81fb1932058460a4c1783f207ec60b4cb383f207ec0fe8aef02c22c32281c19f0a0530e661c815f196552c60af858d196952be0fc81fb03fa2c640af8afa904b1dcc186853d104a1c0a963c11905fe4b1c0ea54ad83f207ec3948721117952ae0fc81fb0e3e305e60b8c9aa95313f498454a78806101c20484ed285d3b5e2688ed6a94b09b41025411a9165042a51c1f303ee07c453f8041177152862dc851ea93f0f3420792a680eb07cc0fb805700e91f9e18c854d02b519be14186330cdd09460f981f703e20954128816d0fce02ca7bbcf77058e3d82a4ec1790b2a06e2a4dc13b0b8207a2a4cc52d0b5a17729b7c0ff26de0402a4bc097270552561588102a9270164001549189ba137c1a1548f80ba000aa46c2f52685522e20284af080d52261b182d2a90f0dac153827ea90b1a7431c8740a90718e434d87510e7d520600b83ea9e7709eca2384630caa3cec32b547fa5d61f2c957811502c60afa9afc007000a4d7aa3ec4cd1f5151ee31985fe9deb006c77a547988524cb2a3bc4cf09890fbe1e883eea8eb09b4960820925331f2c4064def80264a62613c3cb184d230e1e788c29abf15542f785e71f6a15bca2d8def1abd51ce21586289bdf006c02881fb03fe37baa36c2370c51357e0ff81f903f601446af8099000e00640c883231ed63d4ca368f809abf09a413d8f6b1ea6357c7c05471800e026a3c1c783111951be1408acc9abf133c1628d5ea8db0b142678900a8d714049654ca583f207f4589811d19491bfe31886fea8d30b1c6ac546783f207f408282f502795196113862aa8c7016c78054619cf20afaa2fc2c5057d517638386c8a8b7015c77254598b6e0e0c0e94d75879635d2a2bc3590e955156383862aa8a71e2c1605451821604246ac4ebf883a103c75f53dd89664f72a27c317061e088aa26c60106c60d9c32b544b89b2512620e86f707ba50ac30c5447803209ec10d544580c6075c55c8105288706442ca87c0a88310d4201543f8c4e0c6c35b82d6a87b011c02684bd0ff54f2e18782188d130a9425586888a4f0c3429e8151279603ba291c5270bc2148aa1dc0a906fe0752a1cc55f098950de2a48541080950d637986ed0a1e1c6aa19c5df0bd6124213bc27904e60d02138c27104ee0d02a18c4cd285f130c96ad2d507b950b623f8485274a0d0c21484048f8b0d9c3e2542b90c623429d2c3d307fe4e949fe859707dd50a69aa93990d2d509e20184070a861122a12d36b1029508e1568ee726aa100aa10d3550d2e12fc025541f8f4200baa0ec2ef0449506e27f84c2a8331f3c4325417846a00549cb821907625056111838b061e00f2a09c313044550462248404a81f480c23891f2a81b083c110540b9f5e0c3c6ab5403846e4fde18a8222a7bb0aac06280fea783153c2a583eea77b22842b153b98b720d0c2a1854107dd4e9626985bf07de15041a153a38806101c7f2c5b91fc94e3e25c8102a71b17049fc538b815a1d2a9c1c59f0f814e062cd87c0a6fb086c18b8216a6eb10741ed536181b600ba9aac4bb0d2d4d1e00a8235264d4d0e1478224a67f47dc20891eca65f165c1a15327842e0d8c10c5311846e088a973c4ad09213ebe00a8faea5a700fc0ad52c38dda1bcc2a2871aa56f1eac43247b3805e1e843d952ab863a04f2952c14900614a1637b8ec50c3144962a893f69fe7103c1ee4fef8fb204927f4c24104413f962a187e49fc7500437286069fbf16442334fdb871a04ec7ebc5c103d93f3e1c685c3091e12440f684af027610127e4c2af06ba0d027e0c4d907b93ee611b862a9f4307fc0fe8015046a011a7aacf5507bd3e1644a84c29eeb112c1ef4f6f80b6000a7aad2d509893cee00e83670c921f141f84f138ca619541b3859d0ebd3c1677384b10d2e122c24782b90b86033a773c4b10cea0ab434b4ec590de2342761c6570ca63a7e25b86969d3b17f43c047d98fb221c22f2c6350bc91ebe03c802f0f461eba746c3890b7a062c0f44e8ba6da1b949824e898dce4db273dc5450e3139de31d933a90b70c7c42d4e6986e60bec9984e5b8b1a4dac979874d066606a272ac12f02ad035606a80d30b8204ec1c6806303d1394e2a9832102b5392e15c81029c87150c2a881409c83154c0ab46418c82181a71ec0130f81387628d84069c2b154c38d4e0f88c64d1a6efc68d0cf1364e050809b056204026c8c68d0ca908fe11f8d8f85da088a01ec03d2781362e01e93109b1300f478947e5807a1f92269c03d09a522a601e93268bf700f445443c7807a4cfa1a1c03d0bf50d0601e83c685b70d041d4834285b30b6c1d982d89b030d9416b4d758efe0f726b9c01b013922f645e8cb49adb37445ac810b17f135ae7428ddb021a2e8a60bc161182d358e44988f09abf082475784c49ab34e3c1ee4d57846a088a6aac3cb0f1d350e2db8383268533d61c1876899cf16dc1c1885899af0b243bd4cd59782046457c4c9d976a046c5764c93a6321da2620cc231946057c70e4c3f975e31940b18c58987703cc0244c1985024e0256bc8b511ea18647f786de955f007410b4a5b8666099a52bc79304c92816028878c920b018c6ba49038796231a45ece3902be30ea434c32f1aed210e0098d6a904b4c8444f47f1899a0f723bdd2bf0ef34abc15e47779fc60f723b6c05b016d) (ReplayFast.packedGroup 6 0x7e45e181ff151e02ac61480a917d23ce440281a7034a304432d867519ea281c61b41a783f603b460883331e7106860fd80ed182222f40fc8f390342069a0e4c1f903f63ce445e80ed034230420d3c1fb01da30441a68771034a07e45e1837503fa2bec79c85f5077a07bc3a689111236247498c8d87061a0c1461c8bf7100a16dc3b388b70da214dca5c8716834b07ec0768c1103f22f0c1ba81fd15f607fc547899b1e7217d40f785d90b9e12942558c41186e193431f8649117a2f8c0d2874d123a361c18482ff061a2f3c6028c390c3e3f8a0d2cf3903f207ec0d0c721100903b679c81a1034a069c19480ec834f07fc0fc8f390342057c55381fb0eea1dc461b8cb50c92192c651809f00de3aaa0d2c1ff03f23ce40d0815f154e0a9461b81fb053a30fc32588bd039a17cc1968f7881db07e479c81a102be0d2ca5781ef03f60edc2f780ed0b8e173429b853d0a7632ac61c8ca1298620146c394c10e3a52b435f875e81db07e479c81a102be52bc0fd80ed05fe0c341828c89187231f440281a3117a52c40e694ad0f3e246c4889319034a16bc65786e715a21d8c61b41a583fe07e479c81a102be2a9c0f788b709561d9c61b86d115a1068e2fa83b70bde1f0c36094850ebd03b60ff81f91e7206840af8aa7069652bc0f787911b0e4cc41d3882d10fe4e4448e94bf034a3fdc07681a31e7206840af81f9069617140d38687186e07240ff81f91e7206840af8aa7069652bc0fd864b0c9230fc651806d04de514422c41a7814a07e479c81a102be179c2fc865b08e6124465340ed83de06841a59331034a361c48e87910f3207fc0fc8f3902be2a9c0fd81a701da1714036806f187e310432781c9917a17cc3a641a583fe07e479c81a102be2a9c1a581fb094a12ac6208c370c92193445e8c3f00da396a0d0cf3903fe07e40f781fb0bf20f040fe8c9516ea2b2c0d08e13034a334c61c87730a7a20141c181c91c6a23bc30486970cb634b47108ee71ace0a5c054879110660a12696c1ef1e7207e464a81ff159607f45ba8cd318721dcc29e81a5034207ec4028383039238d42db8e13093e02ac0d3829d1a5a192c45e858d116e246c3a741a78f2221643cc81a701d938e62c6874e91df1dcc47787051c7224243258d87053a34b2669c1a51c2606840ff8acb03fa2dd479c85f5077a07bca628e8b1d661c6c3048ba71c6a22b430e8cd3009e008c7664e8b9e7253140d28e13034207fc56581fd16ea07e464a81ef03f620143b78e8b1c6a0a940e48d870b9a14dc48e8e2b0e9e1afc71c4e8b83f207ec79c8a172906536c40241a583fa2dd41868305187236ac0d286c3021638aa0d2c1fd16ea0c3461c82ff18fe0c24669839f142e17d41de83b70bde22b47458e350ebe069445e4e138d4253a2281c675092106962c6877103fe2b2c0fe8b7503f2325479c85f5077a07bc0fd8503095630e438d94c50c12284447488eb27221e6c0d28cd310b6384c402853b0b6e22baa74c1fd16ea53a40848daaa9d30ef41db82d68343068479c54e78e9e12940564ba7854a12ac5d354e583f607fc5478c111e720a741528be10c9630da35cc1fd03f62bec35c86bb29c730bc0868bf6a9c31924a55490d895624345084457894a01bc42b887d08ad537e0fc8f3919623b4c0b08cb30d7e53660858c909da73ce46588cb329061a840fc81fb100a3b4c35f86c1181e04345f64ed383f207ec5db83830b5607fc5428cb30bea0ef40fe8c17295615fc3a3891112324c649c887670ed21b4432d87190c122844609861f0c3a53645e64cb1a9061a8479c85f5077a07fc0fc81fb03fa058c0b48a7f15c6201439485a906ee32c45e4834d0e92244448c931927221d9c3b486d10cb61c643048a11178a187c30e94d9175932c60fc81fd03f62b8c35f86c1177e04345d94c3783f207ec61b815f19612b460fc81fb1e7220142fa83bd0e3252bc0ff81fd0d1a187c30e804f29ba3b4c011802915a153760fc81fb179e057c62854dba9ae536a0d2c023061203c40d28d86a9b717d41de871903fe2b2c0fe8b750d1a187c30e8cd329b3013c0118ed39da63b443b08ecaa9af17e41e086990e0e286434b4e378c6e30aa61ccf39187238da45ecf3903f207ec45e54d586ee1d9a6d3c5f5077a0edc2f7810b02120b5c2728da69bd7057c5fb4c3983f207ec61c4c7f9e7207e40fd8deb18fe05845fe4ad78dee2b5aa69c6370d1a19eaa66c1ff03f25332a68c2a50d0d533e31e8606a99b00340684915854a12ac48a53038a7a4c0aa65c7610dc13ce60fc81fb032a3ce29a7c7070c4d32de186853d269d17ce2f987230e4232da2f9c5f3192953269b5874ca98f4a4c1fb54bda70e52f267ac5b719e907260e484ab054a068e0d1885883930a940e44503854a0c341ac94c7039307240e383a70f36140aa63c3590b1a12ac152853d061a21642ee81c5270e140aa62c1f9192a07ec1c18804a97f1e6ca5f54c38bea07e4184830518a231f4361885aa98317d41de81f9125624743b386d10e2e1a8435f94c09fef0c241508023074e1e6ca5e476383f207ec0af880503fe2a9c255834b0bea0ef40f787c30e324db4a588cb5039a18243508ff70e96246448d9391116e1d8c34454c18e9632d2a5fc025095252f60cf80f0a97713fc26354b98d8630ba44fc89f296f227428554b583fe))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0d3885b0e3622b4646860902ca325c29d8775142223a40d288b6834f068c0708f3901da05840fc8163193216040fd85f907821a84a6f8805182e16a4a5583590e9e244498c81a7072a52d43b4861f0cb61a5a0d3c6a101da3ce4070816302c207e464c94df182e0d642c0874f12324e44488931903f62014a5585a9034607fc54e85f5077a069c1c987670da21c64304861f02ca1a2c64b41a78d4203b479c80e102c605840fc8c9929be305c1ac85810e9e24740fd88050ede068c0f78d87034e0df463f41a78ede07e40f78d870702087463441a381c23ce4076816103f2058c64c81fd161a311c0d1810b19221b0c0848c7283473ce407080ed02c607f40fc8161161a07fc54e8023054232644d685f5077a07ec38b871b02ca068c078806d00de30fc647864f0c8e181c60b86e50dc61a742f985f702863caa0d1c1f903fe2a741de85f50e36059430481fd161a008c15085ef0f7e1e6c43988e902161a2c6488c970c3a323429d937282cb12ac2548c970c3a3232076c0e11e7217d41de81ff03f6068c76981650e3603b40d38cb3150a07140e184ab0952304c30e8c08838707fc0fd8a85179a008c15081c301dd07160ff81fb150a2f3401182a1061207e45db83bd0bea1c6c30481ef076e02940df80ab038a30340e48c130eea28445d388eb1c1a08bc10082cb05ba2fb20e4c5e703fe17e40fe861d0d1a013c2498ebd038f146c20241c383fe07ec5428bcd00460a840fc8bb70b560ef42fa871b0c1207bc2f781fd0f7e1e6c9c3887311d21a2c609861d009e3024754853b084a17741ea857b09d6303a0d3c3bd0bea0384769871b0c1205943688f3903fe07e40fd81fd02d229fc57181a7175a0c24150802303862f1430e868d009e2ee476581c7103608b20e3c1fb03fe07e453f84a903fa2b8c29d85e70bf21e6c42680ef084602941f9847109262ef20e1c1f903f63ce4070816903fe29fc50888df2632201439494d481db3ce407081a3077a17d4769871b0c1203b442d81c303fe07e40f781fb19662a144c78bb7182630240b385ab0eea12ac508853b004a23a442688b7084a15f42bd92dc83870ef42fa80e11da61c6c3048f3903fe07e40f781fb03fa05ac0b48a7f13162b8c5e28bb90eea12ac508853b004a23a49c8884d084a000c43281a7115e15f49b841a781c23ce40fc81fb034b16a440241a383f207eca598169178d059607085f5077a3b4c38b40ed81c217d41de81fb01da305476988ac81db038479c85f5077a07e40fd8169178e32c445640e19e7217d41de81ff03f603b44cd8c11151e059415082a5179e30dc0708c39115a187ca6b871881c303b40b28f3903f630440ff8a8f054a30dc07082a1179e0a5c5f4839f03f22f0c0fe8afb0a7a068c0a881190385068e076816529ca22f40fd81ff151e0a745f08f3918220a9461b864d184616241cd87dd26d607243a641a1837e071c072d3b502a103860fd81ff151e0a845e7829717d20a745f081fd15f60ef42fc83c10042009407280e1183a1884126869704f60a3c76a416583f207ec0768bc303fa2bec0ff8a8f1822266c79c83bd076e06840b281bf04de0e641a4834717c22fdc32281a3187214f40d2815100462f3c10582dd0d72181a0d2c1fb01da06840b281f9178607fc54780a917d23044137834717ee068c61c8f3906922f843258c37100a069c0e381a506ea1f6c3f0931927220754345860d29b909be0fc81fb1e7203b40d08165178620143b781a7038e06fc608837503fa2bec2fa83bd03de09bc1928c390696213c9d393190fbe1d9c0a886d10a6e1c5c35f8c2e864b14f4186936884df069c0fd80ed03f22f0c0ff8a8f02ca02a45f48f39038e0684608837503fa2bec0f78023004a2f3c60e83bf18721dcc186884f263220140eac1fb0ece1b540e1c21d180905960fd80ed18223ce40fc8bc302ca26640e188050e4e1e3a0e1c1fb01da304479c832503fa07ec0768afb034207fc54781c300462f3c0128c1d077e30e4186877318223ce40fc8bc302ca26643c6837503de0e9c42793a710064c64990852703f603b460881f917860dd40fe8afb1e720ef40f783af100a52142db81d5258e045c137452783fa07ec0768afb179e30741df8c39061a14f44688c1103f22f0c1ba89991e720edc2f7875f0d421c1440285b70ed22b7c30b43bf83fa07ec0768afb0bea216c36086bf29c5070e0d081a503f603b460881f917860dd40ff8a8f0bea0ef40f780ef0f36070c1df8c390e2e0d2c3e1948317ee3ad41a383a6877f07ec0ff80ed151e06940fc8bc303fa2bec1de83af0a4e045c08c826f85ee30120e1c1fb03fe03b454781a501de1eec98c879b182207e45e1837503fa2bec79c86d104de30e429381c30ece2012137c1a103f603b460881f917860dd40f7834b077e0e9c1a3826e877f07ec79c81f90ede20121a5c1fd03f603b457d830504df068c5fb41a1834a07ec0768c111e7207e45e1816506ea07fc54788bd034217142c48585188230bc0d38805039a09bc2e680ef0f760d2c98c83be8b9b07f40fd8afb03fe2a3c4cc8025183a4cf4239c3e11f310d2e0d381fb01da304445e834d0ee207e45e1837503fa2bec2fa83bd03de1ef43cd936b074e1d2418686a10e2e30e2137c1f903f603b45e181ff151e179c2fc80a5015630a424880ed03f6) (q (ReplayFast.packedGroup 6 0x17362c694568aef18ec33c4575862639522acc6371bbd155e34e86f28a4f16343cf4493863e22b2239c38d293511661b4949688af3e84a0b43bf8a9e216a1d3c3211c290e7e1e893c0873715147444395897e392a1c9c3211c810dee2cd881c86971334192d39b09fa3dea172c41d07b90b2e25980fe85431a34313429785a20852137c4af07d90756003932c839315dc2ef8574838b14141fd41c385ea08920e0c5390c161c0a0d3c367063606963af85e90e35068e2a588ac83430d84398875e82d7006413d821682cb0eec1da82d281db4ddc07f40e9870214c408e86d902a20ba49e987da81c31cd419e402383f207ec79c880501da3ce4070802302c607e40fe81fb02d22b8c186853d03fe29fc3b981ef0e5216a41bb80e9179215fc1a6874d1236247445b8d87094a12ac14e8bbb178a193461f40e980460ddc07085a90e5203b479c816303f207f40fd816915c60c340ff8a7f0ee617d40f785f901d215f42bd8bbb177e19243278bc5187e0a941a48ba71b0e1824305892b17721da43b383e10cc21b4c21f8bbd07fe2f02074cf3901c2008c0b1816902ca0ddc2d4872901da07e40fe81fb15c614f40b5877303de03a45dc885526321da43b386d10da62f040fc81fb131617d42f3851d07fe2ef4333878e82cb07ec0ff81f914fe12942558bbb0c922f12074c02306ee03842d4872901da3ce40b181f903fa07ec0b48ae3061a14f40ff8a7f0ee60ef40f783af004a12a442a85dd26324a6c3b381510da21b5408b82f71769008e076877301c23ce40ff81f903de07ec659853d034e1a8407481610b022a7440285a90046009425481a502ca22dc1cd829d12361d3c61f864b182d008e07081f903f63ce40748161100a16a40ff8a9d0b0203b4659853d0ee607bc22b80e11e7203a40b081f903f6069c4d688050b5216040768cb30a7a1dcc647802302ca18fc0848c730216181c35e8c9082cb07e40ff8a9d03de325ca5a84ab0345008e0fc8c8f191a07fc54e853d0ee617d42fc80210046311c0b2844907c25362074c1a729063ce40708cb303fe07e40fd8a85131e2edc0b381a1004a3024074857d0af61564605933d08e6303a074c0e11e7207e40fd8bb703fe2a1465981a102ce263c3c680250046069c40283830b561a84076830d0a7a1dcc0f780e90382241c48488b71b0e12942558c0b182619343248be283832344186853d0ee607bc382861715be2452074c1fb03fe2a1479c80e1196606840118bcd03f22edc40283830b5603b429e877303de0a9414e829701d2304c5eb8be710aa22dc32593d31236305c46281d4834307e40fd8f39034e20140708bb70b5607fc54286a101da32cc186853d0ee607bc0e081c3182606841cd829d17ae19343258c0b29ce305a0d0c1fb03de32cc0ff8a8503f22edc2d581c318260e0c0d084a5038a538460541c3854a12ac0d041c19e72069ca4180e10ab23f620d3c0ed1e720384659830d0a7a1dcc0ff81ef03f6070c2d58161150a069c60982a5095607245eb81c1034215fc2be8c170c9e302a0e0c1fb01c23ce40e1816103922f5c0ff8a85034e304c25585ab01da32cc29e87730bea07bc2fc8021004a30240e08c170c9e302c2be890d115e182443f844907aa11420e0c0e11e72070c0b081fb196607fc5428023179a00840e48bd7034e304c25582a50b5603b4186853d0ee60ef40f783c10afe24342ee81c10c12361c126835304162fb20e4c1fb01c23ce40e1816102ce32cc0e4857d0af6155c60782a11e7203840e481c302c207ec2be8c0b0af6303c0ff8a85034e304c25582a5131e059c0768cb3061a14f40fc826f037e05443f09391100a1a1c32e878e854307ec605898f03fe2a140128c09267a0f847c4426f83fe07ec54284ab054a17d42f780ef0f3623a4508860b09d60f8460441c983fe07ec0708f390386058454281a7182612ac152898f0b56059c0768cb3061a14f43b981ef0392245442a88b7179a4f4c0e083a7069e07545f3865f0f1d07560fd80e11e7205844c7816701da32cc186821d0f1a31fc41f8119057e0b920e0c0ed1e720384659853d03fe07ec0e18161150a069c60984ab0ee616ac0f7830d03922f341bf837b17ce087463f41a783f6038479c81c302c216ac0768cb30a7a1dcc0fc81ef03aa07045e681a70bba22bc45b938710fe246c1928bd70596302c32482a104de305a192c1d503f60ef41db864b182e23149a08bec859707fc0fd8a850bea17e414e807101e21164010802507aa30243108448854307540fd864d0c922f8c3a68c16834f038479c81c302c207ec0ff8a8501da32cc186877303f21294605864d17ae0a744028383034e07120e0cf3901c205840ea81ff03f62a142d580ed19660c3429e877303f207bc0e484a51816192460b81c104df1c7c40241c182c207ec0ff8a8503de32cc2d581d5039212946058649182e19345f18023054207143a681c1122e1f7c0a841d583f615fc2be8c170c92302a0e4c023054206860d085dd270e03ba0e2c1ff03f62a140f785cf094a302c326864917c6305c6c3891d0e99070e79c80e103f207ec5db8da71965069e1db85ef0e3a1d7ca55416583f207fc54e81ef0c1218840b241a5804a12a40d1d4bd0bb905964868c9681db038479c85f5077a07fc0fc81ef03f607f407681610b02058c54e8b0d1932) (ReplayFast.packedGroup 6 0x70ca8f8e1d0b864fe23e1c8c1118e4a2c42087c2a9c70864a7182229163102445855278dea1b22a92c1052311548e16491c4aa4320dc4598fa8aa3f3874a8a80cd0385547613487769c47133c1728e2310c9546e1e5947aaa330bac60b4c1385920f2c6094e1587963852a8ac2f50a3654540e3551786460b02a8ac223224a050aa89c4cf29c1544645a8616aa1f0d7c0d9550d8c6635526c5c45d1b15542e3199258aa130f2c4165507902221045df55058292044aa81c41d2549526615f92c7106e089ca4c5501890a11fc1a154ff8a2a53f62428406a9db0f2ca7654fb8a2a53e62418406a9ef157c46154f58c664a22a79c057210953c602b9092a9df03cc04d54ed80065382a75c32f05814cc66b88487051e4d0c75394e926620352a74cd71090e0a3c9a18ea701aa010c201417182e2047c16054e78fd605c2749c41d1b6130de74983df10ca1f3c4208c36a58b140417192c519f5539644988fa8abb1bdc280855c979b2f3481954e385be0b0c3bd54e1912a21946b354df90c6224c6b354dd9f3e0de2a6dc4cf117953660058d71051e4d0c243847301ad4a26944832d25964f1c94b44318862535e2878404a9ab44c40829174a2d70c5438d516780ba4a4a894d16b020a44a2891d123020a459aa68d127020a45a2a62c87f115d4e269c488c6a9871dd43b98614a983057408b8106a97f103c352c4cf0d4952f6267879ea97313343cf54b5a32204148a652cb80ba4b2aa59c20904aa0afaa58c40f1c414a4e1e692931c413d061e68f40a95f015c02e9082a95b136496e4cf799ee0712a55c05704da4a72a4dc5c303d1526695d9376a92f1024026547f8b3e06d2a2bc26d26ad5146266941a9cab0f3472a52e19c424b84a0d5417a5820afca02c7c7106d4f4e02387e300993de602c8f78a79721dc48d52bda57a0afa9e4c4d1283523ae70688ea9fe713347f953c180aa1e329dcc0b50f6e23029dac7ed107d4ec641f82be987f0b2461f53a7879a016c3c6538990224dde1628206a6e701643c7537180b61e3a9b4c28103854d0602e8f7890eb0f3443a533d858a2eda99bc22506220882998c2b525314b369668838a6070f34a4952d588d2396a965c32d04c94b261208f98a58f088c9e48220a56f016c3cd5037881e40da955d28f27354a66110910d844a0c441264ff78092011c204822726b53e9617193b09f330bd4111483385ea20ca7c4d29902253dee16481129ef3000ca3f8f39912a1312795c229253d3ca62088fc09e3b104476ac4cd199d3b4e2088ecb899e333a75ec54702a9310e2088c429d6b3ac472d4eb38bbe17ac2454eab859a1364089941907bd3aa670980469d3b0aac1a04e8b899e08a4744c149083a0b9495b80309cd3106411492a49cb713fc1fe487380ba21ca3edc00700160b343ed478389fe1e0ca0d477f8efe0b9272cc38f03d139563c4941a9c9713443cf4e41899e38d62078ccf87ba333c710c4ff07f53856a4788c69c27054c0ab8551009537ae2a084e29bbf177c2f4851e9b57026404e859f2691369e1a093370bea147a6c5c4650685359e9c483dc9a87026478e80a09a5b0c6c38d4ce78c6a441a669c1fb03fe02625e7c40f179d32561b28363192a0ed41b283630202026265dc7a9101d32dea0d841125a91eee0f887ba996b18d45194cb3881e32c61e586a4995f4b242614cab88223562653c633118d328e9d78cfa994310443cd4c9985e2325e1468224992b028425c809899130e141a04c87844a3ca41104c39870a30e263ec3a9076a0ecc17b824d04452ece6438c891766058c63e4c8982d237aa643cbed1b56058463944338866101263fc35f269131a62f59433284d31063199100987f0cb415f4c3b85d64aac1114c39870e089261bc2bd185304740894c1d8bbe17842754c17847a088a473c49b11cd30566cf8c7102362d2a609c78b057d30166028c7b02322d52606d0f90dee43d2605c31302ad301608f811d16152fa604d836901392f8e1c781ec97c311f4347867e97af06ac1a04779840e1de4406427da8b21e74484427584fa09d41a04bcf8822405a5e6c15302922d4a5e4c865178720444208bb4977f0b1c5da4bb9a5764a8c459820707ba18443574bb7901e20fc5dac207044e32ea5d3c24100991b763b086dc95bf10441ee4ad189fa1e7a565c431142314442024a07901e081a4ccc4d9099e44324c7c7ab11a524560a38030921b103c1ee8ccf2735242ea0283dc91ef104446fc3dd199e0fea45ec3cb0bfe218c46f88bc91df103c1a548df89da1e7a462d2bb106e4ad245ed3e307b913a621a840489cf13a42f484e6915b0b1c10348738cbe231a42dc4ff293d20ce2768556905b0174196878b2569209619692b4903b0cc42af92ca900b0cc42af89008fc313fca478f848fb704549ab819d04d202823e1c05d1cb11efe0fa93028f771dbc673479f879e3e923cdc3cb26791e5e3b7890a8f231dd4486476383ea32da128c05d04a11d261c282f68e6b07c46a143798b160de2393c0611b150a8e3b982a285fb16a447b40e985fa03a2361c1f510491af624d94988d730d1c734468787a24ee2333c3cb0f0909be256826e81c30d74070465f879a000a32ec3112795193e0298e9c8c7f18ec985460d802630ea2fbc4990f2d17ce1e68c86834f1b040d341a3863e068a2ecc4ab29a1))) (q (ReplayFast.packedGroup 6 0x139c36884cf23ae001c92882c91d120b7c11182d9046e48fa8e1c4cf23ae0b1461b82bf120220fc41b855b0f9a218c95d8113022a0f747cf8209209f05342508378979b001c8e2880b268e413a16cc11723860b6411f82411799494692891c51f5a5052744c4cf05923a8c7448f2109f620fc41b87cd10c622cc08a811307ba1abc2c584a10d851cae3b787710e5549b62048e2090e75484904832d2ad60174a90800f0796133c4398633182649b4938865f1c6e2254939958d89fa130aab5d52123ae491aa9ad36b0e9d54be34c87070d8d51ae171946aaa5b17ac34b485180ba2142a94c62f0c0d548602e95038c6a3552a7bc63529ed538e31a9246a9b3157c92354b58ea21942a53d1d30c624732a4cc63924114fce319863524d9475e8eb8c1927e5514e15a8100a7e7536c93dc633240549e634c87070dd5475e60c91d6a3cb121c6b8828f29d2100c2a18be10891475e1e594a72a26121c7b790da9ee31a343144c199ee247948eb82c517864cf460c83cb24f2542c463527990c60b1460c952f0c6e1a3492e82e31d4a0af413488370caa4aec225937707b6089c9f951d5858a47528f2cc1924ae3dc41628bc311e60f2c46382c5183254bc92e957d23ba567492d51dd89b23ea28ebcc191ee20b145e183cb118e52d4abe805d2b3a47928eac05d065a52627b8d1d7022e3064a978f7127ca47227b8d1d7183254bc1e58f7123b6475417185e523ba56748ec82c909b2478ea908f209ee3478c00391d7183249e47b8952ca4f33064a8551e39832475c92b8c19000e4d1c7b8957d1c92414cac6925a9ee3001c9a38117020e057460c83cb1ee2231c11387ab2a05475e8f18c1928a649e4aca91d6a4f3514c8f18c19001e54a4317927b0c0e1a6c003805d065a538c6099278a8a7478c0ae94d9183255fc6aa957d1c924796196956aa3c73064a5a51e1a2aa04148cc50d59eea195a0b4c50105c64bac44887d5255e049c0b493c2a1a70f2ca2950d18eb61b3a60cd5352a5e3064ab684cf0796434c17185010986225444988411ede4f0c15e832f21a24354a8d91e4a1ab55b417185011d460f2c26784c3112a3dbc42082bd27860cbc86888932b3a546c8f050d1a1a239dcacf90d49cef003c73b50d1ab3e4342869d56d21a6565c8f150d3aada0f2cacf90d32a25568eace926eab43474cace91ceaa8f18c4aa3559fa662547e346951eab3b003c6b7559ba55e18cc95f4c19983254d4ab69599a39a565e31994da983354d4acb956d099e003c02e832d182618dc8e786070d36474c31a943911263062acbd56d29a156561e594f4ab271334a8394e0ab171d4439b486980ae21a2abdc7510d99538e31994e2aa7318cc9355535aa72536ca978201001e562ca898d6f1082564c1718f212af654d482c5593800e4d1ca9a905aaa771334a245539a9b6529ca8983cb2a7221043c9800700ba0cb416082bf05be0b0c112821b050209a412f55398c6654eca9c9558ab23052409253e5800e4f92ac7c56f0045559e11b8216aa830b145e1552faa825554abe95412a5e553c8e4553d8d3254f2a97d541001e54bc31786070d3a55f2a97d5412ace555492f832f0796003c00393472a5a414c405841d2a5e136402b925b214e38dc0b59259044e546c3d492a4ab1b13644055541aace003ca6d862f0c0e1a74ac5956d2a8218c48e9558b800e4d1ca9a95898c6a4172ac3c2c5057a2104a8950d1858a0b24868558580ae41caa9ac4cf000e052440595352b0a0b0c08987c90f9a1f1c3d1883f11160af426182df09da088c20282272a655616a238219046e560e02b90a8a87f001c346943eab0350140895535899e0f2c00381492b024bac11387cb2a6a0862ac0d2eb10464b3c3d084c3270a4a9293dc6350c6649eaabfc05921f955f631a925ea78f1e4c9e3557b800e4d1c8e74c19907e209c1968c188ccf0cc42af805d02e30f2c33392eb11221fa49578170aaf3325416b55778506099aabac4cd29c1359e2668d66aae70a041125571865e514aab3d5652acd55be26c925aaadb0b145e19512aad7304c92d556985be1bcaab3d14d2aaa455c31a94daaacb041470e480585922012ab1c63522ad5586420955f865e0afaaaec86305c9556e8ab863122a155663199150aaaf0b248a953c7a78e099aaaac00f0e75554e2a584e29f133e241034a5b80ba296aaa8c2f5020d54f6383953d0d921664271554f858a0f2caa6cbc3118d552e234946eaa93157c19894e780b206fca7392eaaa8f4afc47c94caa1a73dbc8695419899a4b12405c80b28320b92a1fd415046e0edca1f82189017001c4055545a2a204148ca5531a29e04148c94caf8a0232bc9e153479f424d1a744c4cf2a61202e0a48e891016044aaa0c3cb239a529c2439541219d550e34c953caa833dbca89553f8f3a24aaa53c4cf294d54f638386caaa7704148ca84871ede4332a9cc4871ede4302a9bc00f240e18fc90155358586044aa99c409254954c61648c36aa5f1e34413883f183154b692b8fb52829306660c8266a68f4d1c6bc82350762088c10c82a70716513c1a0478b8f164f0aa0ad397046e0864a0a8216aa5712d4a13403da89e00f2a94c00729c70f2c3e14f71800e086410b82230442538ca27838b1ee1547e243828f0cfd5456168821aaa0752d4a8190529ee33dc401e4e1daa2a) (q (ReplayFast.packedGroup 6 0x1392ab5c1772a930d7c97f4f598562011a395cf590e5555161b4808103652c760fa81f1163a2c2aaa0c3650f8154de1b29380aa6307d40f981f703e22b8c0198a7eaa4b07d40f98afb16021c7c581551380ae1e02644c30f191154261e7878caa0f134416495811e413c1e1438f06a9db1d4439e480589a2201260ac28d283930166028c14a9cf4604912855f245d53768b491d30abe4722a60c01d043152fe2f4856ca967148c29085430805526e067949b01a551ae1a3946aa91f12fc34b4847908e24aaa35c303109d51763e08198a87f20d44955419857203fa9e3c38b055a0d029ccc54f0e254d5e2418678a68314440ad813ca65f1954328836b0b321d7a989c63b0e6d0fe620c83f8a59b163c2a085b906854a8625d8650a50f0c3c18a86c8a4a716fc2484625a65a0fb42a0932e885f10bc9cc8624a4a306442de81988127024c9c147978b5e1e5a8e2c0192389475e1e6878c91230f3c448479183ee1e427d8c3cd07f11cd63b78734957b18d455e48518c6a214252dc63514b5175600b85d48ab718cc94341698ab605a2183c2e31f6105a61838168a38f49a4792c69b0c720f9a183c3cb060d1f862f0856e8e830d7419d41698e8205a491f87e1248a1404171941924861a6c1968caf09923c927c2c64b0e711d061e58f8500b24bac95795492926057408b92470d3a0cb465394e7058249042aa82df0c761d0439b86f30dda0d842a2833b0a3e0a34869c5bf0d013e161e590f100ba0cb486992410c66329c9e38f84a1a74d0c16f90d2a1ab1334a76504f85be4a827c2c633194e1e4c9654ecb8ea21b1a3f0d4d9248a491c198946a82d305a42adc3cb099e1f820b8c411252505a60b883cb02d105c676583d30ab63e146b781709fb351042748435048216fc31585450a413e16765855b0796523caba926e82e3017419681710abe49ca765c3cb02d2156c92246678482088a2adc55b1cfa199a752c24b002a086273ec3d30e75199e2ad8f9d0796199c8df8cdd261618bc02e832d0f0a4a2c94b8281272d337600494148ccf156ca8492430ea2199c264952e8ccf18e4383869d0ea20b64161866705be1bb2333c2bd1cfa20fc134886321a9156e33383cb248e0c1e02e80032a250b6634c945c80d70c1c03594d5099e0b6466e855b060e01aca98890d23c10b6616c806b060e156c66e84cf1d4a003c30391e109fa130c44a9541287e5342752c4cf19ba156c183806b2a8a478427e86330f3d0b6631c82d88ab70c1c035855a986f1d449894c29a28e04148c74c13a28a04148c648078d1a189232fc40f24250c1e267880700ba0c1c16c8d550c6654dc32f84fd1f09201e8eb830723e51e0e319826d100d0c1e16c8639060e057408384cf05b2475c007800726161e0c02e832d182630a461b890d2b4530de99d926298534cec92149018c6649023c1d415046e4ce41db821926760b5a27dc2c923b910363a88652860f0c1c16c871d00ba0cb460995a0860f0b1426783cb268109f626695071f09053634d957a80d7133c183814d04fa003c16c862f2836223494794b124024c2c08b8893112a413c03593e5235109f60a684ff2982045c48084cf1c823b2c3c1941b1caa1034446888b112a4b3c98b88f52576210461484fb05c63a8c13e4901801e0b64183880b8c5e4c2a183c14d09fe52f213ec2e30dc21b7c15e8127060e02bc13e870489f747449f29264829b475c8f991d71016133c0a692450a020b8c261889510820af416180071f3a46fca0a8dfb1201053627d82c5029a203c41f94b2901713ec3178fd889f7337426791d710161e7a0a6c4cf058a30dca6091d70f9a218c4498113022a0f74261814d094213ec08e94dd1d493376aaa82d880d723c440887cf099e530416c871d07964d5c16693ad022a0d5c2c6874d123633740d4806b0005413e007933b24093f66007930b05b13ec696693c29e4b1d44792416980ba05a2792c6cd0d8e0b0c37a82bd10e74ebc36f480b8a02491216cc87305b2202c72bd157020a466a405c2d92412202c2678e5528364b3c970888b257630a420782d9000e474c9338fd9282930a61e582c5257e095c1044bcd8dea18aa405c2d923ae2f348e384cf10152f361e591d7099e0b14a718a330f3e1dec3e38c2890173ec40039347282a4144405925292074a2c9578e5685b321cc16c94d5065e2f3431782d910e6001c481879310820afc16082c3058a0b7ca68821b04d255cc1304bcd979a0414197863505b221cc00389030f26210415f82c3058a534410d826904ca015ca239084979b2f34197863505b221cc1e5890310820afc16482c529a23c94a5f914e9e4b003c0038f2518564f92792cf2528292f3616c88730ab7475ca92914285b3133c2ad84ff209e0b622adcbcd05b249442ad55218a821bba928c4cf09fe413e317879e8ab7156c82751c58432086c1198270a3870bc41458224a09f133c8eb904f000e3e749a3941512032404825504fa3ae46fa480c80b247d1cae0f881f50241156e16c862f099e21cc1628c37065e0afc480883f106e20ec2ad87cd10c64aec4878113022a0f74104872b209d0b6616c8635099e2f3427f879e979b475c8f942d9899e0b6427f86350f3d0b66267887323ae0cbc8e182d9195e491216cc32f0c6a133c8eb800f079630ac16c92b317990b661ea800f1856) (ReplayFast.packedGroup 6 0xcc189826902fe0d9410b82d282ff09a40c08041007e00cc04184d7010207c4010821302fe0d7c49a8c7518f631cc1278c6727ba31dc200891882ff060401f803304d2084c0208083062602040f887c1270617a42f5859b02ae52040958c91136200340bf806327fe31ac63683d7191d24d6134821303e20d7c49a89bd18a6326c0be82031e920b241978f5b29063d9249ac35f04d2084c0f882df126a26ac4d68c4702fa080c76c8f490592015c7ad94832ae23d9249ac2690426174c1d183a1073a093c1f5874d122e205c49a8203045524d60f88c49188a313c9ee8401189624661fa8ee304da3d3a1f5c269042607c419787231e92080c4d1817d18a1060604184d7062602040fb81f100422a941f58a99123206bc1b4835f06da0d9454b8a9d155206042a68935002e138a49ac1f103ee2a6c54b89350ba60e8c1d0839d02fa2a9c10e8723152a080c3a5c22b284a1d320c0c1f103ee2a6c554893502ba174c1ce8aa30d5226a40be8aa70e4626949e5874a82fb06040be8010935307c40fb8a9b1546005c00a803919222a5410184cf1ead26962e985cb0e4613042b24919871607bc3e09383278e0d042d082a70cb10fae04184d7010207dc0f889a512322a7c01d804507d524663e0859b27061024a408918934b0da41af8a97049e2a7248cc1f103ee2a943e0859b2b4a2a8a1f5c1f103ee135c5528935062605742e9839d0b9605ec7098a9d0256093c58e8a9703020da455387c10b3616845518aa909821c8c2b288a112221d32041c0810626135c0418919002607dc0f883eb126a4f7c0bd8e13153a08741278a9887d7020418984d7010624640d581ef03e203cc02080f9011a0f1c1a0838b07d626b412789a887d707c46358c6d00260c4c16f83eb191e15346a9815687d713241eb83eb27be3c547c38efb079e016c395491980c2004c0fb81f1152e269c6318041011a354c0088c5b18ba05f49d48c6518c20facad1409787ae3e1a041c0810026135c18981f703e2025c0458aa1126a2a946a981570aa2153454f83eb15460f5c78a8f8709fe10147be408183ee07c4040808312322694646801301e6033c54b8281054e0da46264c8d810624644d2831303ee07c40d981b506d217a454b89a702ae00ccad049a5923207d40fb81f114ca2c1c04589a492330204134891906ca4d240d9859f10852466041808103ea07dc0f88919002603cc53280cf163a0c4c095821d1c25246648c81b4963b07dc0f88935002124662cf859b0bd22464189808303ee07c426b8157025626c449a8aa3154a004400b803b2b4a2a7a4d8c26903e200cc01f804104260fac6488b1d18b20f5c4d8801098b326cc0084b1d935e004248cc08103ea07dc0f88a65161603d4a878b0d049e2c241c58b1d036a166c2cf8b15162207c40fa836d163e072c4888919114221fc0da81f103ea0db458f85db0ba6172c2ca8b190e4615842678450963b07bc0dc83410b36168418a86cf163a3f2a041c08103ea07dc0f8805f0106316453280bd1612093ca878b0c98b3020c134808100be00140f8831318b203d405e803f00820f1ca3f8c6d036606d41b2859b04260fac6478c9107ae31ae646824f18d5324676f826d1e99323e648824f18dd31b6636824f191d31660f881f70102017c26b81b5154a166c2ca8aa3154e13047d940838102017c0fb81f101062a5c4d2c3690365020eaa28081017e03d40fa81f1160e0c4c02083c703e2316462d8c5f03ea2c1c02882df1e6e0cb40418f190266318c20083f51ecd020e0f889a50e5502067968083007e39b40404c7f934e00420d8c9ad002102060418c7f011a03e403d8f2d008200cc040831303e231341b683650362269c008812b275231841f58f271f1d06c60418c7f1e5a00cc03d80f90362313618981ef03e24d241a085e90716055c4d495a0836302047968083007e00cc1098c7f011a01ec020836d036231342a68c7987da138a626c4d7080a07c41f58f271f1e32a44d98c4d002204acaa88f61040631e27b0cf571dba3d82793c6cf072604ac00886050d9931fe0d981b5076a17ac07f408381023cb40fb81f1152e020c26b81b3036a2a941d483b506be0db41b2859b0b2a2a745548a9b15462a9c12786a909821c8c54c8fe71fc23c9c148408383ee07c4aa48aa10106167c0098081152e24d4796831318fe2a741278a99043a5654008554983ee07c4ad79549153956be04080131e5a07c40fb8a97049e2a6410e8a95062656cc1b28a9b042656baad9c44b03de4f1c9a495b18b421962040cf2d062607dc0f883692b6224d40d9801301024d242f495a102ad3cb60fa81f703e2299479695b186d2022cad685eb03713cb60fb81f103ea29941d183a1072e172c0f78021160e5524586824f161208741c582ab05222c1432d95b106820d9458582030456205c7d78f2d124a0ccc3b48b20ab6307c40fa8b07061e502c58595af84063cb41968f48ab5b022c3fd5581849e2c223fbc5df036903b607980f901d905e61c681790b7a16540f487f72b0156ae02383111eb103b61c681e503d604d42f180ecab5316843e055a787ae539aa0cc4bf283156960fb81f10b3e16545508aa72b470f5c2608f86ab4304ac00855958256384a7c7cf8f1f0e13647f04f8f899e13447c75581826a00427acc36906820abc7ac557b8b36)))) (q (q (ReplayFast.packedGroup 6 0x2ec06089590ba60e741cb85cb05ee08843688035002202040f4818515f61c8c3a6891126321d9c581408183e607d40f88ae303ee298c0618af501822ba42de948516065494237866b1fe101ee040838d00f6020c09a81730fed020e041807b01020e340fa81ef01da0c3c1b283412ad605dc15880f502f205d41f58081071a03b41b281ef061e0d040bb82b9056201ec71e93832b6105e60f585df037105de0bb808301020d940fa81f72ad60e340f7830f068224f47ac822e82ef0d94187801505a503b604180810ba60e8c1d0839d03ea07dc01080ed02ee0d7c1b6817f054e1d2c4978a6d14d229bc1178a6714f6031c1018179045629dc40a872329911d2e153817f126a0202153c17f02ee0d7c0768083010207d40fb821d045e02ec01a894082ff05dc1b6835f076a03b4041807b01020e340fa81f702fe087411780ff006a178c4a0817503d505fe040808300f6174c1d183a1073a07d40fb802127a600140048179134a29b45348a6f14ee299c53d82030e461d2a0bbc0ed010601ec040838d03ea07bca4e8177036605d449f8fdb054e0d0411c83eb002e38f40bf85df0bd2166c2d081ed05ea23aca0082b9006e18a2153c38d07760c4417582a6927f01ec041808102ee52740768faf071a07d40f781f712be0c54188893f018229b45348a6f14ee011c5338a7d1c7a080c39485a1039a3d9249fc1b302ea05dc0fa81f7127e08ba4afc34112bb08e4143822091d707d40fb8a7714de29d45398a7b09823e3c39194831fcd0fae1f588eb055624f6154804682ff020403d808302ee03b40fa81ef03ee005c00a8e3d2706166c2d086cf1f1e29cc5988b7102fe00dc49e417782ee06ca49fc1f5127e25061f588eb91d6004249fc1f5002e005471e80372706166c2d086cf127e324449e8b6d16de0f5c5b8493f96562cd45968b2f16621a9c1eb922a927b07d4648824f167e2cf41eb8b42854f07b42ef85e31c7a03fc023422f94d629a41278a6e81db07bc040838d00f60da407681bb877609fc00a865c810702041c681ef0626020c076c369068208e415382208107020409780ed127e01ec0dd817503de08bc2eb83a3074207dc0108083156224f40088039007615d41c98aab1566153455b8611156a1a9c3828909845a3834484408380f63c4403d8081037603b449f8faf02ea07bc117859f010506ee0dd857481070e3409781f70022005c01c803b09ae15d41c98221080a17842a686cf03da3e3c0668adb159e2ab4560808315b1167e30183d10ca6195c2cf84b708cd24fe040807b071a04bc3fbc7f703d124d60608220845f00fc189822f02fe0882117c3b5044215d406085f101fd01ee040838d03de01ec189812f045e03cc07c8bd703c908be040807b01da04bc1898013071a07bc0fb822f03d207b40bb81ab1bde25041a08e13055e0aa449e824f127d08be040807b042704bc2f08c0a81db04bc1c681730aea17840f4407b802602041c681f503ee01ec079805f125e011c008813502e607a42e1821d255901ee040838d03de08bc045807b01f20234109834103560db407686030cad084e040822f00f6022c7ed801303ea0c3c1888213126a05cc00883d312f6258c4af896904063d3c7ab82ed05d613fc76e912c926b0e3417581e491d7258c127896687d725b4008422f802602041c681f503de07dcad5804714d20c4410e8a6b049e29bc0bb83c703d60adc2e18a790cfe29c43328fc282f70fd47cd4083840624d2040c1f5010607c40fb8a65045e022c58380810356004c4ae81ef02f62c341278b0902fe0c3ca058f6916160b147a8422f83ee07c40fa808314ca2574040822f002a19741f58b0706d20ac41e38b0d164223ac10c817d16321ca43e0938305ae166c71f9483162a3e5c2678fe691d708d411743eb845e00540f881f50106257404083eb02f62c3410e958087d709a411780150cba07dc0f881f5010629944ae808103de084c1b2817f1612093c0bd8b0c845f07c40fa808312ba02041178919160e23ac4d3835f06da0d945868b1f1616093c584821d160a080c0be83eb1e923d9416494831eb5269e040808303e207d41178919160e23ac4ae817b0102020c0f881f5045e246458388eb03ee29944ae81ef161a093c584817f061e0c445858b050406525c58787e302fa4d8c7ab806b0f824e0c648859b07e124661b4827e91d707c40fa81f714ca00d45828037161e005c003800503de008464888eb035e0d7c1b28b0d03362c2c1278203161206049ee8b1b162612fc48c8b15259a2c5c200893587ea3d3a48cc1f703e207d453283d713522c42475c1f503e207dc5328037161e38f49c188ea845f07dc0f881f5010629941da82b105562c1c584824f161a08bc00b80371c7a32449c18b0f11d7166c58883d7162908be04081f103ea020c4ae817a83030e8c1d0860f103223ac117417f87163a72041c0831e22060401f8033010602040bf8919134e086449a49a7862607c42a6859b02ae1f0409583b506d231fc03189a581fe506425c8658926b05fc0c080410066020c040932d09ae07c44d287c106d2269c0be8935135312e423349a589ae167c2ca81af126a0ac413f493583e2318c62d8c5d18ca568c6304919830200fc0198083062602041b29541037617ac0ab82d303de085cad68277070a51120bfc181007e) (q (ReplayFast.packedGroup 6 0x88c204822708e605243d1896b0f01149608b85f50bce07fc0fc85f907e6123429287d50bae3f4c1718505158d175e2fa81170bce0fcc29281ff03fa175c3398ac91da23d0c0308ef701b629c408c8ac48fab0f3475d8f0f05c614147b947b9a60a0faa3a5c00d1431079e0f38f808e570b8c55e43eb8bce0edc2f783af067a15b401143a383fe07e424380d0845f179c1db85ef075e0e8a115c5e7076e17bc1d781050745084e0ff81fb076e0f0413f83eb045e08ac00d82128ce706fc2ebc1f9194a320a2e5c63325e108be0ff81fb001651c2115c3eb07820edc13f81ff03f608ac109c09b00c2179c2f7821284570f041db827f000a0024115822f1abe00241e083b704fe001411582691f0207e40fd8607260a18bc2b985cb032108be982822e8b970c8c43c42138ade084a2b9c5e70bde15cc117447b879e3ed2239d2a51e350fae12c83b7078209fc2318f8087470cecac743a18bea179c0fc81fd07a6003c09e813f05ea1472165c3cd1f390ac61e594ac854f1a74989425987aa17e42f7808508cd0946225879a812b07fc0fc8094810b09ec042422f80460edc1d7833c83cf3afc76384111f4d025664f8095157602c454f409583fe07e44174085810a0254225864d03cd08b62f381ff03f217e406780d1051e122a115c2130bce07e40fd85ef0ade15b43998190842717d42f381f9076e17e41d780230e4e0cea0f3c2691ea6084c7a981e707a600440358fb483cf3b041ea85f50bf211047ce841126b6089c11481e6842707fc0fe8ff6831b1ccc2fa85e703f20edc1d781fd07ce0cec0c694672755079e3148fbc83774f443814185873e0efc2158d2d298105562a68154830308cc111417f8b7e14820bdc39f0e3105e620c86191d8a0fea0bbc12f044a0e3c1a041758f8e54120b9d3dd009d05b62a7936c825f088c15482248243153460540f98a8649fa07bc2b5020503b610586cc818f0cbc8b240bb8a8216641a140b3871a05040f3408386ce1d7a040c4ad00fb119c2ce865280f7162c2c38a2880eb4624a6c923c809b15f4022c8571146159a01dc04d00fa01d4040804d00fa04bc18981f703e60e841d185d700f60e3417b86d10076384c03d804d00fa04bc18981f703e60e841d185d7071a0bdc368803b00ea020c022801127522a2c49882df043a2a0c06985c303d2060c0c284d7150a2a3c546825909821cac78f4045809a01f403a80a500f6176c1d183970b9607cc0fb80c70192018c05d8a8304422a242398a8d008a2a1c54983f50cd611ec1428835111100ee0108039007600cc1c98a81150e2a4430889090e05020e4998081807e24d203ec075009a0c4c03d81f303ee07c40108a7f2a622634a51803f008203cc07a80f701020e2c9ee80bd177a00440958ea705ee07cc0f88bad0bb6175c1d183a100fa2f1434b86090c5608b4373881b178221341fa842280fb1b440f981f10256183c03e88e31b1a19845e5408183e601ec0f8804d03ee29fc01f822080fb4c840f981f10bae0e843818393178d01d6026807b0bb60e8c0f981f703e2008403a807d14fe528c01f9419175a2f143078081102e238c345408187460e841164075809a01d4040838d025e170c0f6408180ea013403d81f303ee07c453f898d294600fc07d80f9175a0204304860f0c222f145e386970aa619cc7f1408183e601ec0f8804d03ee29fc01f94a300ea00840f981f1175a176c2eb83a3074208b4409881b102e4c64418884d11c6108c1f9848f03e607c45d6898b08d20e8c1cb85cb03ee196c6c68bc50cea2ec45e582850ed2016c31a93b880eb02040f981f100f6013403a84d7178102062768407009a01ec0f981f100fa528c5de83f51dfa01340fb807b03e207cc53f803f1cda016c4c682df01661ee43ea87eb0102354c79a8f67065a05b2040c1f503e2048478b407d809a01d61c6812f042607b2026c07b03ea07cc0f88ae3071a01d47ed8af9009a07b42e18f1900fa101c7cd407d89fe3eca026c07b00ea07cc0fa81f115c63f6c57c808103ee298c4ac81350022013457382b100fa0b2c3f18af5080205ec578404d83ea07cc03d895903e22b8c09a80751fb62be4040801103ee298c02684bd010603fc1da82ab15d2093c577818725fd020e0f981f503ee01ec531804d008625640f88ae3026a01d47ed8af90102004402882df1aa63bfc79b8e6d1ed20cb41288d76809b07d40f9807b12b207c4571813500ea3f6c57c808100222bc4026821d15d2093c5778ded0b862bd4200817a810307cc0fa81f714c6176c2eb8021002600d401b941915ca2bc457e860f01022b9c0c0826d0c523baa040d41915fa183c15882cb15ea20641fa88e9109a108a03ac1f303ea01ec4ab81f714c607c4571895901e6030c05d8af5010204d409d81d700222be400a803715e210041fa8f351dc63d3c02e826d279a01d2040c1f303ea01ec0fb8a6303e22b8c0608ae901022b9c1278aef071a03d40f7808306820d8474680bb12b20bdc11080350022060c16d869d1a0d020e0f981f500f607dc53181f115c60304574808115ce093c57780bb071a25641d98315061e0c445758ae504064bfc19e8183002200547a482c91eb61d4461a408183e607d40fb807b14c603cc04083b3037502060f981f500f607c4571838d03ee298c07a81ef06820d74577836b1602) (ReplayFast.packedGroup 6 0x7be7428e870e4238aa0f3c01d042e4ff43268628831f018c0ef93f0831b004c9df408583ae2ce4016c13f0626056a011c02d1f6a02141918f6b03ce179c1f985f50a3e206427f818d079a1e3441f81f903f607f472a8023057e043c66a4085805a20647da84ff074101ee1e88c2a805b00b40c6822f03f207ec2aa847b0f1a20fc0428195064620640c7863900f63dac9e182bf0586382c162808507a24c2c7b1418f845e07e40fd8555076e0ebc19e8194805b00b40c6d4630562516a016c5731f3a021440c81ff03fa1754115822f074601ec03081ff03f207ec0fe802d15c629942268b06805b13b42028409074607f404281ff0baa206408f818d125a1e043d1802d1d8106362f385f9045e018c203849100f60214954806103fa07fc2ea83bd0782063c126818d1dca07f404281ff0baa079c1de81fb075e0b2c17b8aec831f179c2fc822f00c6124403d8061000a07f404281ff0baa0f442fa81ef03f6088411182171dce19dc1f5847305962bec5818ae715fa063c1c184ab15de3f8c1a482a315fd0b2e0fe806f00da258416544739d6e3bb41148eda87d701ec0fd81fd15ca113459143a389da179c2fc83a3272a12442f787270cee02141e8881903ce0ef40fc83b7075e07f41f58e6705ae18fc17b84728e4f07f404281ff0baa079c1de83c1075e089494c818d05ed17be954808487470e8c23d878d08f651ec7e245738bde0ac4a2d85728bdf518c2b9c8911f69113e7f6802a889b01b477242b1810a006c02f881684b30b0c70542518c724a420b3c4c925c102563ec8126810b09441588d5f089e3b047c085ef0bf202542338051010a17d412c86a109d6112c40c81f903fa13640a48eab172e2c540b38f2e85633e0412c809508960ac212ccfcd0bde17e404a84670ae6018422681f903f606441db83af04b20cf22b9c5731f9a09662fc85ef012a18e47c0825908ce20bc99d44f38796112c96e42518bf207fc2f7809508ce004c0fe8f810faa012420480511f02094404a444f812a17d42f381ff03f207ec2fc85ef08ce01ec3938007264511360ff81fb000e1fda04acf81109a205445183cb07d61c7440c81ef012a11342278ead00f621e461b80031f9a225426c8fb5098651dc2d884f30089228e033945a90f3228c43c409587d601ec61b809491c709a461b48a383fe07e40fd88a3177601b455048a383fe07e40fd807300e229fa40ac3eb00f630dc03d884d0bea17bc275805503fe07ec7e68095033e136440a8a8a90f307fc0fc81fb18ba2ebc0378a96909b07fc0fd807b013e3b9241ac4ff1121204e79e939a8fab004c40987d4905f00340048cd2903718e4733481983ce3c6a40bc07b19a520560388bdc902709646694085803202123fbc07b26451de616387788fd3133ca1747d583fe07ec009809a8f732f740378ab4810b07fc0fd8cd3010a026a3a5d2d10fd21e120f3c1e71ed519ce5e888388ccb0b143bc4647879a32e2292c4cd1955008e448878d0aaa20fca8b802283cf079c1f9822f020a19cca33822e83cf079c7ce42138c7230aa0f3c1e7042508b6a84880e84273ed40fc81fd045e041410982c505923d747d68add07a63bcc09e813f1f420b7c2768ecd045a130c44a884105820c8c1d0c0230aaa357c448422d83fe07ec0fe84cf021a043c7c88a63003a036c19f8f0a842704147da83cf03f207ec0fe813d027e0b7c27682bd107e224c2638555140a064a0f3cf2507d506360c6807b0bce0ef41db85f907820ebc1f5863f0c7600241e983a1042e08b46d3848d0aae038610e8680812b3f341588f8080f70384292809500f608b40c6c18d0e9501ee32385250bce17e4246809501c2084c1f585f51f4217e422386d1077a07fc0fc81fb076e17bc1e083af0e3a18fc2bb83d10742138c0f38da70c9a28744a18991135e287c5138a2100f6127c29587348c8f14942f385f9091a02541f5868d0aed02561e083af0bce17e4292848b0f720a4407082131f4217d49cb8447031a1994303864727fa079c04a8f008ccb17e41e086970bea111c1e881e7143a27b451180950cca3c223dcc0e103fe07e406894cd00c61cec2b945d787a62862292c3d301c21ee40c6c69d07d503860c68213077a0ebc1f5822f00c608b407083d305ee088c106820b002256742f385f50a420ebc1de82f703f207f478d8473980a3dac1648fcc85973c047608d691dc908ae0a48ec0831b11cc16580e187d607e40fd83af045608bc0c8819301c20632165c3eb077a0f041d782f7059608941488e491e363dac7e98fb51e8e3f32165c2cb1f3a3c6c7b5946304263f4c17185050bae1e02239c3bd075e11cc6a0821308e64e5c7b5800b1f4207e40fe813d027e0b7c2768f011d823ef42928f9d07d63ed47928ea31f9911ce00581f903fa11cc3ea813c88e711cc78d47d584261f5441c8f6b000a0b7c10e93a08fab1f541e083af052211cc00585f5077a07e40fe88f51f3a3c6c7e9813d027e0fac16f821d09da3c947e6871719f60a847de47d588e63c6c1f9800b0ce717d42f381f903fa4eaa2ebd28f11ea1b7c37a8fa107f63b0420484191f723ef2292c5f50bce17e41f98419091a111c04a4473877a0ebc08b82f71ed63f4ca3182131f4207f4171847309da3b040a4896b1ee511ce17182131f42518c29281171f4207f47ce8ec1080a))) (q (ReplayFast.packedGroup 6 0x1d741b3836b00820db41b083b3068a0ed408086b100be02940fd8bd313c2004441480890ffe343c2e085b90f7e2ecc27187fd25e61842358c75d03f6017c1b3836b06da2f4c00380a10d6226aa3ffd4fd08811efe2d18d0b0b8216e462b8bb30e0b0dd40e946b192d253f46fa4041876615440204611835201bc4d58ab1008301040ad422f8a9215444d5414b86d60d9c06e80331a220db45e985790b02345c2dd87570ad903761b5836106ce342c1ba836d17a6057c2f185f101ba162c2c08d0f1a2e08bc25c84b7095a34345588d191a22182c05581d310024e4434486611a3d037624b836b06c20d9c685836d17a6057c3b981f307661d0c10880dd2766215429c852f0a7a343468a8b2b096a06dc5118d0e81bb125c2f58d0b06ea057c3b981f303a6037497988570a7214bc6868d15045612f468880ab15610376685837502be074c0e88497042213243b989df068a06a402987030f1a2cac47887bf0a7a052c2fa80dd120e2ac425f84bd1a32343430586b10e0908463b981f31a2614d42ee879d0e0626aa019c2110065159e1b5836106ce342c1b68bd302be11cc211cd171a3e1ca42b3421186ce0dac2118d1506da2f4c2c386110a82344a019c36706d6108c68a83611a160dd41b68bd302be1dcc0f983b30ffe344c4d58535036e1c0c08b803304222ac23ffc36706d6108c68a83611a160dd41b68bd302be1dcc1d983450b3211cc2a08d171a3e1ffc29e8b2b036e045c53147ff86d60d841b38d0b0e520dd41b68bd302be07cc1a283b5100619dc3b48d0f0cc226f2211c36b06c20d9c685837506da2f4c0af877303e60ecc1da852f08464ecc3ff8855093a126451049af8c92343a3ffc3b507660d9c1b5836d17a60d84685815f06ea108c3ff889d0a5e161c68986110a9a15245958d0d02360fd4502850c8c230dac1b3836d17a6160468b857914ce07ea211c52f0ee607cc0e981d1014a02ac08b811b15622cac080803f0042010465e8d0d0c22126c1fa842326fe22bc2c393a91a25200e0f9892312524bcc40188b70352074c24f8067014a26ba533c36b06c20d9c685837506da2f4c0af85b91a2a347c29786d314ce4bdc494880303a2045c08f811b1a12302c5954a6786d60d841b3836d17a61dcc0f983b50cb6198468c86970c921824687858b0932215436193b30e062caa531c1d10ffa4bcc9d9877303e606a42718a6310aa14e429e8d0d16560f840ad8d0f008201bc5584a638936126468683e11a1d289e35f87169447045c1b5836106ce342c1ba81d10ffa4bcc9d985f1092e17ac1b68bd303e60d142c581a900de2ac425f84bd1a3234343ba88550a7226b668d86bf09c90c2e0af816318ae345c2de81ea80670d143fe92f30352019c3ce93b306d60d9c08789e1099226ac1d983b50616055c0ad8041006634342998a230bba1dd468c84bf28320cfc32489ac94470dac1b384a1094e288668789bd8c923462185c5f10aa615442a381031a36343468a803f0ee632f435e830b1a22213c9ee829519f91c0e685837502be0ecc1a283b503a2074c08b80a502ae054c1c981b70be214a42a88d1b1a2a343408f8d09137a2ac401f80ff197a019c185861103521fcc9908703140b1b4c68f49bd8ee6342c1ba815f03e20d1405484a919fa215c97981a901ba2164185821d197926c6250885725e606a4033806f135f03fc55849ad9356043c68787fd27664bcc0d4806702060104a408d0d09420f5c2998f3310a926ae4d58b2b0216344a4d5c10f02122cc24d3c9a7135630842bd8c22935715f42c18c2e934f161c2c585811cbd269608c82ff02a108460f8849f0156084244fc4c10b4a227a108c5b504210de60af85b106f1262e9af833e92db12d40fd49698b2e0f846f548438026017c42183690135259e2a983210e2d258e36c876692c31dc42bf85a90e3e4e2a2fac1f50a7a22da255c4ab0be9257e2bf874e92b30d6c1c381f881ab121c06a8d709287007411082232982250610b893f8716008a49ec3cd1d624e6a499c4b301ed24267d293c291d7454c89382c7226122a62258c36914712d49504879a072103c81d484da06640dc818482f903240e481d840f2081206699f8817883210748f3481599d6160c6714327864e16dc196832f03a254fc3b3447d88fa07ea409c46307e11fde2aa819887b309b41ec40b3816607aa3f6ced7236613648ec47e5858a45ea3ecc2c524091f5641387ed02dd0cae16282cd24210ca61938329065645f2393d59b057d1a1e199832f210519de2d384990099189629888568bf7111415c8d710d2d17e62fc80c3018a31522fccc5f018234022fac2a501dd17be203948b0b7607ea09fc1d7027d179e27e8007107220fc9478893102508f611c823d03f116862d0836d26911756256843707d915ce21a804a8a3f150428e403d8012181a011c0230079134e01186248177008c05d447b80464f1a239c023259911360118c8882ef008c0bb43eb804633721e0c02323890ef60118d8a876f008ca0a43af8046540213ac02304e90e8e01194908743008c9d14343804650b2138c02304e109de01182768683008c7f2431380464e92165c0231f910ac601186868547008c6c4422f80461f92115c02309a507fe01188a883fb008c2fd41fb80460d0a0fcc023068104ae15993548243199c5d3812b0241) (q (ReplayFast.packedGroup 6 0xce1b3836b06da2f4c1b08d0b076600cc2bc85c50b9e161c2c585811a26343c68b8d1f06ee013468d854b0d7e07ec513871b0b761b443048d110c92346433092f50082249a026c36b06c20d9c68f836d17a600cc2c08d170b0e344c239858b1a1e17442e28579068a0ed41d4814b18ae16f40fd85490a9a2cac4de830d1a1a34543698d0b06ee182c0e0876311fa0a9414c9319156233f497a80c11c1101069c8868480670dac1b38d1f06d60d9c03c8d19008200cc68681e503f601342a58d1b0c1606da026c04103ca07ec294836b06ce00cc68680791a32129c026836d17a60d841158d1b0c1608442d780bf1a2908460f983b5075222dc108879111d22ac434288b90cb6198467e85f9052108ae2a989aa83cb01341b58367006634341b68bd306c2342c1a283b50b3a16642c98d0f1a26345c29981e4836f0dac1b380331a1a01e468c84a70082166405d81fb1a2a15342d786d30d862caa03cc36b06ce01e468f4159826206da077c32f244501e61b58367135e01043ae81fb06d60d9c1b68bd302b20dac1b380331a1a1284020875d03f60d84685837700f2346c29c804d06da2f4c0f98855263208ac32d80ee845708ac1b6836b06ce2f4c0f98041009a00cc68680791a3614e4250885526321d740fd83611a160ddc1da86970c1208bc077c0ef25e908be1b5836706da2f4c0f9804d0066343429c84a1115e21fc3b086c31656153468983d708a108ae1b6836b06ce2f4c0f98041009a00cc68680791a3614e4250885526321d740fd83611a160ddc3b380ef8da603ba0f2c4a103e6058c39486770b5226c468885dd014a1fe43ce87050352315c03780c31561073e2d491b882b316bc077cd15017602fe2a389aa80f30dac1b3836d17a60ecc05f875b0e360e9c03c40bf86d60d9c4f080bf299d037e38781fa817f0dac1b380411a3e00cc686836d17a607cc1b08d0b0d6602fc368870b0dc607ec68a859d0b32164c2968d0f1a26345c25082fc817f0dac1b3836d17a60ecc38b896700f3152c4d5404d86ce0dac05f404186d60d9c0198d0d06da2f4c1b08d0b068a0ed40208d0f00f2013405fc76f1a3d01e62f085df06d60d9c1d985330a7214b429d8d131a36345459586bf144e1c6c28c81590e021382026c4a1017e168c0f989b10bba02943ce870518ae16f468b8d1f0e520132020c36706d60d84685836d17a602fc2d180331a1a07cc1a2844b00822ac403c8c5706ea037c49580ef039e177425389bc839f0d9c1b58775137903be2f085a306d60d841b38d0b076614cc29c852d1a26346c68a8a270b721b4468b8d1f0e521d9a06fc345076a1fe43ce81a90e0a019c05280fe80f302fc2d181f30b7a170c2e08d171a3e344468a87290ede0ddc24d86bd0a5a22dc42587f912520cd40d4896300ae0af403c87ad106d01061b3836b06c2342c1b68bd3017e168c0198d0d03e60ecc254804101be2cac29d80ef18ae16f468b8d1f0e521dbc02240ef8b460dd407780ab1a2216fc68f8d150ede046c0e740ef83a620049d9879910aa0e9407740df86da0dac1b38bd306c2342c0198d0d0766010425485a303e608ac62b870303ca037a115c5e10b4616f42e085751a2e347c68a8d090e521dbc1bb852d1c8a258a0f2c4a90b4607cc05587031a224ecc2df8d1f1a2a1dbc296885480831784012c021004a056c595403386da0dac1b38bd306c2342c1d983450eba0104558822f03f602fc21181a900de343c019802102b626ac1f0875b183900ce1b3836b0066347a06fc30b100100ce1a2836706d60d84685836d17a607cc3ae8041156208bc0fd80bf084606a4034806f1a1e037c2d1876f03ca16f42dd834118ae344468a94590066127c40093b31a3621543cc852b0a6212ac6898b2b1a321afc30e83a683cb0d141b3836b06c2342c1b68bd303e61d740208ab1045e07ec05f8423035201a40378d0f01be019c2d18d170e5207942b284a31a2a37842e0875b0eae344c0ca84d1234507961b5836711564e1c0f240df80ce07ec2d189df01be08ac62b85bd0b82345c68f8d1506ee1ca425188ab10ee212c494833512c63d12115c1fb0b460dd40558d11045616ec68a8d1f1a2e1dbc39484a31156228443b879d10aa24a40e884f50ecd128e2b284c11bc2344a211cd0b17a607ec05f85a30fde4c649d988a10946108c62b837501560744688822b0b76345468f8d170e521d9c28085648847168c2de842289471fbc45093b326321fe46858bd3017e168c0f987bf1a2a1c1462b85bd0b86345c68f8d110ede0ddc3948767093e159427885dc845f0d9c1b5836d045e2f4a185c79903cb12ac4de408982ba0c2a020c36d06d60d9c5e9822f06ce0dac020836d17a602244d540bf82be058c62b85bd1a2d02261b58367076a0224081804300421f8c3ae81fb00822cac1b0836d07661d6c27583e10e0210b4687871b1a361dcc29e81e50932128c6888d19017e122478241e5997a0c2405285a317a607cc42a85dd27664a6c3df81511a2a046c49a8c5681131d740fd836706d60104595836d17a6019c0448021006e010c0798cbd0612042c68981e500c2301c05041e586d60d9c1a2836d17a6042c68983611a160ea418581a90fde1fcc9d988a10fbe159c62b85c103ca345408b853102a1159e2d1836b06c20d9c685837503a2046c2b38d148113) (ReplayFast.packedGroup 6 0xdf46ca46ab8b5e1dbc3b4892512561f7c6c38151069204746ca41cf8ede073c14d86ab1baa36f45aa8da90b5215f425081f506ee0d2442c41cf8ede33346718815164e33c41be84a103ea073a355c34f0536080c3558de91c0a2d941bb85a903ea0842355c76f06fa1aac7188e1b16e616a42be84a103ea2162355c2bb234a46b48d584cd0986358c35547638ec636cc726810d16f91d8e3b785af0ec6365c6d28cc1169e0df41a4829b03ea4c6a3b1c76319a2332c66c876719b51d8e1a7829b04061e243b18df10ee62dea3c4cdf316fe1dce0fa87968ec716bc26091db1eae1b646f2837704211d2e3b9876313561d2a3b9cd271a3e35446a68d3f1a6234e46a582bb09820f5c8f547638ec634846998d0d1a6a34a43b38d368ec71d8c5998d45021a34523b1c7630ee51dd62d7876f06fa1b647ca93448ec756a403387628ee734ec69e8d231a56343c3b3c4c10db20aec90747638b5e1dbc25083c51a4a2cc46a3837d0db207d42be9344878b12847c783c50b0653123a5cbd517b62f645f289a717be2f741be84a11f1e1dbc2d786d926891ca61c1876681270d94049470b8b2215b434d8eca8e0b00741db47038a8615144034701881e3f02369c40f0fd11b2e1e78a328d871d6c363944d0d9d1af634d86392b151ae61e78eb48d630f342ff468986b630e409786888197032c7d446a780aa1d2a344d44f03f105960b2844c8d0f18043654685884e07ea33fc4af097a034233bc5130a3207ea312c743259e4abc31d869d054e1ce42aa8323168213122eac40508061754297417f880a05fc20145c38b8603345f1462186be1f02308c7a30f9111f6241847c8c1f165c0fd460b8f421f422fcc4fd19f20ff44fb86a727cd17d61e9904a8be70bc496145dd844608644a082208ba3470c09781f88b9f0a2ca0e45cda02a402480681692015171e37b850505c633da2e2c40f2735111604f865726961682080c445020212e432a45b5827a144c0ad459d85ee0ea416b459390d60ff22c0c05d29e515d62f8931e80ff090403f456783f20a8c9994565880e522c2dd858f286e07ea2a8c6310bfd0cd61a382bb0d72212419a454d8aa2153429ec5f10bd24cb4233453b870e0b2a298c1f50c4911361ad844c877312941dc45098b5a14c40fa849b07ea215444d85088a73153c38b4535879e1e02297c5bf09a5149e38386992a86166436444f587d6181a278c3850436086418882ca8877152ca9041b78f12130a090c007057a02f441c84c90f4654cc99640bd857a5014a82407f84420f4421d801725de1c04090804b0972004405e807f036d13ae143821e897f016cabb44ab8be634149e144a38336064c1af9382893f50dc99644538dee1e9a06ac48701aa0e5433f44338806101c214851703f50c4e2018405095a0c4a212d44d0435108e32a86570eb608ba210c0cf1266035a1d2d41d06eb0bbc1c7813c861b0c34207902c861b3fac8c6430b837a064a17ec51108650a9617581f88533103c20e904c8497032c357422f856e0c440fc422b8c7619ea0e8c1d10ffa4dac27386a10b9908463b783470e524c6a0f2d2f5287e0a120e0c3a9076a0a420dbc2ab01fd058e343908c82b31944a43865482970f34a6340f187a2139c0789183230a134450082c922e103c62d0814b07a2139c0ac84d9132a280407882c912f2058c1e9917283530e1416541638012058c10c916482c7449450f840f08224594813824b22f105660a583d109ce0f4c004916d231e467c10c84cf132a03c44bc9125143e103c20891a11d4a40ba0a5c3d109ce052c0ac919f099e1f945004159859a1364500414b87a2139c8c1918502630b342688a00818f003c006819129ba285c4db899b02be031c8b740f18212042c50040eb86b238e206ec5b3017f126c45b408983e61634056852680f30adc3109354808318746fe40338d7e1c6a012c36b06ce0d841b683b3068a342c5e981f30066125c2f880251a26161c0208079156212fc25e84b3097234646868d111a1e1dd41eb89ab02ae056c05f8021007e22bc65e937f0c1e109203cc02500660d9c1b5836d06c203641d483450766342c5e980411a26161c2f8849703e626ac0ab815b0042022468c84bb096212dc68694811a22343c04f83d7017e01bc77080790bb902264d583b30be2056c0108157022e0d1468580411a26161c24b81f30eea02240378d0f096a12b46868d11017e215445793b311364dfc3818c57026234541fa8421099e142205fc5ad0b6a34540988c5681130a9468985870bc6125c2f580f10f7a4bcc0d4815d02c615bc68b40419a26161c2f885c70a6614d429b852b1a1a346c5958d15096a12bc25e84bb1a1e34445588d191a3e0ddc33080410c22057c0ac8c5680831fbc3fa931927224bd434486d10c121c62012c36d06d60d9c5e980330082346425b8d0f0b1612fc558806f097634342f8849706c2342c1d983450752009403c888301120f542294089806617c42f584e280f31fe49c381a901d60294044404186ce0dac0208d1e809b17c42f584e480830dac1b380411a2e00cc2f885eb135a16a41b5836106ce342c394837706da2f4c2c087750066125c0f983b301ba315c0268929116e17d42978b2b02b23452026c7670ed21b4c36a86610cc634546848d1119fa03347ed40418eae00cc2f185eb0ad9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c32683d1269a058c64c864d0012003404d800f099209a41e883d3044e09dc1658199044a4d0c0f58ee7018e057ca738075040a1ddc207880f0792464c9e090a882bf0f445278a171336294c51a89b705361c842d9815f03a10b76098864d0a960f4c1e8934d001231e214dca1706ee294a0b1c0090b3631e2098c3d10c0a0adc34b8637004a1a0c32b813102c603c43664163863e002410d824d07a218141d387150e360efc02485f30bd226a40fc808d06dd04c618f80090436181411386f5187207e41af81630d9a0e9c1df8131040725bc4c8810b143d04c630286cd07a2080c098922b07a6133c925840f24e904c626c8130840728044ca810912f104c61e88203236a04c4918420387a21854469881111da46c20b1c3d101e3165caa940338c0a4b0c38a4025804a0d84019831f056e30e40fc4033804a0d84111831508f60882013c027005224ba012c0f109c200943ac81fa804b138401283d10c9203c41bc836d05f2192c16e800904361d4401991ed236a48dc19789e313f6080c4e3403389c203c417c802500120f4c1e8843f02c6012c15c87510d7e523c31e83790066192432582dd001e0034301822307160e3434085bb03360a6c4f98a0313ae28ac4f58a3d136e294c14a834f060612842c185330f75058e078802507a219241bc836d05f2192c01982dd0012086c1e98163244e1c34179884c8e1b0f448228229058a271235fc0f105f24fda270c0f105f24fdc38d43798d7e1664270436d81e20be49fb871b06da0ab4110436d81e21d640fd87510eb61a5c01282dd00660be4325836d0012086c007800d0c0618f41bc847b071a1a042dd819b29ba28ac1eb8a3c86f303c411182f9863e0adc24987190c7a1a5c14682f904490db61b68379040628041eb89fe86f327a41eb89e686db27441eb89cc85e70f441e98419083a46ba15dc00f001a494214dc3d107a6539c207807482c70f441e9882e806703c4019829b004a0f4c1e880f1087e0b744fe8a130066282c15d8163063e0adc31e8c970d2d058e1e983d1087e27f400482191392192c4f28203235100ce01283d307a203c421f82dd13fa284c18a94010e3600cc50f816305e60acc15689e5049e27b2179c3150c7a0bcc1c9416387a60f4421f816285f30c5415b82f10c7903c6012854b0aa6153c1b680f1143e058e086896e81e303c417c80f10e220b74012800f0012153c2a9854b0a8a14a42f085e907a6003430182b70d2e18f4324864b0ea2086c2b6824d051a08941c68681033615d42d0860d06f227a44ca8c591452285451e807302c2058a1bcc37912e6042c4c94379801a003c0cd83d109420f5ca7389b7148e27ac50b8a5313361dbc1bc436d81e21c442a7854b0bc217a4012800f05ba0f4400689fd14020be415b86970c7a19243a889ff0ada0f5c1468a03044a539c195c38d03350be6388822304420ab41c5863c81e303c438a831f27ed03c616e80250e121c342f4864b0012086c2f0860525860be43af856d07520db417a800d001e06640f480c701e22ecc19588eb07a20f4c16282cd241a47e472091f085f31814961875708f61d8c11042dd804a00241b3831b0d820be43258763042e0b723b5c9a3127202a44e147638c0a0adc2f981f88d5b1dbc9a2463d8eb607e21e2c76f26350c862d685af19d10be618d86c10e29069e2a983210e3106969e28214834322cc35640258342009434e94ce804b068436881a7299e1a6437186e5074e19240d286970cb60be41d9836106da1c6c294854b0a9e0fa431e8025078a043c3a5c10d15f10f167c7810f05cf0b9c1e28713821a2bca173cc1f17fe30241738af0878b160c25083bb021a2c0a1ddc76f0b5e4d141bb837d17f900967c7836d06c2009438983bb078a042c5ad471397ea1aae0858b548c7b196c31e85d31b9918f632d863d180630b46198af7181e0b9e17d81cf06fa047415d8925108a0b9a31ec65b0bb604240f98b7b17362e145b884a10ede16bc2c583772689176e0848b9487772fec5f88bef0ede16bc3b383ba878b1dbc2d7810b16a22d3c03983c48ba72d4c6dd8bf31b3a374c6d881f50b160df419ac76f0b5e0cd21ddc583066b12849a242f98ebe17a414dc4930445073e1be876a834b0ed41dd81a48343068438a86b3299d06863a186f507760ecc17c832106360c7c18a86970c7a1924325865b0c0e085435993990e2617a429485450a961d7c0d083e90e3a1cbc3a581cf0ba60cd46d78cc71b72370c6ee8da31ba637641a48373053612842be83d70b4a13047c58858866b176c19a8e03021a2daa2edccef021a2ca219ac29b0406176c19a8e2f1c2e38ec7198e1f09820f5c8d9433585760dcc7a591a5235a0cd426c815d0212168461945db97062e2c5bc8b9b05760f5c8d245d383ea2dac5ad8b2916f2080c15d8f48839f1d8c0e785d30bb61aac36c8f771fe91aae0fa8b2516c62d9c10184c11ead176e1a785af0bb60a6c3cb86ab1bce04345ae46ab8ede0ddc649946a8bb71dbc2ed8769125224ac6c382930d561dcc2be858319d91dce672857b19c11aae3b788b701ba128466f8ee7197d176e1bb837d1991174e2d7876f0ece1da449485d30d563314661857d094222da2e9c1f50ba6176c5a58b5116a60f5c3ba46ab853616bc3b3876912561dbc6c38349169a00a4355476786ee) (ReplayFast.packedGroup 6 0x2ce1a3874f12224c640598109185902ce0848c3306ee1c842d78768815b04c46078e2f1c3238a47168e1106a21dbc2d7874f09424dac298409b8d6a286204bc31f0135024603a86a1056e193418f802509921b341f4814d0d32069c38c8e7b0bd202440458097013706a429d8224812f025c08781f3099204c40858b5116b22d3c5aa877101d612841eb8917123622dc44c84f909b5025e264813103d207443b785af012e2fc45fc8bef15d62fb4250834d2a6a14c204bc10d0ede13240988af315e22c0457784a107ae072c3908f970159024618f8075004a0adc26486cd0d321c642f085e91cf6069c0a6864d07d21a5c048837104ee07e4165824d06d2025c9a1809b05360124003856d033202cc0634097856e0dc40fc83690596087404b810f02162cec1c08b5a812f07441bb838117cd024618f8075004a0adc26486cd0d321c642f085e91cf6069c0a68697012e024420280e506d206e4a2381b101c1039601282b700ea13243668699063e39ec04b814d0e3217842f481a7012215c40d4864d07d21a5c32d81a303f20e34063c0c701c906c6126860d04fd068e13c81a30499038631b857501c102460d482b70d2e15b404841a3899204c401d81a3021e042c16e8b548347132409881d103d2057c17384a10e262fc2048c091071a07e417b8369043a04d423788d9033102460ca808b86d21f04a23808b012201241264097863e01d401284c90d9a1a6438c8e7b034e053404b40e581ca043457d8af32b4e2bc2072cbf117ee569c5f740c7833a0654087810b16a22d5cad38b4e812f17842f482b70c9a13241f486970ada025a04dc2b70d2e06c407f40978cb60814010832901ca031c04b809b0c5a097a04bc1a3012e16a40e5891f25e9068e12f810d1bb2068c6dc425f97422e0c0d1c4c107ae48d2063c32901ca031c0d18ba5021a37720d1c0970396244498c92f5021a0c0a063c32901363a8203ac2b70c9a00cc34b865b063e00941d387150e36068c36885e90bc215141f48a190d3a1b942b68205004201d41b481f906e2031c12f83298af616142c18e6484bf039412f809b012e072c48893190eca4bd4086871f060716bc5ce409786062d545ab8b4f0982025c16e430383ea0be42e484a125ea36cc6cb8db5124a130408e94b685f31dbc0af93450b52375204dc2f9013607d408686ad094236da04dcb9f01362e8c5c084c1012e057a17cc5a90b5e3a4212fc25f05e718b45d5425f8ee2097c5ad8ddd1bb236e46d181f50942047444f425f8d5204345d08ba5170613041eb923281cb03946e1810d171503960728dc1021a2e22072c0e51b7e04345c340e58b521c7c97a8923124a4dac3ef874d03960e646de8b511b3204740a840c786d207e41b8865b018e397c7318e611b7615fc2d4871f25ea0d4c48f874c818f0da40fc83710042196c12f80e5018e022c3e040e581ca3a0473f8e83172a1dc42d481f5268903961798e871d1e2e6c7018dd30b4a1dc40fa82fb023a0392179c5af02be4bd40fa839d12462e5c5cc936b0e3e1d3212fc57d0b123a120b1c1f103ea2c5203ac2b70d2e19342f485e10ada081401083e90cb6269c0b1825f05960e241b8807505e630846168c33066a306a179c1d103d216bc0af92f5124a1f7c17384a118022bcc4d28bba85cf2bc40868bee84bf097c7c781d103d20b9c1dd8bf109422fba12fc2f315ee30846168c33183607d419a4163856e1a5c32685e90bc215b410283e902c60dc413a82cb268603fc12f82f385e60dcc1bb8e0285e738bc1be8de684bf0dc416582770092001c14d8199044a0a0413a8269044e1fb419485810f0e097a0b1c2b70bd217842b6869702c606c49a187fa85bb2d445a7833516b506c664b827482c719344d3865b0362193415b82050bc2196c0b1815d0092001c009801504fe4d0c1ae80b3021e2eca14dc005009108161268c9704ed058e102810f02c6042c5a8416383e6058c0af8ddd1bc62b0c2d2877106b20ee20b1c4a102c5081608786aa83d31d2c5fa41d1960604345fd41b1826206c40e88c21185a30cc063815e83a304c40e885db1b9907460d885d302122e6c5398b7b0952057a0d8c1f703e62a2a0b1cdb9157e12940afc5af0d5904c6098815f0b0a161c612415f826230842c68e608263160c2c4858b1861031e25084a5159d026e5c484a1170101d60f881f51f1e2c52019c2b70d2e18dc32d831f004a1814098864d00ea1b341d387150e360efc2f485e10a5200cc04d856d0ade1d8c061c3370e71026e007800d01360da49a483c7065607e204dc6d1001e181436683d1001a269c04d80c31f1e031c504810d1311031e0078009001a031c0af92f50d5a248c9b58163039628942508a2e82c727f425089fe82bf0dc41bb8383059606c2061c00f0012003450f8a291482291451e8c5909421c7c39a4075856e04c432683d107a61a5c012854b269a058c16e85df0b1e01d418f800d001e1c6404d8c990185031e2d485b7136d030e007800d03260c7c38c82a704d20f24113827504ee0b2c0638205101e16043c6409b871a0b2c0cc82f503d101d615b869702620c7c2a5871905ba177c007860507a618dc3798ddf00ea4b4c09e809b0d020e3c06082750ff5026e1e980c3091901d616e83d3063e152c38c8605056e1a5c09886f31bbe045c012858f054e)) (q (ReplayFast.packedGroup 6 0x434354809701c902fe06381ed068a16bc05f92f5124624949b5889d026a3014268850a818f050c0a0810503d502fe1c1837d0ece31c416d81ed03060502048c0750a96154c18f87150da2023405685e10122196c10e828d051e02fc1be80e1021224945ac884505f60ba408b811f03da2c7a05fce0116d204346d040ad80ea154c2a584d5063e1c5404680750a9e154c2a585450a521dc40568b9b17062d6c2c286a90396246c0598ee708022e4c2d683f509363eac45b40ad863e1c5404680bf012201d42a7854b1c9e14a42f085e90cb63b9c73880ad1d0e18fc2b640ad893616b40fa87710afe215444280ac817f07d43b8831f0e2a1b4403a854f0a5217842f48585021a347c6dc835701663b9c6e585ad07ea126c298885526d6226c3a685070e3a13042b68ddc81670c7c38a809181fe0892046c0750aa6152c2a2808d017e3a0a046c0750a9e154c2a585450a5217842f4865b019202340d18e80811b196c03a85e90bc214a42a2854b0aa6153c06481f50ede1b4406e808d050206c40638d451b9a02cc1498305109e4c6497a87650b6e1c743908ca9012238a20d8c0750a8a152c06e81f50da214a42f085e90cb616140868d1506ae0a4c0d885c90b6e0be463d81b90e9a247c3b241b98e3a1c840488da8836301d42a281f50ede1b4432d92f51256361c17f8d9f01ff1b9450c408d83ea1dbc32d808d0b0a04346d98d5b1dce371c2d9849b268902360fa876f0cb6031c6a28dcd1c9a35f41828ee71cde16cc24d92f70d5a24ac2c4858d1b0e3974616829d15b60234147941881bb0df41c080dd021a37fc10e8d7c81bb367c10e8d5a81931dbc5ca8b5516fa2e7c0e585851222246c98c80c9072e0e0406e8b451dce2e3a064c6d125ea1d942db85a90e3a1c8458b8b9d16e602460c5857080770adc34b803300ea153c2a9854b0a8a14a42f080410c6e196c18f80250e120534048803b017e03fc5aa8b7d173e072c2c2891112364c640d88ee701362d140648b9c83631dbc3408b8f051a0a3c06e81f103ee2c5c53a93f927fe07b207fc6a1017e196c07f81a3821a375a07fc1f50ede14a42c2810d1a2a36cc1ab81351222246c98c80dd1b8e3b9c04d8d5b1baa03261c085a90e3e1da205fcdd9021a2e8201dc025063e00cc02082b70d2e01d42a2854b0aa6153c38480910bc2053431b86570896101435085290bd2196c37a868300763b9c10e828d051e07e41a280c901ca068c05f856d1d4102fe0fa87710b0a04d408680ff1236372c2d680be834707e41a28109034606c42b68e0683631dbc0fa8585026a043448d80dd1b35068e0868d9682131b641be82ff023a038442382e881cb03940848911026a15b45d141358b0a1d3a084d31901c215b45b340e58ada2e92070c6d9039d03260fc83450af6130404b82f30ede03245c08b6917221b641fa924c819303240868db70a123722064c117023604740f68c8a812f1694260857b044e1dc44af891712364dac44c84db01ca03fc08488b70a623e8c1fa8b92807718dc32b844b0a52196c113846f044a026c04b857b0982169406480e10ee2257c48b891b1132136c07280ff021222dc01d82991fb90426205841b249103fe6dc810d170503963b885a50e3e3f9c9279277116e104c30d942b26a1038607080e5078e35b2072cd611a3a093c6d640e181c2043407283c7021e2c02072cb49049e2dda070c10d166d03261a281f9070a0324070834f068e34ba070c0c91a3a0d246d640c986ae0d4c1a68d0a812f025c064835706a6345a064cd4f069e376a04bcd6b0b0a1d3c48893191062025c6ae8ddd1a2e0e041498285014a15d204bc10d168e2e941c085af0ed21c845ba83c7021e2bea048c2b70d2e17840a684050d4214a42f4865b012e087404d80b3018e02446a38b971d0a373c7438d7f03ea1dc418285af07020a4c6c383c5123a07bc07583c7185d031e0638d49069e3742063c35706a6344a048c0c703ea0242063cb9b01922e62048c6a1018e352c7478dd31b0a1dc44af8305052624746c3837106fe0bdc0488cac818f169415b86970cb603246a48dd11b060c141c08293042238b41e380c68193169415b86a10d2e196c38f895f12224c6467a876906e20e0417b8c6f012304d404840b39d0235146e68e83172a35f473f835703ea0c141c082930b521c7c1e2409b8bc252fa048c2b70d2e11bc31b86570bd2026c048824c813717a42ba860d01924ba42334097856e1a5c31b865726860894773828d03f20d1404b824d013602cc9fc81ed020a0502059c405028602cc6d88dc51b3a30146e983f50db24522059c021016603fc033808d0ada0384182808b02a21f749b581091862257c61740e197362dec5c68b1515ee2e5c3b788e681670124009801708cd02b61fa849b08e9026e7408e83172a393473781f5093625842b68e7e812f18dc32b80919c16511c233408b823604746424075863e022a020c033056e1a5c18f804100ea14a4045c4931c6e1c62020c31f008238dc1df4075856e19340198697063e009403a86a10122026c36686990e3239ec2f481a70116025c09880ad1ba236ec5a98db11b9a2fcc3b883590e9e07d4250891b116e16bc6e940ad8c9a02b45cd8b9916f62bdc5ca8b8516e21dbc39085af09420222056c2b70c9a04c434b865b015a02cc063c1091861) (q (ReplayFast.packedGroup 6 0xda61e78f7886c7016c86d435991da3abc98443578852535a1a9c31d28250d468ff834f8abe48221a6c225266e4a641d682f686931bdc28082e310e64c1a1a3c5a7298a17da1a2c25d04ae518219ad141020a461a195c635245d0ca616292bd26ed0c6ea8c81f886134d0c75382df044e1992182cec929d50c0e162947485ff4bac3e595048217042c15f42fb80b64b6217cc2c7040d0bce36486cd0a965002174c6f7111e33ea124d341028909160f68249048a07e2173c00b02810b7617a8144859718dc0fd84e308b61a3c32842b9802e4d4c21682b30a5e100a159c26f25f9081e114820683cb0e040f2429d8bc61ffa14dc05707b10a5602d855a85270f3c2ae40c980ba0322142c30f0b3909fe214849e84bf205c43c4085820a02120c7c5e3031d093e1e5877e822304447054049862e0122019c61f006508462db8728840b005c9a342038c6612fa0fec05b0b9504fe082813e83eb18ec9ab40f9895e03e20f9c015268d06a618881a883e3121c20141ef8e0e1a6436383672a8507b6168875b05b107ae707846304f605aca238079261e04420dcc6070d6619420dbc4bd0086514a092d42304410446557801d07e24ff43e286590cae18dc03c40af879e06da053c007012101a6446931709fe01a40de8149024501a605781eb112a0f3c001888d251e13fc814888b0f8e4c5c3d1800700160524092812305be2f44204932d1c1e132408895050446089c01580d9014e01a406890770e0a06e20f5c88d251e4b52057c88d251e4b5444a83cf0006223494784ff262e1e8c0a48125024607ac0f680af1cb507b603590e483d70b7c00580d101b2113a0f4c00b051e035a0e8c00723620edc91341cf8b22072e2dd856c838f017419687d5252d06e683582c520d906c62df8678834f12c434041a3858e1f620d0cf110cad062e95a82c7034220da0b1c50f03f5054626884d923d505362678ad08297104432341358ea6030a098c7570e7104ae15c948e823f12ec313411d8992009a08dc2c52a450466160810baa1220fa076c05d124103a61e7925c8163192c33d408f8ad607ea025c5bd0712062c0f54049855e4caa014d0e500d643f2013cd6f029a047434d87510d8e18e41e983d10346009c024873d005213b402583ad0e8102262f485f108cd012e18d869b089a1af437987190bd21f82024c8a3023500a608e81a300520e243a04029804e1a6c3a8814d0d8e0c6c08e81a300120d8c31c871d00524c3402481b30ca204c415981f9089a25641b886bd0aaa022472981a72842012c368865b08de506423480a5011e29144d989ef13a216dc14a81e4811f023c4c689911342264c29984a10e69023e1e883d3011e067c97d84cf21421604569408f811e460c971917e811f133c8ce918b081e16040a54089801e1a6c3a886c7027a047c51d8997021625ea024c31b00520f4435e80418b2215bc2f1846680530d8c13d82d2804f053408e869b0ea21b1c18d94890d361d4431c8739023a01243268751034605341b1869b0d8e187c0b581b302620c6c15981f90c3a1a4c346870f2a5e003c350871d071211341c386bd011e15bc2d185b90b760514044813526de009c3a38911122e4ecc3ef8029136a27c4506894b008225ea047c00f07a60c6c2ef8eb30a3a04d40a294190726009c3a38911122e4ecc3ef8029136a27c4506894b149625ec2db8041823250ea014c2030a5a010486080b10ed600a41848150804f289453089f913b6283c5248985004e03a2024c69b0ea204741e886390ca20124076816b0c5212d423385910d7901263a886390ca21a6c363870f07a204740a6831b03620124314843d011e09d423385912b15023e34d87510d8e18e4328814d023a1c3c0d880490c5210f40b1800f00120d8c1d6827f08ca023c02386bd0e7211340444049823a1d4431c86510d361b1c387800f00120534311930d08ca117404783bd02c6012435e812b011106c631c8651036218a40fe8c390e7106c61e883d3096a11020d1c7510c721a6c363814d0636047439c833904ee52220c1c2a30e71037e06f8696823b1a6c3a886c70c72194c0a6831b023a1ce41ad838508f608bc11041638a8a1af40afc5910b7207ea09ac00d01ae03441558958823f0f4c2a294a10d79047631c87510d36053434487388237153c21f40b1919629c453280b114d502262a98393028a16f40fd40418082047c08e8b13161e2b8c09a8b1e808332740af85b1023601045af8b6116d21dbc24d808882bf320c6408c8b026b16b424d8771011104ae31c87510d361af42b58739021b0d6c97f4109853e129c34540ff9cf24ad2072c1c70a360bd47cc86230de1038617882ed03f1037643188931acd032642883330fa9031e20c88e50d6102fe02f80f3293502ce282814908323fbc0e240ad8b262b3204bc3cd07f1024621585d4811b1d441f68c3702561942045c0d11cb2034a03ac38f1fad01065b5811f164100ee01d913f099e456201dc4d109b244f2019c0250dea1a0c18f82b70d2e196c31b8033008201d42f485e10a5215142a585530a9e00ec38a86d1011a02b42d78405012202cc773821d051a0a3c2ab86570896031c0f6809702c6022c5b18b8d16f62c5407083f5023e249444e850c811704240458df9190a37c41c1849b07ea057c8a387452295025e0fc8345017e) (ReplayFast.packedGroup 6 0xd1e1e783cd247a0d1c0338404868f0f3c1a383cd247a0f2c20d842908be0eba1a3c3cf079a48f4033840686830b7c33340c9833e0322183c97f130e198c4b242d594be27d43318a5483e308a44a191c8837f0b8c28841b5a2a6052482c41b1ab22182c952416391f61f5cac8415f8796106c00d801701d505562f585f109ca053e21383e9095a4bf2073c51502c502ae1f88341265901ce0df830680cf154c2a281b5079e0f34033845f08c6116c0af81fb0b4614542df85c124ba429c039925b080610ac2168de124ae4e6482986f7146e293452f89bb029e28fc24b857b13ea15849f788a712a2221c07380ab08ed01ce2a281b500ce116c22f81fb0b7e100c1e78545036a019c22d845f03f6145c8a6851524ba118c276842b085a3784829807302aa1b3c16191ff05c60af441c93172b2105562a281b500ce116c22f81fb079e10ac92b851524ba057c2df86bd24be01cc0a786f908c637843508fb71f66168c1e586490c8606c492c8761147229445218a590af6127444b84da829f0f3c5268a5f0e3e1d8452e92590c924f5a039cdfd28020c7c11140678a8a019c1f4842b081238fc3ca83cf20a6495c8e4822900e6496c47688090f4622d49528619229a1bdc28d925c80e715141e7879520a6019c1f4842b24ae38fc8e4822907e2006c85384270812009c92f80730b7215b42ca815524ba053c92c8761146227744cf80f700de25520aac545079e146c8a692a519765292039c545079e019c013925f0f2a414c1f4842b24ae38fc8e4822907e2006c8538427036a00042fe80730a3614548a68ebd03f605243ac826d05aa25f4391898280e715141e78067004e497c3ca905307d210ac92b8e3f239208a47db8fb307e2006c2048073079649740a792590ec228c451c89dd14a2290c24c91250afa169c4c384510a6e53120a7c3cf2392414c8ff93771012129c3d180eb005d019e2a2879507920f3c1bd83ed084e11cc82980670746145492e85170d7a45340aa925f029225f44c3871f0ec2260c92c86371055019e0f880670a8a0dec1f6842708e601cc1e784ed24b60d1c0a7839b077e088a0a7c3cf0856495c3ca90531f6e3ecc033840909920f2c1e68a4d146e28b42be85a7093217dc43d887d110a215c23a865b03d64724114861911a2053c29f43478a8a0dec1f6842b079e495c3ca90531f6e3ecc213847300e606d41e586fb0dee497428d8515229a07ec2bc8155029225d44b8897d09320d1a0f8c54506f60fb42138473085601cc3ca81b507920f3c1f28185096607ec2bc859b214e414c92b925b0a9e1bdc92e851b0e7645340aa8111029252544ab81f112e1153e1e583cf149a28dc516899d0b4e1264228819f277a21ea259c54507960f3c1e685a30a2a4974853905324ae496c37b8a4d14be28dc516857d0932125c22889f510f64fbc442895101b611da1f2c54506f60fb421584090f2a0f9224bc3cf050211bc335925887cb13241e483cf214e4724829925724b608a416688ed1012203c3d187cd005e4a9496080eb229a0cfc8c8437b80e615141f2840280e715141ff83ed1c1e0fa42a784b106f612cc24b85eb07960f3c2ad89451262162c22888811236429c0da807309c9156e2a283ff1c1e153c23f879501d70f3c853905301b643f2039c6a1079201cc075893b12a61914415454f8a8a0ffc1f484c927fa383c1f685bf08d21e540da83cf08e60e8c0fd859b214e4724829925b059a515c003800500020f3c404880f0f6a1f34a8292c1229a46440c9935f037a43f406d80b48a8b0f3c1e6923c860f0cb4183454384ee135432b8367043514466518f2086f70dec788865883e301bc49641b5879e0f3491e85530a82150c1f4932d002e001c0028e0f0a8e15142f085e9079e1444829914d029225dc4c081f1036a15b4385863924b61a8c2a78982836b06f41e7897d094646440da816112ad07c62a28547079e154c2a18541265a14448a6801720a605244c083ef2392143c92e84ed0246256c3e892bb0ab6496c013925f130e1d8436a925912d607c47ed455b879e1bdc476946524ad154e1e5841a8a9f1cbc1f342ab8af60112094c33f00c6125406882ab0251152e97c8acb075d14ee3cf9281127914be28881fa8a53564496f93088a1b131c96f95908a17165c2714509a5ae3b3a283c289187607e227cc403080e145c4b644eb858a52aa270c007001607e464a83c089ab08c411981f8897f08c411983c109730b440fc44b584da015c40887931ce9129e998842b03e112960798842893f0e6c18a85390809124e22993851ca1113e34d87530d9101c600a821680db01b45458071184101b6036807315a910fe7109281283510f68d49169239205a4893441b879e4892209c40f1279102e9d386b0880316fc06843f98c6a42c21fac4cd0a0202ba1ecc2071aca40a21ebc05b0c8d05e61148178878b391ca728cfa82330cb408c4239847213aa1ddcf1103310ee62388cf304050e9e27e839d89a202ba1ccc4ff024d0dce06e85fe860310443f841bb8d5e0dcc18081ba872f0c5c4ac4393807e04f206bc06301ad00de01b84bd020503f625c80fc87131b3432b84c91ee90e0e31b8d908703231417c437d847a08821bcc0570f1d0dde1e58ca686e31d5c329436f9aee2b84335890886d313441b4415386a6054a1b6d3ed29d5)))) (q (q (ReplayFast.packedGroup 6 0x146a0a7d2f908564aa48cc83d11e4a466c8ba82c5029e465431b868d100e1c0c0dc845f08f9053e00080910036421497c8469255216fc276842b2322196c15684c9029e0fa4248845f0a96448402b832f0f150ab62618e9b111a0b7c46a946f0449037e97c92a90b7e10ac11094730c560ab433a84b101be0e8c298c45f07d113968b491810a6213922a9c4111961153e07086ec8a8b4644295c52b22e914c60008531044e146a298d1911f32448429891970a7e462427f94b88a7f464406e880f107e14de5df91748a633e648908531231214fc29b91928a7f216c8c8453780023e64890919109fe1c1c3158409254d14c68c8822305be561c8ba452f848210d47b8452b899a0b1ca6f8a0689cb45a427280010a374e248ba451180024dc2284c4fd1dd105b67b8816d054113960009191233213948cb92bf14664b3c95194a91ace4622272c001044e13948cd8509205614448ca8ea704424334140805b251a0cbc8ba451180021d8495f88c111f2235c2889193044e0884111828105be19b2288c0012322199c16f954709da13f427491888a1313948cd82270452464c28491951ee2102475390cd05421a3431b9191127a46241e981b908964ada284c0012322230446b850909da13f48c482212a96101a284c001279e551a272d1911e4a009c8c484db89922b42269c007080a0acc28a84d2896713f420c92852051129ea23858082f313f40bc449d858a133c74d4245a322037441f8f2083db07b412281f90d2a4d3a1b9c00106e512662679190892f13f423bc41108eb133c7c6445588220d2a228c051002110b6000885d1e51106e000954c87db0b1c8ba43e5854246521e7c0010ef50f360f782d32a85092e000824a87972f3436f43c9800217921bfc63523350dee319919486ab00740484347957a466a17dc28300020bea190c2c51f110c1e258803285d312b430742d5a1fe4984238923e853f286c44a42678bc2056a0ffc35b067907c63af865082af17c40ab415fa886066a075d44326c5038e444879d28b103662df81fa816f000439340a98b7e14bc246409f8c66019a03bc4d50431019e000878e805f1bac8b586f2800301dc1e583cf079a48f420d809f01c602dc8e493fd085a109c0008067036e03dc6b881ea80030f3c1e5841b079a48f403b80e3016e47249fe842d20a6102492b809f01b202a400085fd155e07c4134802f04c64a2c3d240e38796106c1e783cd06f648f205bc3cf0796106c1e6923d00ee1e541e79257013e03641e5841b079a48f40548077000217f4829822901c609a413690a71c1e019c20484270bf600bc98787a524be4a2c133832f23fd027e1e783cb08360f3491e8077013e019c9a992a920a6495c05b91c901c609a413690a700be35ca071c0a9000217f42848262816f0f3c04f83cd247a019c6b880770796106c9a99053015200042fe93fd081202dc1138079017a09a413c826310421e8c26a828b283a4a948a640bda61e044205bc3cb1286106a04fc3cf0796106c1e6923d013e232482990fd1f6e02a403b80672552495c0f889c11396274c49b815f01d6038c06d83ed07e21154204842710f6220443e888511d202dca1184070aca0a7c24889d51042168c2be87a30a6200c205bc0a913820f3432d85d913b23b9c4e7832108e9027e1e783cb08360f3491e80a900ee00042fe822700ce11449a992a90812414c92b809f0d0601e405b861702be03ac46686372516098c1348444813f027c1e783cd247a01dc1e5841b00ce4aa492b935320a611442138409044e02a400085fd0c6e1954134804904c6208440f87a3257602f40178ecf051a03ac1e091c8813f0f3c1e5841b079a48f4033935320a61144204822721fa027c0f580eb1d7207fa04fc3cf00ee0f3491e83cb0836019c954925726a6414c2288409044e43f48e4840708d207fc0af80eb053e207c95d8ecf04d219649a585a1013d0a7e1e780a900ee00042fe826704c609a4987934b24be0ccc8c841ff81521ecc3b64161849a0eac9fd40e986620afa054c0a90a8902d69fe8e3f040a1c142a4844681530a0411083cf00ee154c033935320a64aa492b8407080a10a405483af0502089416f822702c202d48928307029245340e191ff01d2500433282d523921bdc71f84df24b502a6140822500ce101420380a9079e43f2054c0b50cb602947e781b703fe198c4aa80a9137d07fe0b0894f015226e20b0c0670502088405a865b079e0f3403c83e4816b0f2c1e780b5244903f62ef85e109c902d62a2806705020dec2028427016a0f3c92c80bd879e01dc9a99053080e08841128483044e0b7c8ff8665239238fc26483a324b60b2479080bd1072453445a88f503860ba492e40c984da032205ac3cf24ad00b6016814480ef0f3c1e6923d00ee0dec2a9407780ce0f3c1e6923d0aa64d4c2a98463079e414c92b8067079a48f41a380fd01d602d411380770d064f8c05bc617131e00ba05ac3cf0792154a03bc34701fa019c07589490aa611441f089470a560f8c204894f079e429c829925721fa3edc7d983cd247a112c1e58001044e00bc3d787a50f520a7c3d887b711a201dc30c858706aa101c23481ff016a02dc4a685ab06fe05842b188ab114a361c44c86fd09b511461e78067079a0f96202923c879307c449b439b88c6427a1bdc0672551) (q (ReplayFast.packedGroup 6 0xd1e00092b0861b13f444842459ee222c41c1420580021e320bcc00125710396072862f068e09141bd8205068e091417a912123220c348c4817901ca18bc34e84f51c82464a186c3471cfa09168cc820505be03943179191048a399c8cb9175061a464c190c4d10592478a186c70502f109168cc918106420c348cb820523220b7c8c99181078a45d427e824523110c368cc9181064205e4072862f0d3607cc1f39189061a1592190c17901ca18bc8c8845707d64cec815919722ea1334190918909fa23da190c20505be0912102c0e50c5e0d1c102832106f746041e8930a864305e4072862f040a0d1c34e84f523260c848c4840f0a8a46542ab934309da0f5c8664321840a39f41a34205868e05e4072862f232246641909181040a399c815919706f646241bf91931fda12ca1bfc347064246041bd918902f203948c8919909fa18bc8ba8e67232e08dc9e78ea286f705e41a380e50c5e250c9888225046608c42a29195051a07e413b87571c16195c32986891dce0e840e64321a322466419091930ac60c848c9817901ca18bc8c883d304464cec1138235232e54ec8154321a62205e60bc80e506fe039419083d1101505e60bc918923220dec8cb919907ca0b7c1f6919309fa33ec29d88fa82f345d41f6919323320f9416f837b232e0c848b482c7057a20e441b88f5257633ec17c817887db46641bd832122d2146c8c49175232213f41f282df06f63a8c8cb43e5800245a41bd91970446089c8ba82c70a8a46549a190cd00b64a7a1bdc0e506fe03943178e6706410d1e1bf80e4864345a48c89181068e0dec8c48321232e13341f683e505be0bd48ba9121058e13fc74d43eda30246441909197099a45a41a3837b2312464c2078e3522423e64113946922e90f968c884cd06f64624333902b15be219440888410a6d0c868b49181068e0dec8c4919106420b7c17a9175224213fc24e4321a2d246041a383cb23260dec8c4919100d6088c113917507ca13b427f9121064205021f2d1890da646421e5c6990e0e1bb21bdc53f094e465a1a3d191230245a48cc837b05be0d1c8cb84cd07ca462427e834b08aa56341e28409205622348c9824111ea0f2a1f2d1972332464424f83e52326037447883ed28f90f968c883e5044e14aa1f2c54507c90d1e8cc837b2302129c8c4919109fa0b7c27283468acb464427e80e50c6a237c08e919a89cb464427e84e5205609042a291951d4e433402d864708123dc22a2c63301c913968c884fd01ca142443692cf11f2131c37085550e4a1af48cd437ba30245a48c88223044e0dec8cb854523120d2c22a840f205609048c9437ba3224604272919306f6158e8c4856189fa1b4a1bdd169230213941118227232208941bd91750ac2448417195868ac34644035855d0643051c26783208abb04f49c6814086f703948f2837a89cb4644333902b094e125c8c444a781ca18bc1e9933b06fd0d1e3699192842709dc7898e0a81cb00048ba92bf255e03943c7414f83d618dc79d40e58426053c1e880e50e76466c25382c32abd084e8cc8213068e4622228c41912790d1e8c880e5029e0c4e00e82ac842700048cc814f01ca250c11382372326084c8cb8453081208ee18993fc842746648c891750426448428082e300024484072814f03e640ac00e83d1020e11447b94213829e03944a1823722ea08cc0bd821305be0bbc26a84bf05a24214705844f04d20d1a109d17500024afc957822505020394792919b065e4a3415f82c3094d053e8c0800101ca053c10991890476464c0f9902b08224644035885b293e231c89084ed0f5612667cc82f50282089c48a423b83e640ac2089191046e12647cc8ccf2241084e00091910bfe133ca6f414f800246448cc814f232e133495f92cf042656348c44213800246448cc814f232e28cc95188c70f264afc45d84cd00d603941e9821323260b947d4902b058600546bc8faf00220a04134805104c5084e988849f0fe210247dc414fa3224664072814f231213f4109949f2325084e8c88457092e40aa0a7c00101ca46448cc81f32056053c8c9841d0d49053e07281f320560f4c8c8823726220b7c6b7919b029e0c5417582a1224246540b1c50102c5053e11b9311272e0e2c8ba83d31ade466c16f8277042a0a5c161847b03f20af4313931d10721bd48ca88f50db9039600091910bfe21bc95f92cf09ca039481582b9002e46240a7843f2241053e000917522d2053c7cc822727110396000917522d203948c9822927110396000916909ca053c109919701ca462495f88c7259e204411d91211f32089c476423ba7924642072c07f2056464495480e509da4484166930909a205d60ba888a8427053c27280df23121c1c34c83d12322084c8cd86ed05be0bd48ba912129d620fc11d855b89fe06e211dc58123ad037e38386992552037c21785150476153c1d181ee82f313b49a9902a829f00048c8919922d2053c8cb855b2326231c40886f709ca15748c481792056005c156455d857240ac11488ec8ab745a40a7919723224664272851b23121ac429dc8932951146e8cb9191255210ac2768359044e088c24f862a855b13f429d414f800246640a79189232213f4272878f0a76006c2c041b98036118c7c9416382c6532a0a7c4e522d2053c8c9800122d2139415c902b0452) (ReplayFast.packedGroup 6 0x1b44027852f07a6489c162841b178618bc19588f30c0e1a6c2eb46238c661d0a2ebc6fb1f5248aa297c0fb01ca0f4c91291c91832063485380570c464964297925d0c7e1d3c92f452f81f603948e4862324b2175c8e483d301f6039460c818d214e188c92c852f24ae015c8e4874f24be1a6c92d82c7178623cc8ee462387a630640c68623214d0996136826489f30cbc3c34303858e15c20efc2c90195062e0318905080e03440ef94b281f70ae407d818b07a61a2c317930b0f01062e07d9207009e48040c581f32351062e07d91e903161a2c3c086332406392490284cd01ba1bdc47882cd0d5d04ce34e877481f71a2c0c580fb02660c0c17e44359df20afa181c0dd107e30fa17ec62f07a6181c31a81f323a61a6c8e74133831605a40ae843509f238740c58169086a0bf431783d30c0e18cc31a818b2a321d0c60a837d0eca1a7c3ad81332162133c181476585fa0f4c303818b0d361d5c09990ad0fb2133ca3a4743a38e4fca21ac6352ab2455c724959322a503ee3178719086a0f9c195832d0d361a74915922d01f60b1c95a9227106e1bdc4598e24809f013c07d471983e646c227cc0dd107e209221ad4e9086913a631a9270890f121c38c44358b1248a20c5d1ff086a0f4c27c862f0c0e07cc8e4852f24ae53a4abf957d065a13a434d925d24b6167437b80ff229a062c1369519182a0bf43a18133214d13e60f9841b239113a61e985651c6e496a21ad2590c66160c8ff4173858a1d92027c4e9086a51040278666826709d427c865681f713a421a94410a5e3f6433382411fd204cc07d81728f1306bc0cc44d78c66567c914404f84823fa426b804e8f0f295c2534785a7e61e0e38180668f0318d490442438c6a49ca038c24300e11dfe02b874e8efb0bdc0ee819a818b015c857404f818a013a359c6b307b91dee3b089088eef18d410282588eeb0f4ca94460b8c6a182a18bd447062e05aa3b9c53f10c90db62c9883f06d91dc602d820489d7482427590b084070ccc101476f86f2424a3b6d503241117fe2ff82c08ed7016c3a947698d2e480a3b3c2c501d11d9615f8763a55e0fb23acc5390c4d1d4e31a86148e9f18d43a746238c66188a3a7c26d1d2e0b7c55e474d8c6a14423a5d55b08351d1e8d490cf23a61d1619782fa8e6b339c8ea472999ce019a0b0c12f02c2088a393c589220116b60a485ac8e4b55741e2437d83f20a241be472388122b5a35ac2c701950c5e18b944d05ad096641f8827065e099415f826904b1023600d808c82a30f540a8429d8bc20a72281c6b5225110362588502872f18e420642a985520e5a29bd0bd0a6e403a182c281255e0c12390c2050aa11c7e25a84a68e3318ec34046e58dca506a23fc47f25f91c5608280e48e270cb407240f581ea033a388c14900551c3e3478466811b18e404646e1883a146c95186e08e1b04a4a59470b802603cc754470380ba039237ec0630dd51bee26484d1004e48aa372c4090dc91be639d922c8de7475c41f415182a2133c906459b8ea24a1a2a5ce6b08560f4403181d70a9615a4251898b0b360fa2336d2a315bd176628492068253075c09445a5a126515c902457d8536424a279c68d0c72009c3a884c909e61942296c66d259503fe16380fe8943176471044379c1e118c21b8d9287bf0114407430b8aaa0c2a022c86311260f7c1ee84c3098a16942be852d09420112375c3d125d108466bd82108dcb13240ea41a78c76069c11545738aca49a207dc013288213a42b985bf01f61242370c7f107ba047492146dd8d3a094236cc3230dab1a6ca7646d3804e490a363c63306f11afea0f851a8d6b01ac89146b390c61512356c63323dd1aae02b90688d5311a435c457f8c6615fa353d58d25024e6a352c4cd2b191a8e0ac94d28b97172c26246978a7e161a345c05d00cd0236231808c8bdb17b401345d585c61752336c205104d0c7e376831f0499046e08d85788c2b0cbc30a83c8868f0b8c1a3466b85c60f22331c68d0ca519268eb85448c8b13240f74643850e4c52249c69b29da0c8c24944f988ca13e231ec2c70c5b08145db42e5899e0b92311c4b50b0d187e29f95748c3b039c375461ba3ae4cf230ad3ed0b25183e16385788c1b129c40883ed255e2efa20dc2c50835156623485588c170cbc2c944f988fa13e22ffc205107d17f610288fa8bf70b8c2cb45f780a2019a2f2c8b507410be617c8811094d178e19785db840a4ec22ecc8e12549175616283ce8ba71e4c25345cba59e12ca2e4c2c50579170695183e48b6f000c4324493804e13241eb8c272516112c47182648003000424940cb8002032a275c00109d516c600088528b5f0004a03437980020de22d6c0010ef916a60008cb48b47000479542ff80020bfa2d0c0010d4d154600085508b3b00043c544538002114a14dc0010535165e0008f448b270004946458d80021e0a2c5c0012a25162600094f48b0f0004653458580021f0a2c1c001251115fe0009372852b000414a457b8002335a2bcc001253915c600094aa8acb000441645638002524a2a2c00128f514fe0008f6e8a7700047af453780023dca295c0010f01146e000882289cb00043c244b380024baa253c001118d0fb600092be87cb000451943d7800223021e2c0010bfd0e8600088be80070004001437f800235a21bdc0012565))) (q (ReplayFast.packedGroup 6 0xa0416f821d05ee0c5431485e38b72178c0b1d22923d244ec9168163208916e62dc922e8c5320a431584090afa17fc310c32f29d635dc41c92ab018917fe14d90b084cf190c03181d72672099c375866707fb0b7c0cd855507fa178e2dc83c9029b053490345b9aa9e48221fed22f23d24d9427e922c84cf075c1fe877d04ce04f2286c643044a4cdc7f483fd0a1e1d2475981cb08410ff603181d7005a0bf40cd40d381a647221a3c4ff0a19034e0b885b5007e46a40b8948d26860b7c14780d3079246f48ef8e41225d00fe14793371d4e4d0c031834d12ba00fc09fc50f05ee1d24244838d068d00fe03181d70336033c1fe803f027d0d36753828f00c64a641a682b51e7d16d614794d281a7018c41486fd06da034c234877517d6025c80f42d39d4e0a3c03188290dfa0b4c1a645b189fe56422c6c2c50b19099602b82648b5318d490b459d8eb218a22cdc039033d162e1a68c7d0516033407540d384424a6415a80d28aa307740668c86825b13f4096451d881e104482a450f9e62035a24ac2d10d990f1e13b8654863f30e419e419b83360f1c0c940eb867a03aa17ec3fd0ada178404242e983ae018c55c8621032500b62ef85e90a3a00b20dcc65b03710ade203818f2965049609282b7285106e60dc8697219d06e68d4831f006346a41dc80310371071e16482fe83734724acb91b0813f018c0eb8c3b15720bf414382a2806300c41dc91c902ba18cc04f8057211e20a405394d123961b7479291d10526473a0d9c33b06ba22a20cfc1d705ea0b7461d85b482df13447bd40e980ae13ea018c3b901f600c206fd43705d100c68d480df006247248e980e5219e0164198855f0ac654242598895107e1fac074943881bf037c8d4410f8eb6195a06fd1d30062037c1dc94dd03920b6c08781b881bf472401882db23a60ee40e494dd01be20a4083810f81ca0cc470e8e3b0ec2474206fc0e5066218c440280df211e067c0e38c11050206cc11083b52219037e95484ed239e1bfc06f91d081d305bc08780e8877305c48df43a381c2143c3784377a65a51e477a94ff0d090d1e1bb842080631d1c01891c92362133c0b891bf23a6537c2a843058cd21252018d4a702ba05c48df91c92352474c07d847f065e40d4182800729a20524018908f074651e477a81fb29fe0d1a1d1c32f099232bc8e894ff0746473c7bd87c70b5100c60a480570b164b1c2ce87a3044e47442f18030860b0f4403188290022423c02b832f060a0ee21a3c34723a110f626484cd004e473a1fec5b90ada17a428e436f8c660b8c282836e82e305c438f806b23910f3619685fe86bf08fc1e640878a0a1dea00fc33f003e075c02f8ab913160d7c043833d070e033a1d2c76507f905c68e68171239106e621e91b082e305c431983a5037246c489384ff10b652e48e591cf0cce09047f4859b047e51549a7840908f61914970459b8cce3fa41c591272352474417b878723a61a6c2cd44758cce0c54120862a874b47241d28703037254348d843a58e3e11d40b8403985ea070c7cc878b025e00e41d281d7052111d6319847523a25434028805b00ae433c84781d701e6034423485b12592472a23ac4fd293e472c033805b00ae433c847847508120904489478b85ea3e6401c813c8e3f06e48d8417182e2473223bc4ed093105c60dc84770e3e46c48e490350e0605c4893471f88ee06e48d891c9206a1c0c20886470a5613b427e87a30932474223bc1b92362472481a84110e3e433c23b8ed3224d11de0dc91b123921e2c23b90348f17075c27684fd05ba47423c3c32f0ef51df60eb939f16711d964378544837347340dc91a88e9f13fc72540ad88e20a0c056431f8b1203920dcd1c90c660f4418f91cf0e9e1cec8e884fd03711d3e319837b23a50ee600d859306db015c847431f903618cc1e891d3065e0c7c00b876523a21a641dc836d219d0ee6319805b05060ee46bb84ed2ad10db600b836d224e13fc0dcc1b906f2423a1b6d1d3065e0f440e1833f05021c0c2c9431fa3a618cc1b691d1063e1d14867431f863e474a1b6d1d30c6613f41b6431f863e449c27f836d83720db4847431f8d321d3c0e182f51f320a1c18f477597d644aa3b2c32f09fa1bfc3bd83b929ba449c19f90ce86db0cbc02b91d706d90c1618284b28e9f0bd41e5437b865e0dea3a1d561094d059e20481668e3f11c402d8fb08e3311c49f4466f88e219ba353c8950d4d1b5e267832480ab015425946af88e201647d8468b899e32c2334d3ef120918b620c86468bc7102426945d784da20f20b1c2e302c51656136837e8b1f1b5c125452f85364fb42cb44fb85c619a2210c06315721df21c1c283053501f6346807d07050dde2b6859503210bf6210822085a7075c210418d858a18b20b2c431047e1a6493c87072a7a1bb421782d306ca059407381ef0b1e066207dc1f305fa47fc07d806b057247a207dc2fd23520ae41e980fb01ca063417e909306ee1e0438f437785fa47a47b48f6d23fe03ec38e8f25240a13341ef85a485fb07cc02741df89a2077a027c2b90a5e013c17e871923a20ddc86794e92b310dde1e9853f112a21941bb8d67239a38dc8e742fdaada0f4c91682c51786161c91494e90c7e4394917805b0bc5013e368852f009e175c38c91cb099e537c47883c509f60bf22ebc52f2ada) (q (ReplayFast.packedGroup 6 0x47ca034c0ed268600b4009806902ba072416d80a506a2482419981072aa204e490384fd1c6102969a182df0cb6029419682c110764a2c48780d30c6a157c40e885114b61cb427e84f704d60792069d34305be0cb41608839251e4c5c41f889301ea01748ab948d01a501a6753822726860b7c14783090f02535436d8057212601a481e86a9255901a627f80690dca06c207ad34305be13fc1cc941b037a13240f481d508d24bb2076c0ed05d200b400980f529b2032600394f709920fc4064839a81eb03b4174802d002647cc072810527e603ae19780070016450c16280eb057e427c41f84630f9a0fc42649505022a412c0ce94ee81db4fcc07682e927e600b400980f529aa001c36d80572126118c707816782ce0fc2185c4c924da075217ec4c910250ba692393f3002603b4174855b1cad0ba61bc90b0805b46fc00983b923a60ba40ae934305be004caa8802c85d34d0c16f8007235253ac41f889305d2118c1f884c928365342174d4eb107e0db48eb42b789fa13fc840426780ba14b2132c835224d07be1978264808f1324023402d805a46fa0e5c1712381067e1478165833e075c0b241b99d66072a0cfc225190e0e340b241938a021e1a0b2c06301ae033c499822082a7070c7cc8c3b050e0932023d1c30c8608fc0f781f8803f0b140754013803e004cacf92590026567c00f8047037103ae02b85d6803f007c07580128233480c90392090ec20ccc71d40ebab3e054a00fc01300c64c94acf801f0b3604649f980eb02ca03ec81e91e92262133c7459201032610243f483dd09da219493c87cf240a0b34a824193886203ec81e8405080613b41d784c311161f1ca8282c3059a149c902416590521dba075c0132b3e018c992801f0b3603ec08c956d01d60b1407d9045227648bc19782bf107e20dc3e692bb2a0a081c268922702ca48aa075d59f27e653fc414847f06ae07ec0758129858a0cbc15f8837257620fc44992af025210ac0c9877f2001064e1039583096504a620284ed0986132429840eb90520b1485880570a5d007e00980fb2b3e0f4c9f9819301d6099c0cf829d0252007c042d2070a0244c200fc01f297e0212133c405033f13b4094d4bd23d103ae031801301f620a423f81291052018c0098403090a03ac0bf85e9286e15b41f48551094503ae201840508fe20a403180fb03ae173c0758c3b076a09240cd81cf08e60fa20c9c0132b3e4fcc20d8118825310ac214812907fe02142c5412987a604a415b4119802602deacf81b9239900fe3b393b525a1004e01f801329c646fc07a91f2807f004ca7191bf083647f2009c013239255f405b40138232004c381803f03264d0c16f819f0c6a24820cfd2090de617220c9c01302a74fcc09fc703124100fe07291c302e253741479343291a0b7c01f411980260464abe87828233004c381878501ca4d0c16f80d3823202fe1a7830d240d00fe8e9912706660d1c81a85a1017e423a016d1a923a6474427e881c8027034c0318013051e4d0c75382df044e00b43758fe9007e52340a982df027e13fc0a6832b093a1e0209fd563029900fe009802d051e3fa401f402d80263a9c113934305be034c016948d027e054e33291fe827f3a9c1139343051e4cdc09f882900c6099c31a814d0c86143209fd34305be054a016c013051e4cdc9a18063005a04fa07ac32f02e502de20d91fe8027004c0698047a4b2497c8ff82c5065e02da009d3f301a6018c0098047033e03d4375814d829a0ba4900954f244d03d607a814d03260ba642d841b23d105361a9913081eb20a407a84ff029a015c849900121520b141ec419fa386018c0eb819f05ea3e642cd82dd047a0e4c28c80d109163acc256856d17d20ba214dc4192089064e9138ed320a9053629a87a30c924984734905681eb4544363907c808f03d400993f300c6011c3758193029a0bf48a791550ac244ea023c0f500264fcc023829b0326053417ec4ff0cd64994a4f922c808f20a407a93f301a613ac02382df2ae615f4318832f0c8903d60eb93f301a6018c01682fd050e03d217ec0630dd6075c61d83fd0efa2ce411183930801064e93392730ac248ba016c1d700c600b417e8ab905d2064c0d5831e8537455481184972275004e009823f27e6034c031830b0dd63fa412092c905021c2c2be829b0b710c2e00993f301a614ec140819f06160b7c11182270796099c2d88329865e0ca22dcd54f21390f2e111822710520f2c31884ff05360d64856430b833e190c8e1823f03f2018c0a988290356099c18585b1a26240f476991e8861753ac1a9883909fe4c5c9b2830b024d14ee0cf8643047e018c112822105be089c0a9882904ce143616f850d226240f48f484ff082206c2286c2df29d620e498b835309fe049c9b281bd0aaa066a1a9d54f2275099e82e91571da648ba0a9c153008f099c898903d008e424a133d4eb107220fc98b820500ae40042d8907c82a741748589157008f052402b84ff0a75004e286828b05024fcc069806304ce148c0a986eb0482199c16f82f706a611d420480130b7218840a6401381e6004c0234153850218a40a985e30bfe05360a691e88bff17fcaa7922c8bff0b8c3a5415382a620a42be85ff065e18ac318864585c603142c94631853641f2315cd77018a015c27e900120fa05245b246298516) (ReplayFast.packedGroup 6 0x42a089c00f0e7603940829559078a224c8f08ad129521324013915281db1a6c3a8873881d713fc1e286b90f3e21bc4498e21098e14cc24d85a71f063dfc15540d789fe0f143cf886f0615007e00f91ff01da007c0758ea7044e4d0c16f80d70ef2496a076c01f239103ae00f91ff003e00e60e59259006b18cc20d401f8026007c01a803901ae03ac07691f281d73a9c9a1828f0c721a748e1948d045603ac346822f08de1d5c24487370ade17a46ef802e81db035c076828f23d2481c902834b08aa103c81e8fe9240103b607688291d4e089c2c09093045a5292076c8290dfa067a06bc28f266e3a9c9a180130c721a6c50c8751026200340758069019e0ad40c14039803e46a201ac01f006a47cc9018633007248141e284a710c6224c06b91e9099a309ca288adf089644c481e80ed096a129484940d787ae4a2c414909304da16bc73994088073480c3198013004e132406b91e9022a470c089813910be04fc81e81290072480471a9130827f1e8c9478411196e0fec23b913082732b7c1ee903d081e04a49004115804e1324568920681af206c009403582e2469a00fc03501ae045400f41318d361b543a8810d04561b243478032822b3a9c113934305be004c07291bf065a0b0441f883710c64aec08a88ad2485045631c93290d361b543a8921b021a06a41c4401f8026035c0728035237e490419686330e0605e49218493243620a400f909e81af004c31c8063022a0a3c9a18ea7266e03ac03480d7019e120415a82a3033606442b494d3069a0b4c079846712320682075c28f266e3a9c9a186390d3a470c075822a822b00d400992410c663e6c7cf815d0e3a045490d83c5008a046626484cd0da5045692091bf1052163484f41138daa044c1da833a81d71a4411782a3026100e64ae811900c600e40eb8115002203ac0c84119866e0a8c0708c1681db25742e7831a818748ac91380ed245902963ab80c2806b0294184803482271b543a8833b022604fa052c01302321a7412891c3006a02940728589245205a48a882f51f3204e496495190472174411392610eae103c09f9269058e13346ac413f8c721b543a08ec2827348a438190570ae632840d986d482271d5c36a835b05b1029600981190d3a094401a811302520534052412992ba470c34e8639047e0a8c09881f8814b057438e80a5025218cc930840f1c6a50bcaac84ed03ae0b72094c3c519663eec7df8044814b48a431985450f3e224c27f80a52275044e009869d04a204a409f8113027214740a58ed52ab218320a5d26924c6454c319885a827348a43198138827f1a7412891c30c72190c11f82a303f21d5c39f8555029a230c2628633111648a4336905682531a741288639004e1d442648129022604fc0a58e3505364b820a5d13b2ab232ca09fd055244e32dc8a741298992190c11f82d905460b0c3628bc30aaa3ce208cc03500260464072832d025204fc2c195390c6613f4914814b24d20a7c723414b89fa18e436a802709922ea4a17890d089610249308c37296a11d47f4866706ba11ea09fc703027e54e431984fd2452052c82b412980260394381863907a224843198565267649a208cc035002604a408c414d899e1bea09cd22b208a0be4913411982ba04e420d95390c6613f4914811904fa49a208ccfc31f8e13f438e869b004e1d442648045121a20fc47d92610682046209cc1392a7218cc27e922920ae104422a942f023a49a209cc71d027204741e2860d10de41649378509245504e65688fd11faa48b493580450a8904a631c88291cce106ca9c863324d242ac02b83a682330af436f82c32a4d029617a81d705ba04bc2769295014904564ae806303ae54642e78566814b075c0528ab88227075c0a94035802605c406993430c763a9c14780350d3a470ca46822b045e1d5c15387390aaa0cdc3818264806b4d0c16f80c9006a039408983d1236247448e5843d1219044e19682c1107223d46b780f5a3a2472c8e780ed89fa33ea01ac95d051e4cdc753934300c60a8c2108069019e064401a80f302fa03ae48c8f110b3d01a6147806881934d0c16f828f266e18ec753824d0d220abc33e839708d20322069c5b502e103268e885f9239d029661d82a280d3075c7984047847e07e2018d1ff005b30649124013802647fc009802d2afa106a016d1c9002700b4acf8785008e00b4acf801300d600c48f4806b020a567c034922f01f601ac197913b208a0b1415f883f106e1f3495d9505040e1324268922706be48aa034c0fb00d6058c9174031806246da023c069008e004c016959f0192559408384d3081205749f980a705720294069903d240208a495287a10d95034e15c832f06ae11fca7f81fb2aca001c1628129057e0ddc230883f106e132426f87cd25761f6c0da811281934fcc06481c901ca0b6c2af811927e64752064c10500ce001c02b841b010a424c17e879e814b106ca6a4069816e00b2023c02d2b3e4fcc904841b23a500b6009802d00d2011c043c06b2435011e009804700ba01ac1958920808f004c03580471d4e089c8f48329245d011e009806b23d2004c035832b01ca48bc9148105065e44ec0bc82c509fe021c91582bf245a20fc449814d008e130a034c02d002601ac8d8402d80d2538c0168013014a53640649246814b0394082924701d6))))) (q (q (q (ReplayFast.packedGroup 6 0x286205fd1ff0bb247a205cc05d07a205e481e91ff017e02e434c8a19240505e699492030db20bea0b9d1ef2416142490a416582c2436c0b0804f02ca40f4981886502db48148ff830123d105960b0804f00ba4c0c43a8895104e05941a891ff241202fca5d8a5b26d244c20b2c3d10e7648140b291fe80d318e403441098822058a05cc05d0a561ed498188712a12236c41384710c660a0c357820303fa19bc38c80970ce202e4108810882cb01641d3920682c716dc3f840d38832034a0b0c0e50e0612cc957832d28bd05662bc825500cd05562388c4282a718d40f7413180b614ac3da853f11ba21c4238863305060bec38c8beb0ce20c9c05c404f826246a4098804f0ed6433a027c131009e474a0a5c06b23cd00fe2af8331007d04e60db8444826b18d43a140b7816e492a098c13121b61d34098804f241104ce07d903c826304c431a841a826303fc027910681a708a4048c0530121013e069804f2351034e069804f23e5034e79280d2815350cc054411b88fa10ca069c04f23fe0f4c027811b21b61cec02d92050c76481c09892010d1a4d9c06981f523d213341fa913115964ce438b81fb0542201c3aa822708125474329413180b603ec81e82cd0b45046e02790db009e1da2046c69b0269013e027808d237d011e1448046823309040b68666822b1324260872326590236027808d21e103d600d8812811b03d4046804f00b6206c90d84f300b624046aa40f5809e03d2089c01b00c2383c2318437087255ec1f840f580b618f4921408d811a03d2079c23d1b1e0df2052c6390149023602780f30e3a3e6c7cf923f011a486c08c8113022a490c08d80452679046e3a880270d36057436a8c3906761d041ad8c370d921194aa94115858e2ee45e1883711e62ed47d493ad101a189492241139f3e3e6c02d890124820a0ca8d81150b25023691f805b07a2006c39d8463248a0fc4264808d2652490c16383490dee168c8a184352096354c389408d8036118c1f884c9247e240404686b5248503ce07980f5809e48f2079c04f01e6427c089826d0e3a3e6c7cf921b004e1324162820901ea518208ac32d0089044e08a81132145045602d826d023503d619683de81e7013c079909f265224041bc40f3809e427c136805b0c1e490a053c32d0869024606d86be80d31a34351404f812203d486790fd1e4a013c1e98069014e03cc31f91052206404c87f834907024304196871481e701a4053804f188204c407940f58122306407a91b1012203d40538f250a22472402d91cf0266472c8e8820511e2042a07ac0f51e4a306402d863d245503d608a8e7701ea1442098c2df03460f3a08ac05b014e013c31e905924c61f642d140f580b618f4311409181ea43f4867804f012255b487240919e4a045400d8e6b01220394196901322060e0487f4115a2060c0c83940f581ea3c948e4805b022903d607a80ff1e4a016c001851b254622548e78d672361044e02d863c81eb016c07a91c90226496499481158c7a496a089c6330afe03947358383214d03d607d80f501fe4ca402d91cf0226034e06992a8822703fc99491cb02261b748e8411380b6000c47991cf02170b2471340ff80b6063207ac0f50d2e473207acf2500b6081441f863d01ea03cc16f82c1065a0394735926900b618f43198383215903d695492f902aa494a079c161044903ae86e806b21ad03a62619205099a47a2069c4ed073903262258158816f01ac90f409fa1e601ac87140738a0201ca034d10321ca564c87e4043804e1b542648323282d00d60eb8190803f18cc2d44013803e004c8e4959f24b200d48ff403b8b824dd2009c01f2b3e004c01d80431e4a55b493d83732409010e01d8013003e3c9402186dd00d247a2021c01f0076004c792959f008647a490185870f9e204490285a509a220a423187da8087007c01d80fb2b3e0f4c04f8043000e029c05b80e5067e106c31186332a7255641a49260816f0cb42c186230c66415c1c09260813f007c0098f2500d348ac26b860c8087004c00f80fb00763c94acf8829008601a4163860d0c660d14a9c955909f6415a034d26f20b242b40749152808720a400f803b2b3e010c072832d0b06188c31980ff04da42aa021c829003e004c12880fb0c72567c03181650a96075c04f81250e661cbc0ac819108b2194a01dc0b7003d00e62b482a30f11007e00f91ff003e00e418491c8807300e400fc01f002600ec02191f323523a9c113800f0c7e39dc903920509fa0d62021c01f002600ec0218ea7044e4d0c16f8e77237e1de492140438612004c007863f1cee4d0c16f80d30192010c19682c1275e03d2021d34305be0a3c99b8ea700d6002c072810500d21d24643850f019e0ea423480f300860db407581d523762b8428140eb89924e040ca8555098a223447a80f4807700ec8f9803b003e01ac93d91e90026003c39d8007055a481a01dc01f00260ee401d80eb065a044c92040eb801e0394082873b01d6490492286330ba903aeaac841a8077007c1dc806b001e004c38e873b021600ec08a815d01d604a63199228822b0394381832d24520dbc916403b80d6004c007873b00760cb491481138c6605ca01dc06b01ca0cd408284fd2ab21e7c26480270075042e009800f0e76042c06b953905c6179c2e4410b8026044c02e832d058a) (q (ReplayFast.packedGroup 6 0x7a687190f50e4a40420f2cc0d049506a619681a883af06cc61b419d8c6a06720eac63504b103fe8ff80ff23e5012e02d804a8397454431f9154838f106422941bb8c6a0dea0dbc45f09be0fc20dac69b0c7200f20d9c0890a1506a602e85da834f1f2c96041a380ae42720d0cbcf1961067e05c8066833b12cc272832f1205063631b869908de19ec258864b00661b220becf710a720a820bcc05b218105ce028932482e3016c02b906682db016c02b906e82cf09c410b4153843a054a0acd14d24ba171c92d4155aa22217a0a9c69d258504fe34e81a70d0215d424685bf005d046687e84cd21c9045602b90a6822718cc9304109a3fe03fe03d920681e70d5ca7d937b03f503c62f2861681d353fc1ab847f03f5032688b832f21bd02fe9bd827f023500e61d98038806b041401a40b980b65612046c06327c1004e009801680b313440e340538d1e19d4a13404f9dd2417a00dc63320ad005e00b91a90036005c867401b802e006c05c40478a0a19cc9e1401b802e4724027801700a605c400d80e5008e05c48e8853f10e2054a00dc01b009e005c0298169011a1a7405f80592592449a05fc7070dda0bd4893405980b240d408491ce811b21d441f808d0ac621c48e885092069006e00b801b2361011e34e868d29a602949dd8046811b413c3334053802e472c0278017003646c48e48773081e10f41ee401b8036013c00b840b0c6a474a00dc0172392013c00b817100a6006c1e8808d00b601ea029c01700a602e63b591d280a70f44027801702e24ca48e4908f00a6473c0b883a7011b18fc8e8404585920da200fc6332155005e04690db0172023400b8ce72a9d005e04680b9002e43f40ae871d003d00fe0139102803f0b142678bb71e063bfc0224017811a436c04680170e6a039200bc08d21fa013c00f808d01720324072801702d200fc31d90c10daa009c3a88c1506761d041ad844f01e2195a01fc169017e00fc86040bfa20602fc87f40c9817202340728c411c2902fe1638bc91fe502e6046801721c902360ac91ff011a007c05c8159009e005c02d91d7000621c444a886523d2032405f8781078902fe05f869d014a326407940bf817e009c264958d0cbe0f7205cc08d02b2013c00b801f01ca47fc02c91e90172032600188650c6e09043338fe90d1a3dc415082450716102418a879b04ea032205cc059000647a4432889510e218dc089876d0c6e1a7464c80b90daa1d4407f40b981d220cc05c41138006219444a8871017e019c3c086d50d361d4461c80ff8e820cec1ad8388817302e489b8ff3226902fe05f92130d4a484205fcff30b8a486205cd4b128a24842046c159002e47a402d927b1aa901fe23d859c80d313fc27e9154807f4b2408c4017807e436c01f801f0ed218dc288805b009e005c1e8806923fe01ee001819a80d31e049859206807f03fc87e803f01fe007c03f801707a2013c03490ff00f641cc6a98e0f08c6059c860407b87a209b43bf910726521cec8819105058e13f45e18209112a2024ac68115098d01a61e880691aa605f2034d1010b1a41ca01fc0ff003e00fc03f801707a201a407290ff08c60fc42648583065a339c994873b2206441416386f7086901a639380e4807f03fc87e80ff003e01fc1e8804f01ca43fc83982c5007e441c39d8043220a440ca548d630215012e02e86aa803f01a486d807b009e01a405c801f207a044c8f491ff017e016c3b68c990d3201ac31b8751004e0a9c264808d0e7232dc02591310a0e070a05fd1ff0822481c27e80bf11be13240138780817f0fcc49e83c5017e2062089c04f00d201ec81e91e923fe48140b6806b099a115442f813f240d02fe4378152803f01ec034804f207a007c8f480bf078a21bc0aa40bf822647fa00fc04f0d5a104405f8179003d05560aa817282f30fcc013940f0992242a05fc3f3281e310c43392a302d901ee0bc83d100d202fc03d8e37031a526205fc04f00d202fc81e91ff240e13f402d853f0c5a21c40a99200817f47fc90180bf240d066e43886a682f301a402781790f02102a0c6c05b0e42480a0bcc3d10e76481490391ff00b60e9a05fc4fd017d01a60ac8069009e05e480990fd21ca00a4208818d0992009c673868a831b104465b83dd285e430442f84ed09fa1e8c24c910482f301a41e881590172013c80990fd02f2441c3bf907300364f7c0bec55b218105e677f8f0307a2057438e9329220231042a2806710de224cac2801b27be430435c84ff1c42506c236846b098e105c15541658832489a0acc04f00b6186a0a9c55927d1044e208806b078a21bc3d481551c420fec23b9150817f11c41d24069809e02e40349013220643f416380bf21ca0f442b8907300364f7c86084ff07b2044c87f4069809e01a402d91d7107e054c0ac41618df248ba0acc53f10ca48ac92d9059099e2b7a034c05b009e475c41f806902a70b1c0ac92b481a742bc855863f216101a602780b900d20f4400d93df0a7e21c492d905922a613fc814811324c501a602d91d7104e496c82c90ad0262054c069859524d249c4931844b00d102fe20882c70a4a0c042668f1d08aa50c4114886510c213bc42088bb256a06ec94140b981ca058486d804f02ca0584981887110ca02e481e80bf23d21a640aa8adf0992009c16d81c906a248249018333142e) (ReplayFast.packedGroup 6 0x7c31781670eb60b4414b81db0ca612dc0d980330d9d044e0538013054a18d400f801b291a4d0c7538109044e08dc089921b248e491491f87572896490c34d82d105e5044e053934305be00ac072805d003e044c1e691e88227029c0098ea726860a9413c8c150056039402e801b082218bc6ba8ca109b2112c32b84230eae13a2084d51f23c9029e00f8129014e01aca8540a7805649ec00980a705be036c3818109046e0b6c10a41098226007c09493f30036542c0a6824e814f004c0c0801326224fcc3178109014e0ed40c34109802600ac00d802104e609dca0e828b0275029e009801b004205dc09e407b848a54e200fc11b003e0f440158013003a1cec1db80e500f60a94994827904360b0c381815b0212490c92291f3247e134437b80a6821300ac07281a90211056e0d491fe80f700ac009811b07a21cec00e801f0e0654e4480807b2a15046e009801f005618bc00e83b727e6305415285dd056a0ecc11382130d061c0ca71815b0535007e13e845b08be046c9f9801f035f08ec009401f84fa117c22d811b08c6112c00d83e107c610a401381fb0a2e004c4a18407068606bc7058269003e0dfc62041af841606ba08dc0bf02360f8c508427d84fa4fcc00983d1054d0b2e31784bb095e19e213ec3d104fa004c153c01d045109f6009802b07a2006c317801d03d64ff4381801f081218cca8583b70e7654e403d890112860494113823301220f1c2e79100848b01ec4804229854a286413c842483b718bc00982a504f2195a09ec13d028a4f6418c8244835f18bc9be821b076e4f1416b81878eae3b0a0aac75705ad051e239851f01760a9a09dc2910aba0eac1c7822881b70bac165402b80260be40828155030e036c13d827705de076409e81470b9e088c113802a81b70be400d802101b604ec1188217036a069209dc10503f20bbc0ec93da81b7036c082801b004218bc1da80390eae0cdc3298657096e04ea0c3c0db05f2041400d80210c5e30547868277054607e401c87570ca6195c347813b8276007400c846682770414008821b07a20d9409d846682ab036c17c8105003600849f98c151e1a09dc0fc815500220edc10d83d307a20a6c1688443065655f4273841d09d2133450f4155a7e6305417c8f0d03f209dc00d862f003a0cac0c3835b06c2085432986570cc6089c341844b053610740aa9374830f4fcc17c8c1504ee3c340fc818701b6041431781910332076c0d783c70b2215b20d7c0db020a4fcc17c8c1504ee3c340fc81870322076c00c8199003a18bc3478fdf0cae1d742b64187803200743178f11035e194c3878656827700d46a140db80c2014400680050c5e0edc17d82270462036c16f82f505de0b6426a86070436513416182d106ce0d941ad86530d063a7c347813b030e117c05f81898b2e03fa0c3c44b0036008404494110036061c91f8ca10b2e47b20c3c15b248a12cc2cb88bb23f247748f3415b80361064001827c8277018409d81950b220ac423340db85f608c400283b700c2018c02882f9020a006c010862f01b60b9c09e84ed0312076c0c381d904ee135410d83670cae194c74f868f044a10340e6829b02b607ec22f94270c5a538a0adce430a8214f206dc2fb00c2001417c810500360084317815b0a9a151c0a281d90a8500ae00d801f1882036c01587a30c9d0bee00285dc85f308cc99a42e986320c7410c4153802e08cc0a9416780323c8c25f816685bb17f467d42db8586165a152cc1509aa3c34152822282af3aa4a1e81570ff505f627a869d02f90b6632e82cb85de09da00dc11d00350b1e2268d56823b07cc009401b858e5624009801b20b618bc829817d20aa04742fa904b1ade416409982cd0596404a169cc15003a250c05f823308be1d5413b8656859b0a3c24342cb8596089c30f9045047610249db88cf1176042a165c9430c3e411208ec2cb2026016c08e417d89ea08dc34d82a1280605f208ed053023a411400e807a8597006c82993431d4e0b7c11b9055023a41149949059064240f208ed0550a3a23bc192811d20b10b1e317801303e6562400d869d0e7639f4128905309ea17d4822851d08860b1c809948d051e408c4f6825b25250b1e02d92930c8e20cc81142c5a29e103c26786b2856b00747918277155e382c16884d484970074791828904950abe00e81b71e4618dc11d937b08523c340fd94f921a6092e1468277049607e2155c23729820f4450c81e70542500c35b8538853f009c26f875109ba0b2c2b586bc853718d4933428380ae475c0ea427f81964a04229427d91a6185a03ec63700f909d602d90fc84e3016c878426d86f241da135c4cf2169099628890f084b3174c131424782b6394c28986ee8297052c8fa4071802a091c038425585861d0a126c0570339092e1688e0a80e309dca8a8070848f091c1674245863a085209cc01902d609ec0a784631c1e18e409c4241a1f218fc87b423fa3d201ac8ff423d8352039211cd0c90c7e431a117c1f90d220f1a101c20320bd059e00c81668407080c93a406d9e220e5403687b8845b09bc245422b8fce056c2a683f084534f640a24211873e34b2104c05d00ae421a103c1dd019d080e924842d246105d62688175279107f66fb856c83eb4e049c183f083df015c84f41a784ee044202ac1a700a901c60fc827700e1))) (q (ReplayFast.packedGroup 6 0x5b41d34043a1ca03fc00b801d0272043c88182b50d361b543a88f23067205ec36482c320e6436c02180e4821f000c00b84fd09b60fbc20490ff00061ac437b83ed074221bc47c88b507ee23fc330861281ff18e4885911901fe43ac0018313002d03fe00184fd002e104ca5c911322061a6c27a40e38c72005c98583eb03e60f44872800307a2110c2478bcf143a0b5480987250992046401f40d380ae006a061c00307c902ce00185f6815f000c1e240a788ae005a051c00303c9025e208841921d1021617180b280f70b8c3e94077846a055c1d8407385221a54313406788321282025c0030db500ae00181e88047000ca4f401f8096019a00dc0670007007c011802b1cfa3c94001927b23fe4814166808506c60e72001c02300563c94009801b0c5e01ec039817d059a000c87e82750279000e317802b0046004c039817d059a01ec60c80770c663c941e9801f029a5384a6f88f10006072c8a7810b22a5000e0b4800301ca010405c40738c66008c0158f251cfa007c00d950b2a725564039926880f701dc011802b1e4a004c73e801f0c5e04a489d922d244a48ac0be8501037e489a03bc02300563c940098943035e0d54113840900ee025c03d950b24b6495c16693b704ea0814468409780ee008c0d784090026250c113835500563c9400f9559229e454c16693b7218214fc469407b8046004c03b81af0812250c113801b05c614040d84077804606bc20480131286089c319802b1cfa1c741e9801b2a720b3488281390122034a039c2e30a0214a2015c02307a618bc009860700364fcc3c081132afa00ac121869f055e0cac0848c1902d2039402080b909f501060309378805755f49f9801307a618bc61584e900560cac0848c1921aa01449bc80b8805706bc20493f30026006c4a1814f01e6089c11983f908be02440888ce7238609da011c02301ca00aca718113021e459cabe402b8056025c01180130c5e01040be80730e0601da039c0970026008c00e870301fe008c015823c8083008ca8580410e0601ea015c0970026008c161870300e600747058047005619349dd807b2a1501ce01180130e0602bc04b80e5003e18bc020817d1ade0814295851b107e23ec94792a30186321c1478073014e47fc8a680a324b9029e04b801b029a0f7420880a680e744ec87291e9245a01cc91240c3851a11bc112846905be038c90d80c32449038e00d8c43027502be009862f001218141e88041015e0b0c10d8047277630e47c240af80460f44381801307d601da04bc02301ca004c39d800907a20fac0208c9900ba011c1618077803e008c072801b0352056c89891f310324a4a023c219043609e426a404180461c0c05740238082004c023807700462404138825b04ba095c0f79343051e09eca238f07089a33fa03bc013003e05e402b825b04ba095caac93431d4e0a3c83e8f0d062209ec1518cfe8047011c020809701c6011c009804100360084319805b00ae096c12e825700ee0f4401140778e3a004c00f873b01a654e48829447268635bc142402380120fac22189ed142627941c38023066e01da071c71d0026006c20484110c66015c071810d07d60582071c3d11c1e034a04bc0470082057400d80970832105408d82e30a0a18cc02d825d278612ac48488390b664c5c23c80e3024d046e009862f24f605f490040978a0a1b440098041003e071443692af04b6097412b93c324f653c41b1827b051e148c681404780260104a7187810226043c04b825d008d043e009801b0812104420c832b053608dc0f340978486025c195814f00ae0fe204bd3f32afa388443392a3003618bc78e83db09d2112c71b800919323c8c13b810f045d010600d80410026025c19594e30822044c949957c8227007cab140978082006c31780af02fa025c90d923d0dc248fa04bc62f02fa006c04b810d8822059204bc01f012e043489d409780364a4c92b80970c8e11a4276850524ba1a742bb8557014a1a44070410d803e45340b1800322a621942f640af803e006c48081292a16104494995588083007c009801d0082538cabe852b00064a3c44a843f2ac5010600983d1003e006c317873b0082542c92e923d229a05f4282862d24ad01061e8873b0026007400f862f00821324013932d081201ec0be80af228647cc9219245247e0b8c28082dc815f0f4439d801f00d2191a03dc013003a01ea020c3d10e76007c02080af1201010602083d10e76004c00f801b0c5e05f414f80a7083239548a7404187a21cec009801f0c5e01040be829f014e02be03480ae814f007c8a191f324864914962923e8083240419295388057004c00e83d127fa38fc20484c900561cec05389010082542a053d3fd1c7e152400d80210c5e05f416584468083007c0348f928057007ca71957d25c2558a00fc01b0082046c01580e500ba007c2088d75008b133cab7401f8236044c01580e5003e0112020c11b022600ac072801f00820116915922521ca01148f440418056010408d81130026061c00d40418236029c00982a504f200ac00f862f02d63e641118217042a043401e944d06ce1a7c02081cc830f039402e8227046e04ec70e813d21fa133c88190ff2892441209ec53f10ca04f492b90d524c504f620e824f1f82133c92d413ba47a388c91f411b814e004c1528279182a) (q (ReplayFast.packedGroup 6 0xc0408017220607cc03886b1112652a480a4071800601c40409103003e089c0e38017288e007c11b809680e3000c0408071002e007c11b9103044e07cc31b82c300923c4c3418085202e10b487490df027202e403a4085800617949fa4081802e007c11b8227004a07cc04082c3041e0b4415284d51932024c03dc085202e445488490df00f64312042c085221e406c03390c8810b031c80a90dd010a430a063c00309fa527c063900d201e40241718ef10335031e03390c0812743cc80890d9217e43e403dc1490a0201ea040c033002e007c11b8227004a01c40f9944701be024c00e82b51c1630541348097018e0324075806701024362075d11120ea093486e40c9a03a406c806872b1ff1031e0b890bb033a432a04bc00304d9024e00b801f0066037c11b802503e6025c049901721d2445424b9108812f43cc87184cf0055024e001801703e6007c11b803301be089c31b8093179e025c80a807d818e11a474a807c812f000c00b801f046e07cc5e78097127a032206fc63718560634004821a8193000c42d90c8812f000c019801f0c6e005c1528c15044a3d0413c844b0845024e00b81f3288e00cc00f8227201e439c03390bd038643b427e816d0c5900ce00b801f046618dc14684d504ee024c1e08e0b012e1d6c32b86530d1e00cc0d990d0812f000c00b801f04660a3413b8093046e07cc0128e0b08860f0414080712206139c136809721e6436480890e309a20b24749409780060f94951870102da435c30590ee8127000c00b801f04660a3413b84d5050208dc113802500e207cc31b82c3041e0d9c168865322061a0c049809707420f9445a92a301924fd487a90171e5243a2064d0f9222a1c0487640978006440c09c80b9012e09fc88e860b21c1025e87a901700ea437a049c017003e08cc14682770c6e13541b386530d1e1a0c168865700e20d9415482c3043a08dc1188227004a07cc04b84e1007a027c07580b9012500f6108845f0de200f433b8106807b041401e4097802e007c1078233051a135410e82d1046e4b0c30280b30021024e00180750c2a407203ac52b0bb622d406484190c2d00f603a821108be00f437882b1032901d60448fdf0e36065401ec0750de1007e00b89430446000c00b80df02d601c431b8221051203c40028007007a025c1d98279052e08544ac8f13289a024c347801f1fbe066204bc017054a0cf404b815f1dde177c2de945c81e34c9c32e81f881bf0a3411040978006007a040d0fb049a41c203ec00301e1009600b80251286089c157823b081201f431b83e700e21a7c079845f21fe38fc07f932f116a4e72012c003002e01f431b83e700e200940b58097044e089433d868301021a7c1d086e9116a1014204861721fd020631b8017004a511c038807d012e089416f81f31e1a09ec080801902ce0b4460a84450896020427684050812439405dc003187902060018017003202046d5805121fe14dc01d85cc8103005c1e980290081009600b807d1e1a18dc1f383d300e207cc0408221044a2f84a1384830cf602ec012808901be3f8ca0886e90a420a9434f82d121a102ee0f9942704f2082c10682d90c960384183869f0d9e50dc224817e804b000c040863700e2089400b83e700fa07cc5f094270cf61a0c24182df0442089c32b80250232101427686e91fb602ec05c8129000a001ca06869f0846434460a8c3902be14dc2e690ff083a03c2094c6370cae0f9c1e9822904361484a2686bb0bd21d7a08cc003002e01f404084090c6e19ec3418221044e03c487f4081802e01f40f986370232020402986548103049c33a8080824f54ac201411b8466513c10a4119850209a4089c0b90217000c12c407d846e1c149b39397054205ac03e828d280609da05fc69f01e6117c088827904ee03840bb8c39051a0e42053c01d07a602fc22f8228812f05ac13d94470c6e0f9c0f9828d09aa12fca268f1308ba3b9ca134071a1fa18dc00b817d03e6196c03883d31e4a39f48818097047604e44a182d30812089c05c80ff116a029c87093b721bd03fe00183a0814f1e8c45a80a720364a9411c40a7a76e405c27d90c4812f000c0388f252206005c73e863702fa07cc07183ed078a22ec01f90ed021643a201fc03f29bd01c608d80a700e218dc00b817d03e603fc0898097023243b208dc637002e05f4985800919323c34023944f04ee07e410b82d102a604fa089c003014e01c4807803f034103fe00180ff201e104c80b40ff8006025c49e40e38006435c86f900d007e1c92053c00300e2005c02181f30c7205f41e8873b014e438486f84512019029e02180032652440c00b83d10e7604e431c817d01fe000c00b813904da028e00181de80e3000c00b804303e618e40be865b21e6436487a80a307a24ca412081df2205010e31c8017008643cc038930b07a20fac0f980a3a1c600fc01540718086005c879807121c604e4069907080e3000c87c801707aa00fc038802b07d635bc86c910329720b242c783ce80e3005c0538dfb00e20b0c05191028087038c02190fd02260464208840f2036029c88a4119800600fc6584113807e043a038c0170d361d440388dfb075a0b1c39e410f80062b4201fc4c9099a00fa021d0fd008643b40018017027203fe1bc90788087005c02183eb046e35bc0b591030e0a) (ReplayFast.packedGroup 6 0x4c05e80130762032cab3801300fa18e400380a702ce0732065c1010176133c14c9248817b0c8c19b833909aa02f410a402783ae009a05cc44b0c72004c00c816b288e4df411882a301da01ac03084cf05ae3d540d587f6814f559c27a80050e621cbc1dd408f802630dc31c8019288e195c9be815480fb013400940798686062a026c01d00f24ca4053804d035e250c214937b1e1a065c119808f054616640e6404d814e132403c81f307a21cec99482ab003a18e402680fd028e03d401f8139091a4c0402382c3017205042cb82df028249140ae85fb02e2032c609807d228905c60ae9147185201f20a0d1f923f6032c8fb40b987a21cec03c80a72652013407a8139003a18e407e848d2602011ca9b803f003e051c26481f3055602e416f82250282041403e414183e600745f185dd0d12089c0ca85550b9605040b8841924ad03d60f9801d07a23c1c19f828f016a321c231938f02e902e699480fd009a0f4439d801d0c7200fc2469301008e0b0c0c440a780f207cc1e8873b055600741f8932d01ea116c0bd8105067e305405380b9008e111c1618e4305be06220bdc079128607cc00e83f108b603d407b822707a21cec0bd828f02ea321a0bdc01d265a102407a81f307a21cec99482ab003e05c60bd817080f307ac03a807907e609440f9869b03d6007478387050bba06341f8804d0169063674f938f02ea01ca0b8d059207a414c0b890228283416c0a09052830f0b8c09441719e8e031400d407983d600740b881af128610a42138079046608c4047807305460ea40bb81f5032905ee06187a126c205e685690a9215e424c83e8119214d05de1d4838d02ed05d6031828b040d05c60f5816983de006a0b3c6570ca612dc7ef41658a0a06fa0b1d4030c4d05868a784192045056e8e18166817b0b0c05e82be811f37dc04740ab8f2602aa001c003040500ee001803a82af000c39240d78006035a0a9c0030b05051600182668287000c65840cb8006032a0a0c003055904fe001893c827b000c2c9412f80061612096c00325b504a6001857a8233000c14941018006309a07cc003079d03ce001940881e3000c6bb40eb80060f5a071c00304c5037e001826081bb4db431340d980061a2a064c00329b5031e00185c0817b000c3b140ab8006129a04ec0030859025e381801a8107016c00d400d801e00340e4856d035a064203fc1492a0d010e266802b800622f2014c237262201fc9cb4017a8224fac0bf40159cf637f42024001800200bc86c8001005e007c021802b21f5000600a801700520002032cc69284e12442f080d92821012e00b85dd07a608ec09c82b5036e0acc2149125075230e40fd81f500f6024c03280110096041a03dc5ef08e602aa000c00122063c94394402987a6014400880b9027200a2025c1e30a2e0bbc0a1402b802a00bc00b804b04d209ec83880570055012e0018255043500ae00184f8802b000c00b804b00320054888807b0c2a437200ac017003a439400194db002e012c00c801d005e005487990e320e2436487d84cf0056000c00b939726220a0416f886880970004881801f1e4a010a017c017005e012a03dc05720e9012e1f9801f008643f400b804b003e005c00091031e4601ec04e8699002a025c05c90e5288e059c1b18bcf00d60b0c1788083099e4b8416281c3048e0dd204ec23703da0bc41114097802e025c86d407b80f6006a04bc19d220d01ee0288015002e025c1138231046e02e409c944704f6017416190cd21ca02f4225809d0202180c9ef807a817b000c7a090fe812f005c0b580b8802b00048818017002a08d41d882cf02d609a40ab82d9043e0a04089408380061d0c88d407d803a05140a081d905d208ac02340018002005c03e804b807e012a03ec01703e600041f9801f0086000c1e2886307da23e4967807d21ca43f400b94510fe210245e784111f7208dc804901d0dea3e64096901a80fb000c885901921d613342a9407180063552019c017046e01c2000c017000200be00c80748003000c03e80250066005c35081f3003e0edc092802f07ae4a2c04b8c6900e20124a23821b008e02e413480011d320892000c0170d42007c1db8071044e0e2c00040498106012432c407180e2088a04bc12725ce16fc2f09410805f005c1db812503e6025c17682f100e2135413b80471e260d9c3008659024e4b9c2df85e1005d025e00b82230466088ca1a80970dc60efc2024097825e0894a1a86010382049404b86f108061454a1992e703e1025e092801703e608940e0854f0de20e8c30080f90892049c2f581f08003000c11282df21fe0004882409383c20652042c017128608c4119823b00f20614213821304ee180405e829108be1874643408182ee092203ec017027201d6001819e8067005c00d8033007f04e405c4033800618e41e980172616007c350803303e60f1401f807501ba038c0ef90ec80eb000c350901521ce2664392403fa21200fc8744073846618e426a827706e101c600b822107160a4413981a48067005c11b9311272e127c1c58072804b000c132401f804a43c40018081220600cc00b801f046e089c0f9863700e2070c03a90150e9e402203ac1c300ea442486281750592437a03ac00300e901c60018033002e007c11b822703e618dc0389115203601d620c807c80e3)))) (q (q (ReplayFast.packedGroup 6 0x4c03791fe804f00b40098007005e00c402791f5249a0b8c1e4812f249e009c8c5404f8062489408e8013000e0edc01780af10de49742828023009d00c68ff9225001e1cec92f8013000e067400981f3000e0edc8298275022a495c0ab815b008900b68ff802d0106555401840838062004c4a1807b046206bc213802f022e01e401bc073002500c6018803700f7004c0178117020e06bc21384290086001c0db82af056a07ec0f583a9187207d404940378026250c11381af08120ae4017925d006e40fc0c39060806f00dc017406f80de01ec0a781148103082c111893f044101ee3bb925e80df00bc036c11700d900be0178105012d00be017913b00d64532021c1af084e10a40038df700f500be021802f03d6004a034c0070bba08cc083808100d100be0178013008601bc8a18081800e1774159823100f206dc074804a80f3001c1db8125035e003c39d81850102117c03c4081835e0614007873b000e0fc4088932f04f218042a7407981d2039c04282f10de101be009802f000e0edc083804d228603ec2ee82b3044e08cc07b80690002012c037808122c645848ae80a322b501a6026807902ea117c0d3402f802644c401786d10086020c04a8091000245448a680690159025604182b501010246021806d03d60fcc047c3ad0752001c08381f502ea0234137822d0372040c04982c71bf5020e0369156805f01b40218083056a44c4047915b22c6457c8e18131005d023e898804303d60a0c83e4089a3860002041c06d22ae44c4040d5570269010e03680130086001c09c803f03e6007c2ee822700de08140ea915680eb01cc00385dd04660ea414682d727aa086c347864d016901ce003800f143217741198f0d055e02fa037c007076e44d4810907b0122102420c823b2285010e003801300860fcc1db81f31d4e4d0c147822705be4f54341868f016a193410d82c300de0af4898406f907222d40b08617229d01b603e81068087004c8a18041851e4d0c0f982cd029e035201bd2a50f4603fa019c05b0215000e0138033000601f431c801300820fac99d930b006e034c8564037806e48b401b81a3074d00de266810f018a01c2019c037004e000c03e863900260fac99d91e923e6010c9024029a122010c84c4027804e00dc8ff40278026000c03e863907d613d40be930b00821a6c036823707e64e5c01383b72622001401485f10d260372014c457020600cc98882df07160a4418280d105ee06f4a018fb9081201bc014913c80df07142828094806749f491a809d20c500a6812809d22b1009e22b848f00c603349888027091617842df829d26da3ee2013c6930cfe51b2001c07d0c7200a4007810500264c2c020803300de009c1008003047e01cc91681d1014648aa039d13d246a48cc0b29230800701ac8ff817901d64a2c0018dfb076208d41428269043e0a0407940038006103c0ac406f80fa00dc0a54033805201f4019823e80a7020c000402980fa004c0208029004f03d4013402980ea004c014807304f201bc036804100fa014c0fc8081044208340b9801a810309a402082810516044a029c1f304f208cc99b80810bba005c00285f102be170ca134029802601b403e8639054608cc0f9807507ce00a411087310ca2014ca144075802601040f9806f00fa022403a801a811300dc8f9407380de004c1d880730036004c020807d00eb031408a81a30a3a04fa039c0130762010403e8639006e01cc32a91f3024a479403a4073806e01f4225802923ee479c12f80ba80df004c036804100fa18e434e80cb04f21d5c19b80bc80db09cc11881a48083018413d801902d6511c1d8808f2ace4df411882a30daa0b5c1d481ab192a01cc01a8e9f26860bdc34e80a480730f4c0c5818f0806101c25e870c806f01b4019c07d1e4a03ec0098e7d006e00a40058007020a0edc2ee80170466022413d944705ae0d941d48c95264601cc084812a8053004c73e8f2507a601f431c804100de08dc0be93110066127c0318f070c4e10bc233864d0072046c014406f87a6004c02080fb00fa049c256806f0eae0cdc7ef81cc80df01f40098e7d07a6010407d9383024e12b400983d301123f7c224817f28220a944c580a8806f004c73e83d3260a3c9431c8317006e046c32b930f0eae3c44398872f005206540928177045d00de00983d3260a3c9418b8e7d0c7209a41398279014e01bc9f2817d262200cc9cb83b705be127c03182811f7200dc0c580cd02be0c8c160883b2516037a053c105010101660539049247601648a040a78146411c27d913e80df03ec792807d00de0b2492d9263245602e482c406f80fa3c9403780a7245502e60a68156814f39f403e806f244a48b4051922680df004c13c83d3260a3c9418b807d09ce39f407d8c19008a020400b81790bd217c43e09495014e0a145f98dbb00de2b02053d42700260f4c1118225041a1354773935927760192040c01304f203ec06d822304660202036c07d002601b413d80f5243648f492184cf03de0b2408e904b05fe450c06d9311027501b600983b10172029c03e8639089630dc32b930f2436427c91e84e7099e01b2053c07d0172029c90d40b980fa023c90d80b9247903d600986390d361d4413981b51e46060a076d3970502042a065c0e1044608cc26a869d0be502f60b3873e814f) (q (ReplayFast.packedGroup 6 0x5c0018039067a033401a401784660c3c10a82690e0603b2004c2331b1e060418782150cba0024008801f062a3ee432084090c9604741ca800505d60ecc1d5800b0a46016414e85490d9e1a7c001833b0116073423485551f62012c9728208802308cc6c7818105d60eac0088281190d00460c082eb0466363c187821504d2197400283b30756047401080110016088400b85e90be21f04a1380cd00b6000c19e802c8043060417582331b1e0c3c10a82690cba00141d983ab00b6000c19e8035190e170c060818b001603ac94580e301e6008c15b811480230044802905f20ca03cc267935d2b190046208804f21661b5c85c400781864a8c069826b00860f72000c013004a014c00080190081000600082690036094c0288021000e002c1db821b0022110c08687031426000c61c81fe8003001c0058021076e110c086800101ca05148f440018002279413d8081005e011a012c01303e64112003d1e9004a001c00c81a300d6000c3a9922e80d701ac8f44025a3d200140128051000a000c0ce922e80d7054c07240639e4612e2017c0630752077461c8034801b00bc2dd800c80c3006413d937d07620184a23800300d60b5c000835b06ca009c05082bb01360ef2037c411001501b62678156809b0134988400b8026002c0b44025825e0392005d23d0036031c012923f023a412c138800b05ca486a035c01902d6511c1199578804b0fac018802480d31334a7b4067823a40f2032c05700e101262cb82050586209c024821480b3115c7dc80590881016e381810a80b308dc08f8fb8809f02ac079404d85be04a200ec0b30039012e02e80572115012613480e2808710442079004807f0cb4078403d850e0a2c0fc4037889a13c200ec3d1003a0042000c00126b100d6000815e806700040b9403180024e4a017c00126c500b600081908023000400840278002066200fc23302c500561d58176801f018c01a400b800220a2003d3250003003c0098001005e045c0198037190e0ea40038225070a0e340218107032a07d409c803f000300bc08b800f006600dc6438225002607cc03780170be200b41c6800b0002033c07b9447006e089416f803c8003003c00981f3005e045c019806f002e17c4032802f022e003c013801303e600cc0378017286e01ac0008015003e016c872401f8066009c00981f3003e00c4035802f022e016200ac013000e086c0078033006e00b4119806f002a1a1c05886ce800300dc11282df00620b0c15e883f0ee20002020c1a3003500f616180f9006100de0178117001e01bc00981f3007a00cc00b85f1284e170c77385e9005a00dc1548233020e000c0208d810092073c0ca4041805e045c007806f002607cc01e8033002e17c4016803705a21354145828d00c900f601e803f801e06bc2138013005a07cc0178117008207ac07b8068807b004c007802f022e00f40e08107009a01ca01ec013001e00dc0168233000e012c16b4037802600b41408007043609a401b84d50516511c01e803f021500f6013806b02da042a01bc013000e09e410d40338026001c01e821b04d200dc1128067050200ca01bc013000e086c0278699006e003c016823103e601bc070836b092a1b24a1b86e7282100f601e804f0d3200dc0138013001e00b4118823303e601bc018806b000e0b4407084d50a9e089434485d10e121b0414690eb282214fc02d84ed112a067426383c3247100f60278013005a08c4119803d05a203842e886970001019e0448046807b007c0138013005a089c003821b04d200dc0f9806b0a8a03fc14a87a90fae224c45a94c300ce00f48074067804e00bc08b810702ba004c007802d044e007c01881490e224a940fb84a90812107c20284ed098e564409184c305c216ac0e984cb026d013e0078e7d006e00c4013806b245606ec9174037802600dc007401f80de004c0f9905500de009c03592270026003c016822700de06bc03d840924c600c4013802f02924a94308816e801f013c037923f001e00bc0368074801f013c00f802f022e01d40138013000e00c4033811924aa3c8c00781eb056a07bc04784fb00ee4142033c075003e003c0278067002607ac06990a480cf55540279244803f003c027802700d6007c90e802700d6013c0098031005e001c0c981350e8a4884161809f007b470c023401f8026003c0f58013009e00c4003824d213d003e009800f05be019a007c013004e00b4112828d09aa08cc78681f326861384140802f009e01bc018806b022e003c00386371432007c0238277289a016c08382d10d120d9c1b280030d3e194c347803d01de04f2033c02f022e001c016823300ce39dc03a814f04960ad40838225075205dc1c281f508de06542dd81fc80eb013c043802680cf003c50c806700f21a7a033c02d044e07cc0278031005e003c003863f00ce01d402382c30242412a033c04f0062009c035802f208601fc05b404f809e004c0f9807d004e01ac0418227208a009c033802e810700b4009407d80de009c035922680f300bc08b8003020d01be00383b7002500c6018823e809f00bc06b80268063009c018804e806f06bc2138943046200bc08b807b006d013e8f9802f022e041c0d784090026250c113807d0266053ca7885ac806f01e4007863f006d00c606b802e805b001c2ee4027804e) (ReplayFast.packedGroup 4 0x3408e80052622000c003400d8d3209e43ad8495036610ec32c952d09c5001600182df001a0b0c00282d1001e005478380e0802b002c00a801701f2034c84a4017882203e4069813f2135005607c8066801f0024006800505a200f4a06803300e10016002800d05860b7c001811d00ca09ac07c909702ae3ffa002c00d05860b7c0018009023a4e5c321803d12b20d941688015001e001413580f920f6426484a95051e3a1f3caba800a800b00340049397007a0b441f5811d00060b7c16183b7000a0a04321895906ca005400782850e76015c00b80270aaa03e402b815105fe44cc0969136802f005c01f815105fe44cc89b80692271005e00b815105fe447a00bc2370091003e9cb828105be0bd40078017003203e40a8801122ed006602b803f02a2015200bd3970502005c00c803f2136426484a83a700510066844804d2105005e02e94af0252422200ac015001e006c02b805d1ff9005630482df050a1b440328014801b00240068237272e08541458276802b3fec8038fff1d12400a008c143005601ba006c003023a034c80090a900da429a001d4470012025c01880811e0e0064008803700c2000c0318015001a0232008c05f0d12089401e8365013203040164009846605ac1198d8f07660eac08e81810cba001400893970012))) (q (ReplayFast.packedGroup 2 0x417a001c003099e0042001c0052622000c06990b2800f004c00080052622000c08e8007001a495c00580ff251e003c0699029003642dc276850504122ce483f400f81a6400a006c001002604740029311000e002c006840f01b1003600584cf0286043c2089064800f001400485d11e0e002c9a193110006) (q (ReplayFast.packedGroup 1 0x4c00080070016000c0048005044a00f41118227083a03fc0ab803b116a13242258619008a1bd4361400b823a03248294003800a4c4408e80030192) (ReplayFast.packedGroup 0 0x9801d00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40104 : (runProg 6 (evenMask 217) (s40104,get4 s40104 0) p40104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h37 h50 h51 h57 h67 h74 h83 h85 h89 h101 h105 h114 h115 h118 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s40104 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R (R Z6723 u37 37) u101 101),(R u1 Z14 1)⟩,⟨Z883,Z4444,(R (R (R Z7706 u37 37) u89 89) u101 101),Z883⟩,⟨(R Z1812 u115 115),Z5129,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2515 113),Z5691,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3677,Z6930,Z281⟩,⟨Z1148,Z4752,Z1148,Z1148⟩,⟨Z2013,Z5248,Z2013,Z2013⟩,⟨(R (R Z2839 u115 115) u127 127),Z5841,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨Z404,Z3860,(R (R Z7148 u37 37) u101 101),Z404⟩,⟨(R u32 Z1420 32),Z4919,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z5423,Z2205,Z2205⟩,⟨Z3075,(R (R Z6138 u37 37) u101 101),Z3075,Z3075⟩⟩,⟨⟨Z653,Z4111,(R (R Z7445 u37 37) u101 101),Z653⟩,⟨(R u32 Z1581 32),Z5019,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z5569,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R (R Z6538 u37 37) u101 101),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z6768 u89 89),Z141⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4568,Z7739,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1840,Z5158,Z1840,Z1840⟩,⟨Z2673,Z5727,Z2673,Z2673⟩⟩,⟨⟨Z298,Z3733,(R Z7002 u105 105),Z298⟩,⟨(R u32 Z1218 32),Z4775,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5272,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R Z5868 u127 127),Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3881,(R (R Z7299 u37 37) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),(R Z4936 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u105 105),Z5444,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3109,(R Z6268 u105 105),Z3109,Z3109⟩⟩,⟨⟨(R u10 Z677 10),(R Z4188 u127 127),Z7476,(R u10 Z677 10)⟩,⟨(R u32 Z1637 32),(R Z5046 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2390 112),Z5596,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3351,(R (R Z6572 u37 37) u101 101),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z185,Z3561,(R Z6833 u89 89),Z185⟩,⟨(R u83 Z1025 83),Z4668,(R (R Z7772 u37 37) u101 101),(R u83 Z1025 83)⟩,⟨Z1866,(R Z5191 u127 127),Z1866,Z1866⟩,⟨(R u118 Z2764 118),Z5750,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z334,Z3769,(R (R Z7060 u37 37) u101 101),Z334⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4831,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z5342,Z2084,Z2084⟩,⟨Z2985,(R (R Z5998 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨(R Z562 u67 67),Z4008,Z7360,(R Z562 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4971,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z5484,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u127 127),Z6340,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z736,Z4259,(R Z7532 u105 105),Z736⟩,⟨(R u96 Z1655 96),Z5067,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z5623,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R (R Z6608 u37 37) u101 101),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3637,(R Z6866 u105 105),(R u65 Z225 65)⟩,⟨(R u21 (R Z1064 u17 17) 21),(R Z4732 u127 127),(R (R Z7804 u37 37) u101 101),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1968,Z5215,Z1968,Z1968⟩,⟨Z2795,Z5800,Z2795,Z2795⟩⟩,⟨⟨Z359,Z3827,(R Z7126 u89 89),Z359⟩,⟨Z1372,(R Z4903 u127 127),Z1372,Z1372⟩,⟨(R Z2183 u105 105),Z5383,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6063,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4063,Z7396,Z622⟩,⟨(R u96 Z1549 96),Z4994,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2316 u37 37),Z5519,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3222,Z6393,Z3222,Z3222⟩⟩,⟨⟨Z766,Z4320,Z7561,Z766⟩,⟨Z1749,Z5097,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z5651 u127 127),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3436,(R Z6641 u105 105),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6732,(R u65 Z23 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z4468 u127 127),(R (R (R Z7711 u37 37) u89 89) u101 101),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5138,Z1818,Z1818⟩,⟨Z2628,(R Z5701 u127 127),Z2628,Z2628⟩⟩,⟨⟨Z286,Z3688,Z6943,Z286⟩,⟨(R u83 Z1181 83),Z4760,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2023,Z5253,Z2023,Z2023⟩,⟨Z2865,Z5848,Z2865,Z2865⟩⟩,⟨⟨(R u10 Z471 10),Z3864,(R Z7152 u105 105),(R u10 Z471 10)⟩,⟨(R u32 Z1430 32),Z4923,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,Z5431,Z2211,Z2211⟩,⟨Z3081,Z6154,Z3081,Z3081⟩⟩,⟨⟨Z659,(R Z4120 u127 127),(R (R Z7453 u37 37) u101 101),Z659⟩,⟨(R u96 Z1601 96),Z5027,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z5581,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,(R Z6542 u105 105),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z161,Z3525,Z6784,Z161⟩,⟨Z1005,Z4596,(R (R Z7744 u37 37) u101 101),Z1005⟩,⟨Z1846,Z5167,Z1846,Z1846⟩,⟨(R (R Z2677 u114 114) u115 115),Z5732,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z308,Z3739,(R (R Z7010 u37 37) u101 101),Z308⟩,⟨(R u96 Z1232 96),Z4782,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5292,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,Z5875,Z2965,Z2965⟩⟩,⟨⟨Z539,Z3885,(R Z7313 u105 105),Z539⟩,⟨(R u21 Z1480 21),(R Z4951 u127 127),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2242,Z5454,Z2242,Z2242⟩,⟨Z3121,Z6288,Z3121,Z3121⟩⟩,⟨⟨Z695,Z4200,(R (R (R Z7514 u37 37) u89 89) u101 101),Z695⟩,⟨(R u96 Z1643 96),(R Z5055 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z5602,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3591,Z6846,(R Z189 u67 67)⟩,⟨Z1030,Z4688,(R Z7776 u105 105),Z1030⟩,⟨Z1870,Z5198,Z1870,Z1870⟩,⟨(R u118 Z2774 118),Z5764,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z341,Z3793,Z7066,Z341⟩,⟨(R u10 Z1317 10),(R Z4848 u127 127),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2136,Z5352,Z2136,Z2136⟩,⟨(R Z2994 u114 114),Z6008,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u10 Z567 10),Z4027,Z7368,(R u10 Z567 10)⟩,⟨(R u32 Z1521 32),Z4977,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z5492,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u54 54),(R Z6357 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z740,Z4276,(R (R (R Z7539 u37 37) u101 101) u105 105),Z740⟩,⟨Z1659,Z5071,Z1659,Z1659⟩,⟨(R u48 Z2458 48),Z5630,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3413,(R (R Z6616 u37 37) u101 101),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z249,Z3644,Z6886,Z249⟩,⟨Z1095,Z4736,(R (R Z7812 u37 37) u101 101),Z1095⟩,⟨Z1977,Z5224,Z1977,Z1977⟩,⟨Z2802,(R Z5813 u127 127),Z2802,Z2802⟩⟩,⟨⟨Z372,Z3831,Z7131,Z372⟩,⟨(R Z1385 u19 19),Z4907,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z5396 u127 127),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3041,(R Z6076 u105 105),Z3041,Z3041⟩⟩,⟨⟨Z634,Z4072,(R (R Z7403 u37 37) u101 101),Z634⟩,⟨(R u96 Z1559 96),Z5000,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,(R Z5541 u127 127),Z2331,Z2331⟩,⟨Z3235,(R (R (R Z6501 u37 37) u89 89) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z773,Z4344,(R (R (R Z7689 u37 37) u89 89) u101 101),Z773⟩,⟨(R Z1759 u114 114),Z5110,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2477 112),Z5657,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,(R Z6652 u105 105),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3496,Z6739,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z926,(R Z4512 u127 127),(R Z7720 u89 89),Z926⟩,⟨Z1822,Z5143,Z1822,Z1822⟩,⟨Z2648,Z5710,Z2648,Z2648⟩⟩,⟨⟨Z290,Z3703,(R Z6983 u89 89),Z290⟩,⟨(R Z1198 u85 85),Z4765,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2027 u101 101),Z5261,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u118 Z2870 118),Z5855,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3873,(R Z7157 u105 105),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1444 96),Z4928,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,Z5435,Z2224,Z2224⟩,⟨Z3094,Z6240,Z3094,Z3094⟩⟩,⟨⟨Z665,Z4152,(R (R (R Z7461 u37 37) u101 101) u105 105),Z665⟩,⟨(R Z1624 u127 127),Z5034,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2376 112),(R Z5585 u127 127),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z6558,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3536,Z6796,(R (R Z165 u2 2) u3 3)⟩,⟨(R u83 Z1016 83),(R Z4619 u127 127),(R Z7748 u105 105),(R u83 Z1016 83)⟩,⟨Z1852,Z5176,Z1852,Z1852⟩,⟨(R u49 Z2692 49),Z5738,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z320,Z3759,(R (R Z7015 u37 37) u101 101),Z320⟩,⟨(R u96 Z1241 96),Z4800,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5303,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z5942,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z3979,(R (R (R Z7345 u37 37) u89 89) u101 101),Z545⟩,⟨Z1485,Z4959,Z1485,Z1485⟩,⟨(R u48 Z2249 48),(R Z5463 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,(R Z6308 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z717,Z4220,(R (R Z7523 u37 37) u101 101),Z717⟩,⟨(R u96 Z1647 96),Z5059,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z5610,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3375,Z6598,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3615,Z6855,Z194⟩,⟨(R u21 Z1046 21),(R Z4707 u127 127),Z7784,(R u21 Z1046 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5203,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z5778 u127 127),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3799,Z7092,(R Z348 u67 67)⟩,⟨Z1351,Z4863,Z1351,Z1351⟩,⟨(R u10 Z2146 10),Z5363,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2999,Z6022,Z2999,Z2999⟩⟩,⟨⟨Z590,Z4039,(R (R Z7373 u37 37) u101 101),Z590⟩,⟨(R u32 Z1531 32),Z4982,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z5502 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3189 118),(R (R Z6369 u37 37) u101 101),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z747,Z4288,(R (R Z7544 u37 37) u101 101),Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5087 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2463 48),Z5636,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3422,(R (R Z6621 u37 37) u101 101),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z263,Z3651,Z6892,Z263⟩,⟨Z1133,Z4743,(R (R Z7816 u37 37) u101 101),Z1133⟩,⟨Z1996,Z5235,Z1996,Z1996⟩,⟨(R Z2813 u51 51),(R Z5822 u127 127),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z379,Z3848,(R (R Z7137 u37 37) u101 101),Z379⟩,⟨(R u83 Z1404 83),Z4911,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2192,Z5403,Z2192,Z2192⟩,⟨(R (R Z3050 u115 115) u127 127),Z6088,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z644 u9 9),Z4087,(R Z7434 u89 89),(R Z644 u9 9)⟩,⟨Z1572,Z5005,Z1572,Z1572⟩,⟨(R Z2344 u105 105),(R Z5558 u127 127),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6506 u89 89) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4400,(R Z7694 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u114 114),Z5118,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2481 112),Z5665,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,Z6697,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3512,Z6744,(R u65 Z67 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4543,(R Z7730 u89 89),(R (R Z933 u81 81) u114 114)⟩,⟨Z1828,(R Z5147 u127 127),Z1828,Z1828⟩,⟨(R (R Z2652 u50 50) u51 51),Z5718,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z294,Z3710,(R Z6989 u89 89),Z294⟩,⟨(R u32 Z1210 32),Z4770,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z5265,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),Z5864,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z3877,Z7168,Z518⟩,⟨(R u96 Z1451 96),Z4932,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2234,Z5439,Z2234,Z2234⟩,⟨Z3103,(R (R Z6261 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨Z669,Z4171,(R (R Z7466 u37 37) u101 101),Z669⟩,⟨(R u32 Z1632 32),Z5040,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z5589,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z6566,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z181,Z3555,(R Z6829 u89 89),Z181⟩,⟨(R u83 Z1021 83),(R Z4647 u127 127),Z7765,(R u83 Z1021 83)⟩,⟨Z1858,Z5184,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2712 113) 118),Z5745,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3763,Z7025,(R Z326 u3 3)⟩,⟨(R u96 Z1247 96),(R Z4812 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R Z5309 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z5956,Z2978,Z2978⟩⟩,⟨⟨Z554,Z3988,(R Z7352 u89 89),Z554⟩,⟨Z1508,(R Z4965 u127 127),Z1508,Z1508⟩,⟨(R u48 Z2259 48),(R Z5472 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u127 127),(R (R Z6318 u37 37) u101 101),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z721,Z4239,Z7528,Z721⟩,⟨(R u96 Z1651 96),Z5063,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R Z5616 u127 127),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3386,(R (R (R Z6604 u37 37) u101 101) u105 105),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3619,(R (R Z6860 u37 37) u101 101),(R u1 Z205 1)⟩,⟨(R u21 Z1056 21),(R Z4719 u127 127),(R (R (R Z7799 u37 37) u101 101) u105 105),(R u21 Z1056 21)⟩,⟨(R Z1950 u54 54),Z5211,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z5788 u127 127),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z353,Z3823,(R Z7119 u89 89),Z353⟩,⟨(R (R Z1357 u74 74) u89 89),Z4876,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u10 Z2156 10),Z5375,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3018,Z6045,Z3018,Z3018⟩⟩,⟨⟨Z616,Z4052,(R Z7380 u105 105),Z616⟩,⟨(R u32 Z1535 32),Z4989,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z5514,Z2305,Z2305⟩,⟨(R u118 Z3201 118),Z6380,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z762,Z4299,(R Z7549 u105 105),Z762⟩,⟨(R Z1734 u2 2),Z5092,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2468 48),(R Z5642 u127 127),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3430,(R (R Z6626 u37 37) u101 101),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3660,Z6899,(R Z270 u2 2)⟩,⟨(R u118 Z1139 118),Z4747,(R Z7827 u105 105),(R u118 Z1139 118)⟩,⟨(R Z2001 u37 37),Z5240,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z5834 u127 127),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩⟩,⟨⟨Z391,Z3855,Z7143,Z391⟩,⟨Z1413,Z4915,Z1413,Z1413⟩,⟨Z2201,(R Z5414 u127 127),Z2201,Z2201⟩,⟨Z3060,Z6116,Z3060,Z3060⟩⟩,⟨⟨Z648,Z4096,(R Z7438 u89 89),Z648⟩,⟨(R u32 Z1577 32),(R Z5011 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,Z5564,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6530 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4416,(R Z7702 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5125,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z5680,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3458,Z6713,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3465,(R Z6724 u105 105),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z894,Z4452,(R (R (R Z7708 u37 37) u89 89) u101 101),Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z5131,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2516 113),(R Z5692 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3679,(R Z6935 u89 89),Z282⟩,⟨(R u21 Z1164 21),Z4754,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2020,Z5250,Z2020,Z2020⟩,⟨Z2840,(R Z5842 u127 127),Z2840,Z2840⟩⟩,⟨⟨Z405,Z3861,(R (R Z7149 u37 37) u101 101),Z405⟩,⟨(R u32 Z1424 32),(R Z4920 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,Z5425,Z2208,Z2208⟩,⟨Z3077,(R (R Z6139 u37 37) u101 101),Z3077,Z3077⟩⟩,⟨⟨Z656,Z4115,(R Z7446 u105 105),Z656⟩,⟨(R u32 Z1582 32),(R Z5020 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z5570,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,(R (R Z6539 u37 37) u101 101),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3521,(R (R Z6771 u37 37) u101 101),Z158⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4576,Z7740,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1843,Z5160,Z1843,Z1843⟩,⟨Z2674,Z5728,Z2674,Z2674⟩⟩,⟨⟨Z299,Z3735,Z7006,Z299⟩,⟨(R u32 Z1219 32),Z4777,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5280,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R Z5870 u127 127),Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3882,Z7310,(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,Z4937,Z1466,Z1466⟩,⟨(R Z2239 u105 105),Z5445,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3115,Z6272,Z3115,Z3115⟩⟩,⟨⟨(R u10 Z678 10),Z4192,Z7487,(R u10 Z678 10)⟩,⟨(R u32 Z1639 32),Z5049,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R Z5597 u127 127),Z2401,Z2401⟩,⟨Z3352,(R Z6573 u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z186,Z3572,Z6839,Z186⟩,⟨Z1027,(R Z4671 u127 127),(R (R Z7773 u37 37) u101 101),Z1027⟩,⟨Z1867,(R Z5192 u127 127),Z1867,Z1867⟩,⟨(R u118 Z2768 118),(R Z5751 u127 127),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z335,Z3771,(R Z7061 u105 105),Z335⟩,⟨Z1307,(R Z4837 u127 127),Z1307,Z1307⟩,⟨(R (R Z2107 u9 9) u57 57),Z5343,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2988,(R (R Z6000 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨(R Z563 u67 67),Z4012,(R (R Z7362 u37 37) u101 101),(R Z563 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4972,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z5487 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z6342,Z3158,Z3158⟩⟩,⟨⟨Z737,Z4260,Z7533,Z737⟩,⟨(R u96 Z1656 96),Z5068,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R Z5624 u127 127),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3397,(R (R Z6613 u37 37) u101 101),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3639,(R Z6867 u105 105),(R u65 Z231 65)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4733,(R (R Z7805 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u118 Z1969 118),Z5216,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2796,(R Z5801 u127 127),Z2796,Z2796⟩⟩,⟨⟨Z360,Z3828,Z7128,Z360⟩,⟨Z1376,Z4904,Z1376,Z1376⟩,⟨(R (R Z2184 u74 74) u105 105),Z5384,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3028,Z6065,Z3028,Z3028⟩⟩,⟨⟨Z628,Z4064,Z7397,Z628⟩,⟨(R u96 Z1556 96),Z4995,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2317 u37 37),(R Z5520 u127 127),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3228,Z6394,Z3228,Z3228⟩⟩,⟨⟨Z769,Z4328,Z7562,Z769⟩,⟨Z1751,Z5100,Z1751,Z1751⟩,⟨(R u112 Z2474 112),(R Z5652 u127 127),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3437,(R Z6644 u105 105),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z6733,(R u65 Z28 65)⟩,⟨Z920,Z4476,(R (R Z7714 u89 89) u105 105),Z920⟩,⟨Z1819,Z5139,Z1819,Z1819⟩,⟨Z2645,(R Z5704 u127 127),Z2645,Z2645⟩⟩,⟨⟨Z287,Z3697,Z6944,Z287⟩,⟨(R u83 Z1191 83),Z4761,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2024 u101 101),Z5256,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2866 u54 54),(R Z5849 u127 127),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u10 Z472 10),Z3866,(R Z7154 u105 105),(R u10 Z472 10)⟩,⟨(R u32 Z1431 32),Z4924,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,Z5432,Z2212,Z2212⟩,⟨Z3086,Z6158,Z3086,Z3086⟩⟩,⟨⟨Z660,Z4123,(R Z7454 u105 105),Z660⟩,⟨(R u96 Z1603 96),(R Z5028 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z5582,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,(R Z6543 u105 105),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3528,(R (R Z6785 u37 37) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1010 u19 19),Z4604,(R (R Z7745 u37 37) u101 101),(R Z1010 u19 19)⟩,⟨Z1847,(R Z5171 u127 127),Z1847,Z1847⟩,⟨(R (R Z2678 u114 114) u115 115),Z5733,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z309,Z3741,(R (R Z7012 u37 37) u101 101),Z309⟩,⟨(R u96 Z1235 96),Z4784,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5293,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z5879,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z3886,Z7314,Z541⟩,⟨(R u21 Z1481 21),Z4953,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2243 48),Z5455,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),Z6290,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z705,Z4211,(R (R Z7515 u89 89) u105 105),Z705⟩,⟨(R u96 Z1644 96),(R Z5056 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z5603,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3359,Z6589,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3596,(R (R Z6848 u37 37) u101 101),(R Z190 u67 67)⟩,⟨Z1031,(R Z4692 u127 127),(R Z7779 u105 105),Z1031⟩,⟨Z1924,Z5200,Z1924,Z1924⟩,⟨(R u118 Z2775 118),(R Z5767 u127 127),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z342,Z3794,Z7067,Z342⟩,⟨(R u10 Z1324 10),Z4854,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2143 10),Z5353,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R Z2996 u114 114),Z6014,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u10 Z568 10),Z4028,Z7369,(R u10 Z568 10)⟩,⟨(R u32 Z1522 32),Z4979,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R Z5493 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R Z6359 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z742,Z4279,(R (R Z7540 u37 37) u101 101),Z742⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5072 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2460 48),(R Z5631 u127 127),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3417,(R (R Z6617 u37 37) u101 101),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z255,Z3645,Z6887,Z255⟩,⟨(R u21 Z1096 21),Z4737,(R (R Z7813 u37 37) u101 101),(R u21 Z1096 21)⟩,⟨Z1983,Z5225,Z1983,Z1983⟩,⟨Z2807,(R Z5815 u127 127),Z2807,Z2807⟩⟩,⟨⟨Z375,Z3832,Z7133,Z375⟩,⟨(R u83 Z1394 83),Z4908,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2188 u74 74),Z5397,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6077,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z638,Z4075,(R Z7404 u105 105),Z638⟩,⟨(R u96 Z1560 96),(R Z5001 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,Z5543,Z2337,Z2337⟩,⟨Z3236,(R (R (R Z6502 u37 37) u89 89) u101 101),Z3236,Z3236⟩⟩,⟨⟨Z774,Z4352,(R (R Z7690 u89 89) u105 105),Z774⟩,⟨Z1760,(R Z5114 u127 127),Z1760,Z1760⟩,⟨(R u112 Z2478 112),Z5658,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,Z6664,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3508,(R (R Z6740 u37 37) u101 101),(R u65 Z62 65)⟩,⟨(R Z930 u81 81),Z4516,(R Z7721 u89 89),(R Z930 u81 81)⟩,⟨Z1824,Z5144,Z1824,Z1824⟩,⟨(R (R Z2649 u50 50) u51 51),Z5712,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3704,(R (R (R Z6984 u37 37) u89 89) u101 101),Z291⟩,⟨(R u32 Z1203 32),(R Z4767 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2028,Z5262,Z2028,Z2028⟩,⟨(R u118 Z2878 118),(R Z5859 u127 127),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3874,Z7159,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1445 96),Z4929,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,Z5436,Z2225,Z2225⟩,⟨Z3099,(R Z6252 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z666,Z4156,(R (R Z7462 u37 37) u101 101),Z666⟩,⟨(R u32 Z1628 32),(R Z5035 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),(R Z5586 u127 127),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z6560,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z178,Z3540,Z6797,Z178⟩,⟨(R u83 Z1017 83),(R Z4620 u127 127),(R Z7751 u105 105),(R u83 Z1017 83)⟩,⟨Z1853,(R Z5177 u127 127),Z1853,Z1853⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z5742 u127 127),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨(R Z321 u3 3),Z3760,(R Z7016 u105 105),(R Z321 u3 3)⟩,⟨(R u96 Z1242 96),Z4803,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5304,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,Z5943,Z2973,Z2973⟩⟩,⟨⟨Z548,Z3980,(R (R Z7346 u89 89) u105 105),Z548⟩,⟨(R u21 Z1486 21),Z4960,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),Z5466,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,Z6311,Z3150,Z3150⟩⟩,⟨⟨(R Z718 u74 74),Z4228,(R Z7524 u105 105),(R Z718 u74 74)⟩,⟨(R u96 Z1648 96),Z5060,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z5611,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3382,(R (R (R Z6601 u37 37) u101 101) u105 105),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3616,(R (R (R Z6856 u37 37) u101 101) u105 105),(R u1 Z195 1)⟩,⟨(R u21 Z1050 21),(R Z4708 u127 127),Z7786,(R u21 Z1050 21)⟩,⟨(R Z1946 u37 37),Z5206,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z5781,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3800,Z7093,(R Z349 u67 67)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z4867 u127 127),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2153,Z5368,Z2153,Z2153⟩,⟨Z3005,Z6026,Z3005,Z3005⟩⟩,⟨⟨(R Z612 u74 74),Z4043,(R (R Z7374 u37 37) u101 101),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z4984,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z5505 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,(R (R Z6370 u37 37) u101 101),Z3191,Z3191⟩⟩,⟨⟨Z748,Z4291,(R (R Z7545 u37 37) u101 101),Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5089,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2464 48),(R Z5637 u127 127),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3424,(R (R Z6622 u37 37) u101 101),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z267,Z3654,(R (R Z6893 u37 37) u101 101),Z267⟩,⟨(R u118 Z1134 118),Z4744,(R (R Z7817 u37 37) u101 101),(R u118 Z1134 118)⟩,⟨Z1997,Z5236,Z1997,Z1997⟩,⟨Z2816,Z5830,Z2816,Z2816⟩⟩,⟨⟨Z380,Z3849,(R Z7138 u105 105),Z380⟩,⟨Z1405,Z4912,Z1405,Z1405⟩,⟨Z2193,(R Z5407 u127 127),Z2193,Z2193⟩,⟨(R (R Z3051 u115 115) u127 127),Z6090,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z645,Z4088,(R Z7435 u89 89),Z645⟩,⟨(R u32 Z1573 32),Z5006,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2345 u101 101),Z5561,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6512 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4404,(R (R (R Z7697 u37 37) u89 89) u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5120,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z5667,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,Z6700,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3514,Z6746,(R u65 Z68 65)⟩,⟨(R (R Z934 u81 81) u114 114),(R Z4551 u127 127),(R (R Z7733 u37 37) u101 101),(R (R Z934 u81 81) u114 114)⟩,⟨Z1830,Z5150,Z1830,Z1830⟩,⟨(R Z2653 u51 51),Z5719,(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z295,Z3716,(R Z6990 u89 89),Z295⟩,⟨(R u32 Z1212 32),Z4771,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5266,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),(R Z5865 u127 127),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z519,Z3878,Z7169,Z519⟩,⟨(R u96 Z1452 96),Z4933,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,Z5440,Z2235,Z2235⟩,⟨Z3104,(R (R Z6262 u37 37) u101 101),Z3104,Z3104⟩⟩,⟨⟨Z670,Z4172,(R (R Z7467 u37 37) u101 101),Z670⟩,⟨(R u32 Z1633 32),(R Z5041 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z5590,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,(R (R Z6569 u37 37) u101 101),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z182,Z3557,(R Z6830 u89 89),Z182⟩,⟨(R u83 Z1022 83),Z4652,Z7766,(R u83 Z1022 83)⟩,⟨Z1860,Z5185,Z1860,Z1860⟩,⟨(R u113 Z2718 113),(R Z5746 u127 127),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,Z3764,(R Z7057 u89 89),Z328⟩,⟨Z1255,Z4816,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R Z5312 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,Z5958,Z2979,Z2979⟩⟩,⟨⟨Z557,Z3991,(R (R Z7354 u37 37) u101 101),Z557⟩,⟨(R (R Z1513 u85 85) u89 89),Z4966,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5474,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3154 u127 127),(R (R Z6320 u37 37) u101 101),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4243,Z7529,(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5064,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z5618,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,(R (R Z6605 u37 37) u101 101),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3620,(R (R Z6861 u37 37) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1058 21),(R Z4720 u127 127),(R (R (R Z7800 u37 37) u101 101) u105 105),(R u21 Z1058 21)⟩,⟨(R u118 Z1962 118),Z5212,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2787,(R Z5795 u127 127),Z2787,Z2787⟩⟩,⟨⟨Z354,Z3824,(R (R (R Z7120 u37 37) u89 89) u101 101),Z354⟩,⟨(R (R Z1358 u74 74) u89 89),Z4883,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2157,Z5377,Z2157,Z2157⟩,⟨(R (R Z3020 u51 51) u57 57),Z6046,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4055,(R Z7382 u105 105),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),(R Z4990 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,Z5515,Z2307,Z2307⟩,⟨(R u118 Z3202 118),Z6389,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z763,Z4308,(R Z7550 u105 105),Z763⟩,⟨(R (R Z1735 u2 2) u50 50),Z5093,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2469 48),Z5645,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3432,(R (R Z6628 u37 37) u101 101),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z275,Z3671,(R Z6921 u89 89),Z275⟩,⟨(R u118 Z1140 118),Z4749,(R Z7829 u105 105),(R u118 Z1140 118)⟩,⟨Z2002,Z5241,Z2002,Z2002⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z5836 u127 127),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩⟩,⟨⟨Z392,Z3856,Z7144,Z392⟩,⟨(R u32 Z1414 32),Z4916,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,(R Z5417 u127 127),Z2202,Z2202⟩,⟨Z3066,Z6129,Z3066,Z3066⟩⟩,⟨⟨Z650,Z4100,(R Z7441 u89 89),Z650⟩,⟨(R u32 Z1578 32),Z5014,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z5565 u127 127),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6532 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4428,(R Z7703 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5126 u127 127),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z5681,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z6715,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z6725,(R u65 Z20 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4455,(R (R (R Z7709 u37 37) u89 89) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5133,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),Z5693,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3680,(R (R Z6938 u37 37) u101 101),Z283⟩,⟨(R Z1173 u19 19),Z4757,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2021,Z5251,Z2021,Z2021⟩,⟨(R Z2861 u54 54),Z5845,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R (R Z7150 u37 37) u101 101),(R u65 Z443 65)⟩,⟨(R u32 Z1425 32),Z4921,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z5427,Z2209,Z2209⟩,⟨Z3078,(R (R Z6140 u37 37) u101 101),Z3078,Z3078⟩⟩,⟨⟨Z657,Z4116,Z7450,Z657⟩,⟨(R u96 Z1599 96),Z5022,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R Z5571 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,(R (R Z6540 u37 37) u101 101),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3522,(R Z6772 u105 105),Z159⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4584,(R (R (R Z7741 u37 37) u101 101) u105 105),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1844,Z5163,Z1844,Z1844⟩,⟨(R (R Z2675 u114 114) u115 115),Z5730,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z300,Z3737,Z7008,Z300⟩,⟨(R u32 Z1221 32),Z4778,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5286,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R Z5871 u127 127),Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3883,Z7311,(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1474 21),Z4940,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2240,Z5447,Z2240,Z2240⟩,⟨Z3119,Z6282,Z3119,Z3119⟩⟩,⟨⟨Z679,Z4195,(R Z7512 u89 89),Z679⟩,⟨(R u32 Z1640 32),(R Z5050 u127 127),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z5598,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3353,(R Z6576 u105 105),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z187,Z3575,(R (R Z6840 u37 37) u101 101),Z187⟩,⟨Z1028,(R Z4672 u127 127),(R (R Z7774 u37 37) u101 101),Z1028⟩,⟨Z1868,Z5194,Z1868,Z1868⟩,⟨(R u118 Z2769 118),(R Z5752 u127 127),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z336,Z3773,Z7062,Z336⟩,⟨(R u10 Z1315 10),Z4841,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5347,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2991,(R Z6004 u105 105),Z2991,Z2991⟩⟩,⟨⟨(R Z564 u67 67),Z4015,Z7364,(R Z564 u67 67)⟩,⟨Z1519,Z4973,Z1519,Z1519⟩,⟨(R u112 Z2274 112),Z5488,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3164,Z6344,Z3164,Z3164⟩⟩,⟨⟨Z738,Z4264,Z7536,Z738⟩,⟨(R u96 Z1657 96),Z5069,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z5625,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R (R Z6614 u37 37) u101 101),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3641,Z6872,(R (R Z244 u85 85) u101 101)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4734,(R (R Z7806 u37 37) u101 101),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u118 Z1970 118),Z5217,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2797,Z5809,Z2797,Z2797⟩⟩,⟨⟨Z365,Z3829,(R (R Z7129 u37 37) u101 101),Z365⟩,⟨(R Z1381 u19 19),Z4905,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R (R Z2185 u74 74) u105 105),Z5385,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3029,(R (R Z6070 u37 37) u101 101),Z3029,Z3029⟩⟩,⟨⟨Z632,Z4067,(R Z7400 u89 89),Z632⟩,⟨(R u96 Z1557 96),Z4996,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,(R Z5531 u127 127),Z2318,Z2318⟩,⟨Z3233,Z6397,Z3233,Z3233⟩⟩,⟨⟨Z771,Z4332,Z7563,Z771⟩,⟨Z1753,(R Z5101 u127 127),Z1753,Z1753⟩,⟨(R u112 Z2475 112),Z5653,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3439,(R Z6648 u105 105),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3493,(R Z6737 u89 89),(R u65 Z30 65)⟩,⟨Z921,Z4492,(R (R Z7715 u89 89) u105 105),Z921⟩,⟨Z1820,Z5140,Z1820,Z1820⟩,⟨Z2646,(R Z5706 u127 127),Z2646,Z2646⟩⟩,⟨⟨Z288,Z3699,Z6945,Z288⟩,⟨(R u83 Z1192 83),Z4762,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R Z2025 u101 101),Z5258,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 Z2867 118),(R Z5851 u127 127),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u10 Z475 10),Z3868,(R Z7155 u105 105),(R u10 Z475 10)⟩,⟨(R u32 Z1432 32),Z4926,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,Z5433,Z2214,Z2214⟩,⟨Z3088,Z6160,Z3088,Z3088⟩⟩,⟨⟨Z663,Z4124,Z7455,Z663⟩,⟨(R u96 Z1604 96),Z5029,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R Z5583 u127 127),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,Z6548,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3531,Z6787,(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1014 u19 19),Z4611,(R (R Z7746 u37 37) u101 101),(R Z1014 u19 19)⟩,⟨Z1848,Z5172,Z1848,Z1848⟩,⟨(R Z2679 u115 115),Z5736,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z310,Z3756,(R (R Z7013 u37 37) u101 101),Z310⟩,⟨(R u96 Z1236 96),Z4792,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),(R Z5297 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z5923 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z3975,Z7318,Z542⟩,⟨(R u21 Z1483 21),Z4956,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),Z5459,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3131 u57 57),Z6293,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z706,Z4212,(R Z7519 u89 89),Z706⟩,⟨(R u96 Z1645 96),Z5057,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z5606,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3372,Z6590,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3613,(R Z6849 u105 105),(R Z191 u67 67)⟩,⟨Z1041,Z4699,(R Z7780 u105 105),Z1041⟩,⟨Z1937,Z5201,Z1937,Z1937⟩,⟨(R u118 Z2776 118),Z5768,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z346,Z3795,(R (R Z7074 u37 37) u101 101),Z346⟩,⟨(R u10 Z1327 10),Z4860,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2144,Z5357,Z2144,Z2144⟩,⟨(R Z2997 u114 114),Z6018,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u10 Z569 10),Z4031,(R (R (R Z7370 u37 37) u101 101) u105 105),(R u10 Z569 10)⟩,⟨(R u32 Z1523 32),Z4980,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z5498 u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),Z6361,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z745,Z4280,(R (R Z7542 u37 37) u101 101),Z745⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5077,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2461 48),Z5632,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,(R (R Z6618 u37 37) u101 101),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z261,Z3647,(R Z6890 u89 89),Z261⟩,⟨(R u21 Z1101 21),Z4738,(R (R Z7814 u37 37) u101 101),(R u21 Z1101 21)⟩,⟨Z1994,Z5226,Z1994,Z1994⟩,⟨(R Z2809 u51 51),(R Z5816 u127 127),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z377,Z3842,Z7135,Z377⟩,⟨(R u83 Z1395 83),Z4909,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2189,Z5398,Z2189,Z2189⟩,⟨(R (R Z3047 u115 115) u127 127),Z6078,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R Z639 u9 9),Z4080,Z7408,(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z5002,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2342 u101 101) u105 105),Z5547,(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,⟨Z3264,(R (R (R Z6503 u37 37) u89 89) u101 101),Z3264,Z3264⟩⟩,⟨⟨Z775,Z4384,(R Z7691 u89 89),Z775⟩,⟨(R Z1761 u114 114),Z5116,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2479 112),Z5661,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,Z6668,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3509,(R Z6741 u105 105),(R u65 Z64 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4528,(R Z7728 u89 89),(R (R Z931 u81 81) u114 114)⟩,⟨Z1825,Z5145,Z1825,Z1825⟩,⟨(R (R Z2650 u50 50) u51 51),Z5715,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z292,Z3706,(R (R Z6985 u89 89) u105 105),Z292⟩,⟨(R u32 Z1206 32),Z4768,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2029 u101 101),Z5263,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u118 Z2879 118),(R Z5861 u127 127),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3875,Z7161,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1446 96),Z4930,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,Z5437,Z2232,Z2232⟩,⟨Z3100,Z6253,Z3100,Z3100⟩⟩,⟨⟨Z667,Z4164,(R (R Z7464 u37 37) u101 101),Z667⟩,⟨(R u32 Z1629 32),Z5036,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z5587,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3331,Z6561,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z179,Z3543,(R (R Z6798 u37 37) u101 101),Z179⟩,⟨(R u83 Z1018 83),Z4632,(R Z7752 u105 105),(R u83 Z1018 83)⟩,⟨Z1854,(R Z5182 u127 127),Z1854,Z1854⟩,⟨(R u49 (R u21 Z2699 21) 49),Z5743,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3761,(R Z7019 u105 105),(R Z322 u3 3)⟩,⟨(R u96 Z1244 96),Z4806,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5305,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2975,Z5951,Z2975,Z2975⟩⟩,⟨⟨Z550,Z3984,(R Z7347 u89 89),Z550⟩,⟨Z1489,Z4963,Z1489,Z1489⟩,⟨(R u48 Z2254 48),Z5467,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,Z6313,Z3151,Z3151⟩⟩,⟨⟨(R Z719 u74 74),Z4232,Z7525,(R Z719 u74 74)⟩,⟨(R u96 Z1649 96),Z5061,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z5612,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,(R (R (R Z6602 u37 37) u101 101) u105 105),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3617,(R (R Z6857 u37 37) u101 101),(R u1 Z199 1)⟩,⟨(R u21 Z1051 21),Z4711,Z7795,(R u21 Z1051 21)⟩,⟨(R (R Z1947 u37 37) u54 54),Z5208,(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z5782 u127 127),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3820,Z7094,(R Z351 u67 67)⟩,⟨(R Z1355 u89 89),Z4869,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u10 Z2154 10),Z5371,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3006,Z6030,Z3006,Z3006⟩⟩,⟨⟨(R Z613 u74 74),(R Z4047 u127 127),(R (R Z7375 u37 37) u101 101),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z4985,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z5507 u127 127),Z2295,Z2295⟩,⟨(R u118 Z3192 118),(R (R Z6372 u37 37) u101 101),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z749,Z4295,(R Z7546 u105 105),Z749⟩,⟨Z1712,Z5090,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z5638,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3427,(R (R Z6623 u37 37) u101 101),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3656,(R Z6894 u105 105),(R Z268 u2 2)⟩,⟨(R u118 Z1137 118),Z4745,(R Z7820 u105 105),(R u118 Z1137 118)⟩,⟨(R Z1998 u37 37),Z5237,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2823,(R Z5831 u127 127),Z2823,Z2823⟩⟩,⟨⟨Z385,Z3852,Z7139,Z385⟩,⟨(R u83 Z1406 83),Z4913,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2199,Z5410,Z2199,Z2199⟩,⟨Z3052,Z6092,Z3052,Z3052⟩⟩,⟨⟨Z646,Z4091,(R (R (R Z7436 u37 37) u89 89) u101 101),Z646⟩,⟨(R u32 Z1575 32),Z5007,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2346 u101 101) u105 105),Z5562,(R (R Z2346 u101 101) u105 105),(R (R Z2346 u101 101) u105 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6524 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4411,(R (R Z7698 u89 89) u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5121,Z1770,Z1770⟩,⟨(R u112 Z2483 112),(R Z5671 u127 127),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,Z6701,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3515,Z6747,(R u65 Z71 65)⟩,⟨(R u83 Z967 83),Z4560,Z7737,(R u83 Z967 83)⟩,⟨Z1834,Z5152,Z1834,Z1834⟩,⟨Z2671,Z5720,Z2671,Z2671⟩⟩,⟨⟨Z296,Z3719,(R (R Z6993 u37 37) u101 101),Z296⟩,⟨(R u32 Z1215 32),Z4773,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z5267 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),Z5866,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z522,Z3879,Z7172,Z522⟩,⟨(R u96 Z1456 96),Z4934,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u105 105),Z5441,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3105,(R (R Z6264 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z671,Z4179,(R Z7468 u105 105),Z671⟩,⟨(R u32 Z1634 32),Z5042,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2388 112),Z5591,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,(R (R Z6570 u37 37) u101 101),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z183,Z3559,(R (R (R Z6831 u37 37) u89 89) u101 101),Z183⟩,⟨(R u83 Z1023 83),Z4656,(R (R (R Z7769 u37 37) u101 101) u105 105),(R u83 Z1023 83)⟩,⟨Z1863,(R Z5186 u127 127),Z1863,Z1863⟩,⟨(R u118 Z2762 118),Z5748,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z329,Z3765,Z7058,Z329⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4825 u127 127),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5314,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,Z5966,Z2982,Z2982⟩⟩,⟨⟨(R Z559 u67 67),Z3992,(R Z7355 u105 105),(R Z559 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4969,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z5476,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u127 127),Z6328,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z724,Z4248,Z7530,Z724⟩,⟨(R u96 Z1653 96),Z5065,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z5619,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R (R Z6606 u37 37) u101 101),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3632,(R (R Z6862 u37 37) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1062 21),Z4723,(R (R (R Z7801 u37 37) u101 101) u105 105),(R u21 Z1062 21)⟩,⟨(R u118 Z1966 118),Z5213,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2789,Z5796,Z2789,Z2789⟩⟩,⟨⟨Z356,Z3825,(R (R Z7121 u89 89) u105 105),Z356⟩,⟨(R Z1359 u74 74),(R Z4900 u127 127),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,(R Z5381 u127 127),Z2176,Z2176⟩,⟨(R (R Z3021 u51 51) u57 57),Z6048,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4056,Z7387,Z618⟩,⟨(R u96 Z1547 96),Z4991,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z5516,Z2308,Z2308⟩,⟨(R u118 Z3204 118),Z6390,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z764,(R Z4311 u127 127),(R Z7551 u105 105),Z764⟩,⟨(R (R Z1736 u2 2) u50 50),Z5095,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2471 48),(R Z5646 u127 127),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,(R Z6629 u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z276,Z3672,(R (R Z6924 u37 37) u101 101),Z276⟩,⟨(R u118 Z1141 118),(R Z4750 u127 127),(R Z7830 u105 105),(R u118 Z1141 118)⟩,⟨Z2009,Z5242,Z2009,Z2009⟩,⟨(R Z2836 u115 115),(R Z5837 u127 127),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z401,Z3858,(R (R (R Z7145 u37 37) u101 101) u105 105),Z401⟩,⟨(R u32 Z1418 32),Z4917,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,Z5418,Z2203,Z2203⟩,⟨Z3067,Z6133,Z3067,Z3067⟩⟩,⟨⟨Z651,Z4103,(R Z7443 u89 89),Z651⟩,⟨(R u32 Z1579 32),Z5015,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z5566,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3317,Z6533,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4432,(R Z7704 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5127,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R Z5686 u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,Z6716,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z6728,(R u65 Z21 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z4467 u127 127),(R (R (R Z7710 u37 37) u89 89) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5137 u127 127),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z5700,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z284,Z3684,(R Z6939 u105 105),Z284⟩,⟨(R u83 Z1180 83),Z4758,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2022,Z5252,Z2022,Z2022⟩,⟨(R Z2864 u54 54),(R Z5846 u127 127),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3863,(R (R Z7151 u37 37) u101 101),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1426 32),Z4922,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2210,(R Z5430 u127 127),Z2210,Z2210⟩,⟨Z3080,Z6148,Z3080,Z3080⟩⟩,⟨⟨Z658,(R Z4119 u127 127),Z7451,Z658⟩,⟨(R u96 Z1600 96),Z5024,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R Z5580 u127 127),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R Z6541 u105 105),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z160,Z3524,(R Z6782 u89 89),Z160⟩,⟨Z989,(R Z4588 u127 127),(R (R Z7742 u37 37) u101 101),Z989⟩,⟨Z1845,(R Z5164 u127 127),Z1845,Z1845⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z5731 u127 127),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z302,Z3738,(R (R (R Z7009 u37 37) u101 101) u105 105),Z302⟩,⟨(R u96 Z1229 96),Z4779,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5287,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R Z5872 u127 127),Z2962,Z2962⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3884,(R (R Z7312 u37 37) u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1477 21),Z4946,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2241 u105 105),(R Z5453 u127 127),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3120,Z6284,Z3120,Z3120⟩⟩,⟨⟨Z680,Z4196,(R Z7513 u89 89),Z680⟩,⟨(R u32 Z1642 32),(R Z5053 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z5601,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3355,Z6578,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3579,Z6845,(R Z188 u67 67)⟩,⟨Z1029,Z4676,(R (R Z7775 u37 37) u101 101),Z1029⟩,⟨Z1869,Z5197,Z1869,Z1869⟩,⟨(R u118 Z2770 118),(R Z5760 u127 127),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z340,Z3774,Z7064,Z340⟩,⟨Z1316,Z4843,Z1316,Z1316⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5351 u127 127),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2993 u114 114),Z6006,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z565,Z4023,Z7367,Z565⟩,⟨(R u32 Z1520 32),Z4974,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z5489,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u54 54),Z6348,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z739,Z4272,Z7538,Z739⟩,⟨(R u96 Z1658 96),Z5070,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z5626,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3412,(R (R Z6615 u37 37) u101 101),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3642,Z6885,Z247⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4735,(R (R Z7807 u37 37) u101 101),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z1972 u101 101),Z5222,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2801,(R Z5810 u127 127),Z2801,Z2801⟩⟩,⟨⟨Z366,Z3830,(R Z7130 u105 105),Z366⟩,⟨Z1383,Z4906,Z1383,Z1383⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z5389 u127 127),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3035,(R (R Z6072 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z633,Z4068,Z7401,Z633⟩,⟨(R u96 Z1558 96),Z4997,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2319 u37 37),Z5537,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3234,(R Z6497 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z772,Z4336,(R Z7688 u89 89),Z772⟩,⟨Z1756,Z5104,Z1756,Z1756⟩,⟨(R u112 Z2476 112),Z5656,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3443,(R Z6649 u105 105),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,Z6738,(R u65 Z32 65)⟩,⟨Z923,Z4508,(R (R Z7716 u89 89) u105 105),Z923⟩,⟨Z1821,Z5141,Z1821,Z1821⟩,⟨Z2647,(R Z5707 u127 127),Z2647,Z2647⟩⟩,⟨⟨Z289,Z3701,(R (R Z6951 u37 37) u101 101),Z289⟩,⟨(R u83 Z1193 83),Z4763,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2026 u101 101),Z5259,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u118 Z2869 118),(R Z5852 u127 127),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u10 Z478 10),Z3869,(R Z7156 u105 105),(R u10 Z478 10)⟩,⟨(R u96 Z1440 96),Z4927,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z5434,Z2223,Z2223⟩,⟨Z3092,Z6162,Z3092,Z3092⟩⟩,⟨⟨Z664,Z4147,Z7458,Z664⟩,⟨(R u96 Z1606 96),Z5030,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z5584,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z6557,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3533,Z6790,(R (R Z164 u2 2) u3 3)⟩,⟨Z1015,Z4616,(R (R Z7747 u37 37) u101 101),Z1015⟩,⟨Z1850,Z5173,Z1850,Z1850⟩,⟨Z2681,(R Z5737 u127 127),Z2681,Z2681⟩⟩,⟨⟨Z315,Z3758,(R (R Z7014 u37 37) u101 101),Z315⟩,⟨(R u96 Z1238 96),(R Z4798 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5298,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z5930,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z3976,Z7319,Z544⟩,⟨(R u21 Z1484 21),Z4957,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),Z5462,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3137,Z6294,Z3137,Z3137⟩⟩,⟨⟨Z707,Z4216,Z7522,Z707⟩,⟨(R u96 Z1646 96),Z5058,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z5607 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3614,Z6853,(R Z192 u67 67)⟩,⟨(R u21 Z1044 21),Z4704,(R Z7781 u105 105),(R u21 Z1044 21)⟩,⟨Z1942,Z5202,Z1942,Z1942⟩,⟨(R u118 Z2780 118),(R Z5773 u127 127),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3797,(R (R Z7087 u37 37) u101 101),(R Z347 u67 67)⟩,⟨Z1348,Z4861,Z1348,Z1348⟩,⟨(R u10 Z2145 10),(R Z5362 u127 127),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z2998 u114 114),Z6020,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u10 Z580 10),Z4035,(R (R Z7371 u37 37) u101 101),(R u10 Z580 10)⟩,⟨(R u32 Z1530 32),Z4981,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z5501,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u54 54),Z6365,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z746,Z4283,(R (R Z7543 u37 37) u101 101),Z746⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5083,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2462 48),Z5633,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,(R (R Z6620 u37 37) u101 101),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z262,Z3649,Z6891,Z262⟩,⟨(R Z1121 u54 54),Z4740,(R (R Z7815 u37 37) u101 101),(R Z1121 u54 54)⟩,⟨Z1995,Z5228,Z1995,Z1995⟩,⟨(R Z2810 u51 51),Z5817,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z378,Z3847,Z7136,Z378⟩,⟨(R u83 Z1403 83),Z4910,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2191,(R Z5402 u127 127),Z2191,Z2191⟩,⟨(R Z3049 u115 115),Z6080,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z643 u9 9),Z4084,Z7410,(R Z643 u9 9)⟩,⟨Z1570,Z5003,Z1570,Z1570⟩,⟨(R (R Z2343 u101 101) u105 105),(R Z5550 u127 127),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z777,Z4396,(R Z7693 u89 89),Z777⟩,⟨(R Z1762 u114 114),Z5117,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2480 112),(R Z5662 u127 127),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,Z6672,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3510,Z6742,(R u65 Z65 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4536,(R Z7729 u89 89),(R (R Z932 u81 81) u114 114)⟩,⟨Z1827,Z5146,Z1827,Z1827⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z5716 u127 127),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z293,Z3708,(R Z6986 u89 89),Z293⟩,⟨(R u32 Z1209 32),Z4769,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,Z5264,Z2030,Z2030⟩,⟨Z2891,(R Z5862 u127 127),Z2891,Z2891⟩⟩,⟨⟨Z512,Z3876,Z7162,Z512⟩,⟨(R u96 Z1450 96),Z4931,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2233,Z5438,Z2233,Z2233⟩,⟨Z3101,Z6257,Z3101,Z3101⟩⟩,⟨⟨Z668,Z4168,(R (R Z7465 u37 37) u101 101),Z668⟩,⟨(R u32 Z1630 32),Z5037,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2385 112),Z5588,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,Z6565,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z180,Z3553,Z6800,Z180⟩,⟨(R u83 Z1019 83),Z4639,Z7758,(R u83 Z1019 83)⟩,⟨Z1856,Z5183,Z1856,Z1856⟩,⟨(R u118 (R u113 Z2708 113) 118),Z5744,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3762,(R Z7020 u105 105),(R Z323 u3 3)⟩,⟨(R u96 Z1245 96),Z4810,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R Z5306 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2976,Z5954,Z2976,Z2976⟩⟩,⟨⟨Z551,Z3987,(R Z7350 u89 89),Z551⟩,⟨Z1502,Z4964,Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z5468,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u127 127),(R (R Z6317 u37 37) u101 101),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4236,Z7527,(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z5062,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z5615,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,(R (R (R Z6603 u37 37) u101 101) u105 105),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3618,(R (R Z6859 u37 37) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1052 21),Z4715,(R (R (R Z7797 u37 37) u101 101) u105 105),(R u21 Z1052 21)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5209,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z5785 u127 127),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3821,(R Z7118 u89 89),(R Z352 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z4875 u127 127),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u10 Z2155 10),(R Z5372 u127 127),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3009,Z6040,Z3009,Z3009⟩⟩,⟨⟨(R Z614 u74 74),Z4051,(R (R Z7376 u37 37) u101 101),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z4986,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R Z5508 u127 127),Z2302,Z2302⟩,⟨(R u118 Z3193 118),(R Z6373 u105 105),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z761,Z4296,(R Z7548 u105 105),Z761⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z5641,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3428,(R (R Z6624 u37 37) u101 101),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3658,Z6895,(R Z269 u2 2)⟩,⟨Z1138,Z4746,(R Z7822 u105 105),Z1138⟩,⟨(R Z1999 u37 37),Z5239,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2829,Z5833,Z2829,Z2829⟩⟩,⟨⟨Z386,Z3854,Z7141,Z386⟩,⟨(R Z1409 u89 89),Z4914,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2200,(R Z5411 u127 127),Z2200,Z2200⟩,⟨Z3054,Z6094,Z3054,Z3054⟩⟩,⟨⟨Z647,Z4095,(R (R Z7437 u89 89) u105 105),Z647⟩,⟨(R u32 Z1576 32),Z5010,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2347 u101 101) u105 105),Z5563,(R (R Z2347 u101 101) u105 105),(R (R Z2347 u101 101) u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6525 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4415,(R Z7699 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1787 u3 3),Z5122,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2484 112),(R Z5679 u127 127),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,Z6710,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3517,Z6765,(R Z87 u74 74)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4564,Z7738,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1838,(R Z5156 u127 127),Z1838,Z1838⟩,⟨Z2672,(R Z5724 u127 127),Z2672,Z2672⟩⟩,⟨⟨Z297,Z3730,(R (R Z7001 u37 37) u101 101),Z297⟩,⟨(R u32 Z1216 32),Z4774,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5269,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z5867 u127 127),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z531,Z3880,(R Z7296 u89 89),Z531⟩,⟨(R u96 Z1457 96),Z4935,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u105 105),(R Z5442 u127 127),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3108,(R Z6265 u105 105),Z3108,Z3108⟩⟩,⟨⟨(R u10 Z676 10),(R Z4187 u127 127),(R Z7471 u105 105),(R u10 Z676 10)⟩,⟨(R u32 Z1636 32),Z5045,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z5592,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,(R (R Z6571 u37 37) u101 101),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z184,Z3560,(R (R Z6832 u89 89) u105 105),Z184⟩,⟨(R u83 Z1024 83),Z4663,(R (R Z7770 u37 37) u101 101),(R u83 Z1024 83)⟩,⟨Z1865,(R Z5189 u127 127),Z1865,Z1865⟩,⟨(R u118 Z2763 118),(R Z5749 u127 127),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z330,Z3767,Z7059,Z330⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4828,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5331,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,Z5994,Z2984,Z2984⟩⟩,⟨⟨(R Z560 u67 67),Z3996,Z7359,(R Z560 u67 67)⟩,⟨(R Z1516 u85 85),Z4970,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2266,(R Z5480 u127 127),Z2266,Z2266⟩,⟨Z3156,Z6336,Z3156,Z3156⟩⟩,⟨⟨Z735,(R Z4251 u127 127),(R (R Z7531 u37 37) u101 101),Z735⟩,⟨(R u96 Z1654 96),Z5066,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z5620,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,(R (R Z6607 u37 37) u101 101),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3633,(R Z6863 u105 105),(R u65 Z221 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),(R Z4727 u127 127),(R (R (R Z7802 u37 37) u101 101) u105 105),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u118 Z1967 118),Z5214,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2791,Z5797,Z2791,Z2791⟩⟩,⟨⟨Z357,Z3826,(R Z7122 u89 89),Z357⟩,⟨Z1360,(R Z4902 u127 127),Z1360,Z1360⟩,⟨Z2179,Z5382,Z2179,Z2179⟩,⟨(R (R Z3023 u51 51) u57 57),Z6061,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4060,Z7394,Z621⟩,⟨(R u96 Z1548 96),Z4992,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z5518,Z2314,Z2314⟩,⟨Z3207,Z6392,Z3207,Z3207⟩⟩,⟨⟨Z765,Z4319,Z7556,Z765⟩,⟨(R (R Z1737 u2 2) u50 50),Z5096,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),(R Z5649 u127 127),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3434,(R Z6632 u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z277,Z3675,(R Z6925 u105 105),Z277⟩,⟨(R Z1142 u85 85),Z4751,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2010,Z5247,Z2010,Z2010⟩,⟨(R (R Z2838 u115 115) u127 127),Z5838,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨Z403,Z3859,(R (R Z7146 u37 37) u101 101),Z403⟩,⟨(R u32 Z1419 32),Z4918,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,Z5420,Z2204,Z2204⟩,⟨Z3074,(R (R Z6137 u37 37) u101 101),Z3074,Z3074⟩⟩,⟨⟨Z652,Z4107,Z7444,Z652⟩,⟨(R u32 Z1580 32),Z5016,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z5567,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R (R Z6537 u37 37) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4436,(R (R (R (R Z7705 u37 37) u89 89) u101 101) u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5128,Z1796,Z1796⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z5687,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3463,(R Z6720 u89 89),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40104 ok40104)
