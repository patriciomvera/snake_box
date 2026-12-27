import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39085 : Store4 := (node (node (node (node (node (node (lf 17314627594) (lf 3260715) (lf 8781388847497343172622) (lf 17314627594)) (node (lf 57727112224777) (lf 954862087988478004) (lf 9224444009022999085138) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 7822230222052832739358) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803241) (lf 141303753916436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828892453707908) (lf 3539297) (lf 16375513108) (lf 918828892453707908)) (node (lf 16174686383) (lf 1144034163059310682) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 6863008546213539004462) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 127554154201126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118207768879251) (lf 783705504496336912) (lf 7748515301152875118618) (lf 118207768879251)) (node (lf 138001394393243) (lf 6862891440528599253016) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631495) (lf 9371873840927309676616) (lf 122609976631495) (lf 122609976631495)) (node (lf 13946306040904549089338) (lf 78074452492296) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 103914386186381) (lf 819744752982736926) (lf 1126008766681628710) (lf 103914386186381)) (node (lf 1564861) (lf 6862945485923151052828) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 882794047046451212) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 9002650696090946486284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 135249460641806) (lf 40134926082057)) (node (lf 3959791627) (lf 1135007172595253302) (lf 3959791627) (lf 3959791627)) (node (lf 14832738501) (lf 9150422816960100646942) (lf 14832738501) (lf 14832738501)) (node (lf 16913399980) (lf 1157559254720086038) (lf 16913399980) (lf 16913399980))) (node (node (lf 113260302041231) (lf 3457393) (lf 10066640918) (lf 113260302041231)) (node (lf 134152768102564) (lf 7526956208386795044880) (lf 134152768102564) (lf 134152768102564)) (node (lf 1522266157846519874) (lf 9371846805035894243374) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135041812513849524) (lf 17248927854) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107210760) (lf 702645109250031640) (lf 107763145932836) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 7822131139562495524888) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 9372063014101892137072) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227619388) (lf 7231799291609604079624) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86440483642843358226989070) (lf 819747502097350696) (lf 130855037943876) (lf 86440483642843358226989070)) (node (lf 565315) (lf 9371765730346996776988) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 141296773791758) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 9076491715581447454732) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652502148) (lf 3490121) (lf 738672804676943892) (lf 900812294652502148)) (node (lf 12684992677) (lf 963880282359513160) (lf 12684992677) (lf 12684992677)) (node (lf 61029271330831) (lf 9371927861033094037534) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507191861423) (lf 1157540563290570778) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 97316511015053) (lf 3539321) (lf 8781532967083465801750) (lf 97316511015053)) (node (lf 135252682399894) (lf 7526983229984559317008) (lf 135252682399894) (lf 135252682399894)) (node (lf 64327135158293) (lf 9372080992216517935150) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 1126007667169984545) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50031738707979) (lf 1116982327987077144) (lf 9076689887159191650340) (lf 50031738707979)) (node (lf 4228341791) (lf 9371765728147973521432) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185242) (lf 738665108095639560) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69826975227999) (lf 9224110701968642834440) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270361) (lf 837764099630121004) (lf 134155988795496) (lf 270361)) (node (lf 116561924366468) (lf 9371909845535072895004) (lf 116561924366468) (lf 116561924366468)) (node (lf 778273) (lf 1044923633766301710) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 134149814779916) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217805837) (lf 3539285) (lf 1107975676205760532) (lf 42334217805837)) (node (lf 1071961176731410574) (lf 1135020366734786638) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491847) (lf 8855364989270316662824) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074449) (lf 945846087204503585) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 3473791) (lf 10335076378) (lf 46732801155093)) (node (lf 12416622761) (lf 9371783738148436525072) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9372062982216054931510) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1157555961688080488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 981871590655615122) (lf 918820090991370268) (lf 14093533222) (lf 981871590655615122)) (node (lf 17114325167) (lf 6198817663272125448220) (lf 17114325167) (lf 17114325167)) (node (lf 16846119067) (lf 1107974028146950152) (lf 16846119067) (lf 16846119067)) (node (lf 1056895) (lf 135249057988616) (lf 1056895) (lf 1056895))) (node (node (lf 99517413499013) (lf 918829992434565166) (lf 9076843027138708570180) (lf 99517413499013)) (node (lf 57729259970569) (lf 7379472335485979164702) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 8657354772) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 82472901722126) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 10872832132) (lf 3506477) (lf 891790796242862094) (lf 10872832132)) (node (lf 89464347826477860678565896) (lf 1116991674574110772) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14631420108) (lf 7600878300367170224158) (lf 14631420108) (lf 14631420108)) (node (lf 136355549880488) (lf 725164212468531222) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 25840603766799) (lf 3260771) (lf 1126007667169984532) (lf 25840603766799)) (node (lf 11879653521) (lf 1144046255204073539) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 7379535394676855488558) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 141303619682342) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985488019) (lf 900809545336029200) (lf 7748524308352129875994) (lf 100615985488019)) (node (lf 1126004373065261210) (lf 7895909108658213191704) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211661586583) (lf 9372081008709192351820) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229403) (lf 9076437670186895654920) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 990895282853224602) (lf 918823944785068062) (lf 1108000964973576230) (lf 990895282853224602)) (node (lf 2105535) (lf 6862963500321660567580) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 1157533965281181708) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 738667307118788620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 8781532962685419290638) (lf 92918464454789)) (node (lf 7181033483) (lf 954865386523361338) (lf 7181033483) (lf 7181033483)) (node (lf 14832738445) (lf 8043681222930297585694) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 738678859909857306) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 3178869) (lf 1071939182068547606) (lf 9346855575561)) (node (lf 65424767508519) (lf 9297843639466133225488) (lf 65424767508519) (lf 65424767508519)) (node (lf 133604958691475) (lf 8043735274921919152174) (lf 133604958691475) (lf 133604958691475)) (node (lf 69827109511223) (lf 16510099574) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 101165808427158) (lf 783715955561054232) (lf 130852890460196) (lf 101165808427158)) (node (lf 12685107373) (lf 9371657641756916432920) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 88520082333708) (lf 5973385241) (lf 5973385241)) (node (lf 16980599029) (lf 9076473698983914684424) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550765582) (lf 927833893154439208) (lf 115462009143366) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 7822257242551085383708) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 738668412871671822) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 8781388846397831544844) (lf 3522833) (lf 3522833)))) (node (node (node (lf 106507) (lf 3457357) (lf 10334978068) (lf 106507)) (node (lf 1433647) (lf 1144024267454660680) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 8855220874082240544808) (lf 14027448519) (lf 14027448519)) (node (lf 131957436039342) (lf 1107974029354909722) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 97316510998665) (lf 3342715) (lf 9076689879462610255894) (lf 97316510998665)) (node (lf 3825655833) (lf 9297870661063897497616) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 9371909858729212428340) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371822262) (lf 1157552660871446598) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10404369013426501148682) (lf 711654507528044572) (lf 9002956954059747770404) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 7822320290746845429784) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439131) (lf 10805641224) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186097745982) (lf 945830694041731080) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 927836092177694764) (lf 135255903092846) (lf 1319065)) (node (lf 1468216364308684866) (lf 9371927859933582409756) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729169) (lf 1157555955648282638) (lf 729169) (lf 729169)) (node (lf 3375389) (lf 9224254819355742208012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 86321394720901) (lf 3539287) (lf 108856349081620) (lf 86321394720901)) (node (lf 3288719401) (lf 1080980469741125716) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125265038) (lf 9372026945722454507560) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789224625) (lf 1071946878649925665) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243039680132481045) (lf 117658683621443) (lf 1071941381091803162) (lf 1243039680132481045)) (node (lf 16711622825) (lf 7896107262643771342864) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 8043699252721969889338) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410315284712) (lf 1108016361022341230) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286173) (lf 963856087936163868) (lf 16509747238) (lf 1286173)) (node (lf 516145) (lf 6715326497336932417564) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 88520081440780) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 8560181037701221892104) (lf 2105599) (lf 2105599))) (node (node (lf 810740302977712260) (lf 963865988708352046) (lf 9224444001326417690692) (lf 810740302977712260)) (node (lf 99135754527527676485861384) (lf 8043555122140730982430) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 876611) (lf 107756703195156) (lf 876611) (lf 876611)) (node (lf 3162407) (lf 9076473702282449567758) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 11074117765) (lf 3522871) (lf 1107963581577871374) (lf 11074117765)) (node (lf 1044936280432255140) (lf 900819991971561526) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679437) (lf 9371765731446508404766) (lf 1679437) (lf 1679437)) (node (lf 8255299691) (lf 141297310810134) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961448981879765196810) (lf 3211625) (lf 1108019656671526932) (lf 9961448981879765196810)) (node (lf 33538661720085) (lf 5756068777307456864272) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 8043618181331607306286) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 13154656324) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963857191877664914) (lf 954852740864573456) (lf 882795691481808932) (lf 963857191877664914)) (node (lf 1548349) (lf 6198817661073102192664) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 9372081009808703979598) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663513306) (lf 882780298318872584) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044242358287) (lf 981874339568369694) (lf 1099009158747635750) (lf 17044242358287)) (node (lf 2105533) (lf 7822203199355556839452) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 1157552656979132428) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 82472767504396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111941) (lf 3162439) (lf 9076689875064563744782) (lf 110512261111941)) (node (lf 1342130966965370890) (lf 1080966176089964602) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027432077) (lf 8043708244528061857822) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 10335035418) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898505) (lf 3277175) (lf 108861718052886) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 7895909104260166680592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380739747986) (lf 9371900848231422787630) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684412239320891446) (lf 891820489163980868) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 17044376608779) (lf 900809545872900120) (lf 7748515306650433257508) (lf 17044376608779)) (node (lf 12685058205) (lf 7895963151853741735960) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 137449759055994) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 9002704737087451774984) (lf 16980598973) (lf 16980598973))) (node (node (lf 122606218043535) (lf 1080956280485314600) (lf 135253218738246) (lf 122606218043535)) (node (lf 117111747322053) (lf 9297996768450533867548) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 141296773939214) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 1044912086343532556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155085) (lf 3457359) (lf 1107970178647539732) (lf 1155085)) (node (lf 7449468967) (lf 1080976071694614604) (lf 7449468967) (lf 7449468967)) (node (lf 114912858267791) (lf 9371765736944066543656) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323209296) (lf 90168610832420) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 9076870023447705403414) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 6715398548333900709904) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 9297996782744185028662) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 1157552661676752978) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 783715955829489692) (lf 9224416962136467374116) (lf 102814874558611)) (node (lf 12819325111) (lf 9298059816646293913624) (lf 12819325111) (lf 12819325111)) (node (lf 14967070931) (lf 945844441561317384) (lf 14967070931) (lf 14967070931)) (node (lf 140204578889919) (lf 1107960283042988040) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 29140078370853) (lf 1080958479508570156) (lf 137455463252086) (lf 29140078370853)) (node (lf 117661570236615) (lf 6715371534432717832222) (lf 117661570236615) (lf 117661570236615)) (node (lf 663585) (lf 88520752545812) (lf 663585) (lf 663585)) (node (lf 3490077) (lf 9076842996352382992396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95118293049477) (lf 3490139) (lf 134148203528212) (lf 95118293049477)) (node (lf 3288702993) (lf 981902377450422358) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 9371765739143089799212) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 1318950) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 684626312694005776) (lf 108861986488346) (lf 47830836387863)) (node (lf 4094124059) (lf 7896125277042280857616) (lf 4094124059) (lf 4094124059)) (node (lf 47834326425623) (lf 8855419042361449857082) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 630578715964833800) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 1116982328255512604) (lf 1044942872669356070) (lf 33537051025421)) (node (lf 499761) (lf 7600770212876601507868) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 1157507577001721868) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 9224416946743304585224) (lf 3162371) (lf 3162371))) (node (node (lf 161631833489447) (lf 1135002774548742190) (lf 8560235114981610897478) (lf 161631833489447)) (node (lf 128107132035271) (lf 6862972508620426952734) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 141300532297748) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 7231817309306648477710) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1122313) (lf 3375425) (lf 115458251046926) (lf 1122313)) (node (lf 8560118009301034107016) (lf 963870386754863158) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249052440094493409292) (lf 7822257243650597011486) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517037) (lf 1157533965952270358) (lf 16980517037) (lf 16980517037))) (node (node (lf 113810124972175) (lf 3342703) (lf 7305649325995941199894) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 6420151563962208682000) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 9371783754641110941742) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 17248698450) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 1116982327450206224) (lf 1071946878649942052) (lf 1253401)) (node (lf 8389107771) (lf 6862900447727854010392) (lf 8389107771) (lf 8389107771)) (node (lf 1108003719927611542) (lf 9372062999808240975958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135045111048782010) (lf 1125974681820758024) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52228882915343) (lf 1144003926154002462) (lf 1126035154961088550) (lf 52228882915343)) (node (lf 1450145) (lf 8043591149838238384156) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1157559254048997388) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 84671790792716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 9224416950041839468558) (lf 110512261243017)) (node (lf 3020201997) (lf 1144016568389754938) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 9371909846634584522782) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666798638) (lf 882794047985975322) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 135249997512726) (lf 82209907429036952849072140)) (node (lf 135252682408119) (lf 6420178585559972954128) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 1157552660737228868) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738724379) (lf 954852741401444376) (lf 9076680879959936892964) (lf 50031738724379)) (node (lf 16980091037) (lf 7379508360984463310872) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 88519813005320) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 7305649318299359805448) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843072142) (lf 783720904101576748) (lf 134154512400466) (lf 8191210140627843072142)) (node (lf 116561924391109) (lf 8043699236229295472668) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 1157532865903755278) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 108861046964236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217674763) (lf 3293523) (lf 945846087204503572) (lf 42334217674763)) (node (lf 104465417232526) (lf 954876381639639118) (lf 104465417232526) (lf 104465417232526)) (node (lf 13893165199) (lf 8855337967672552390696) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161131920359472) (lf 882795691481792545) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14161240211) (lf 3359103) (lf 7231862351899992031258) (lf 14161240211)) (node (lf 12416639157) (lf 7379508356586416799760) (lf 12416639157) (lf 12416639157)) (node (lf 120960574963908) (lf 9150548930943806783542) (lf 120960574963908) (lf 120960574963908)) (node (lf 113643749955258445950943288) (lf 1157560358258262098) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120407194820755) (lf 837759151358033948) (lf 9224471005331995918372) (lf 120407194820755)) (node (lf 12819292335) (lf 9371909843336049639448) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356763) (lf 1157552656710696968) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 115457848393736) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160532187676709) (lf 810743601377476654) (lf 9224263857341322543172) (lf 160532187676709)) (node (lf 1646665) (lf 8043537107742221467678) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 90162369667092) (lf 2105567) (lf 2105567)) (node (lf 3473695) (lf 9529622542) (lf 3473695) (lf 3473695)))) (node (node (node (lf 774704907479523460) (lf 3440993) (lf 13288128532) (lf 774704907479523460)) (node (lf 7583703057) (lf 1144031964036055126) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 6862999539014284247086) (lf 5436448785) (lf 5436448785)) (node (lf 1126035163149394130) (lf 108862456250406) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1252047977422454807) (lf 756694357259911184) (lf 134150754304026) (lf 1252047977422454807)) (node (lf 8254906427) (lf 6198808653873847435288) (lf 8254906427) (lf 8254906427)) (node (lf 65426780905495) (lf 9372026955618059157562) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 5534662808028219293704) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127537679366701088780) (lf 774708756708950046) (lf 1126007667169984550) (lf 85837127537679366701088780)) (node (lf 1056825) (lf 8855148809891132719132) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 88520081588236) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 6051171644292049518604) (lf 3227907) (lf 3227907))) (node (node (lf 31338833174565) (lf 837768491234181172) (lf 9076870049835984470086) (lf 31338833174565)) (node (lf 128107132035209) (lf 8855220868584682405918) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 141302814277652) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522857) (lf 738668406764765198) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 1204357) (lf 3309867) (lf 9076536752677232869390) (lf 1204357)) (node (lf 57727649128457) (lf 963869287243235380) (lf 9076870068527682142312) (lf 57727649128457)) (node (lf 1044949476249731208) (lf 7896017198347805163550) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789159081) (lf 137447141023764) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7527046286980976582788) (lf 3162467) (lf 16509747220) (lf 7527046286980976582788)) (node (lf 11879686313) (lf 1117024659922944112) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 7896026214343152943150) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 141302814277670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 810737552788455440) (lf 8560172040397571784730) (lf 100615985504407)) (node (lf 138001528610971) (lf 7379400274593406222360) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068499) (lf 9372026963314640552008) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140467) (lf 7231763262812585050120) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 121508719730843) (lf 837759151492251678) (lf 1044950569250865190) (lf 121508719730843)) (node (lf 1564857) (lf 7379454319987958022172) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1157532865769537548) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 9076437672385918910476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188989886728896521) (lf 3522881) (lf 137448483930126) (lf 1188989886728896521)) (node (lf 7181017099) (lf 1144014371850010678) (lf 7181017099) (lf 7181017099)) (node (lf 1679557) (lf 9297996769550045495326) (lf 1679557) (lf 1679557)) (node (lf 16107798700) (lf 1157560354231730198) (lf 16107798700) (lf 16107798700))) (node (node (lf 113261375783055) (lf 3482023) (lf 891795194289373206) (lf 113261375783055)) (node (lf 134153036538020) (lf 7822104113566684741648) (lf 134153036538020) (lf 134153036538020)) (node (lf 120410953392339) (lf 7822347324439237607470) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982617780) (lf 16375513121) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107194376) (lf 734173610880778264) (lf 108862657576996) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 7895918115857467949080) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 9372081028500401651824) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 7305586267904576503816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664234464075638292494) (lf 837761900606865448) (lf 134153572876356) (lf 86441664234464075638292494)) (node (lf 581699) (lf 7379535384781250838556) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 1157507577135939598) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 90169349013516) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294652559497) (lf 3539273) (lf 10066509844) (lf 900812294652559497)) (node (lf 11611185293) (lf 1080973872671359048) (lf 11611185293) (lf 11611185293)) (node (lf 12322848423588720590862) (lf 9372026940224896368670) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140203773255855) (lf 1157552657918656538) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059469) (lf 3187075) (lf 7748524306153106620438) (lf 114908697059469)) (node (lf 1515577) (lf 7822131135164449013776) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 9371765743541136310324) (lf 64327672045637) (lf 64327672045637)) (node (lf 135805995245751) (lf 1126007669787672644) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10404224882845128286218) (lf 1134996726496591896) (lf 9224263839749136498724) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 7379535382582227583000) (lf 8523341883) (lf 8523341883)) (node (lf 12765696388745191374874) (lf 738678858701897736) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 115457138711704186634747998) (lf 9127116808) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270353) (lf 900814494413422636) (lf 135255500439656) (lf 270353)) (node (lf 1630279) (lf 8855419025868775440412) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 1157552657113350158) (lf 761945) (lf 761945)) (node (lf 3244315) (lf 135249326424076) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887652997286160605194) (lf 3359063) (lf 1125990074983677972) (lf 9887652997286160605194)) (node (lf 130854635823246) (lf 1144027565989544014) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609439662223) (lf 9150512894450206359592) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507191877809) (lf 945846092506480676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 3506559) (lf 882790193923670042) (lf 46732801187861)) (node (lf 12416622745) (lf 7527172381168909221904) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 9372080996614564446262) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 1157559260223012968) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 981886983952629915) (lf 927831143905607708) (lf 15570108454) (lf 981886983952629915)) (node (lf 17114325151) (lf 6346391615862070296604) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 1125988426656464904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 137448081276936) (lf 1056893) (lf 1056893))) (node (node (lf 6641602578041397330052) (lf 918829986596020270) (lf 9224416979728653418564) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 7527046288075924013086) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105553) (lf 17247289364) (lf 2105553) (lf 2105553)) (node (lf 3260709) (lf 7305586271203111387150) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9463472261) (lf 3391797) (lf 945833992576614414) (lf 9463472261)) (node (lf 128104447385737) (lf 1135006073083625524) (lf 128104447385737) (lf 128104447385737)) (node (lf 1687756) (lf 8043600158137004769310) (lf 1687756) (lf 1687756)) (node (lf 131957033337000) (lf 738672804677034006) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 43432789811215) (lf 3309923) (lf 1071965570347876372) (lf 43432789811215)) (node (lf 16174686377) (lf 1135043456478969976) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 7600896323561772761134) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028083) (lf 141303753916454) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118208171532435) (lf 918823943845543952) (lf 8781541976481743814682) (lf 118208171532435)) (node (lf 1126004373065261210) (lf 8043483061248158040088) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164759) (lf 9150539936938691559502) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067032763) (lf 738665108095533064) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 927831144039825438) (lf 1126015363751493670) (lf 8117414157133615939724)) (node (lf 1548473) (lf 8043555121041219354652) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 945844441829752844) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 76968364245004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 9224254820455253835790) (lf 110510650499205)) (node (lf 1342104577880981514) (lf 963872585778118714) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679501) (lf 7896125284738862252062) (lf 1679501) (lf 1679501)) (node (lf 69826572574827) (lf 84664945745946) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175854093) (lf 3309941) (lf 1107967979624382486) (lf 26939175854093)) (node (lf 34638307581975) (lf 5829873768000938803216) (lf 34638307581975) (lf 34638307581975)) (node (lf 133605361377491) (lf 8855392014166615818286) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 17248993398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 828750302635278472) (lf 810737553325326360) (lf 134151425392676) (lf 828750302635278472)) (node (lf 12685107357) (lf 6715371531134182948888) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 10805583892) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245789) (lf 6051225685288554807304) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421577519247) (lf 954855490918711336) (lf 127556637229126) (lf 87421577519247)) (node (lf 1459208065542299714) (lf 8043618171436002656284) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 17114587355) (lf 1157515273717448718) (lf 17114587355) (lf 17114587355)) (node (lf 3178773) (lf 9224110704167666089996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1812062219) (lf 3490125) (lf 882790193923571732) (lf 1812062219)) (node (lf 3288719399) (lf 954875282128011340) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 9150368779262130241576) (lf 16040730831) (lf 16040730831)) (node (lf 1144046262788145326) (lf 1157562553523453978) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 114908697043081) (lf 3375485) (lf 8781596017478249103382) (lf 114908697043081)) (node (lf 8120639543) (lf 7379454313390888255504) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 9372026952319524274228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117028513516011702) (lf 1157555959406379078) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 87421711769747) (lf 756694358065217564) (lf 9224317882944665042980) (lf 87421711769747)) (node (lf 4228243487) (lf 7896107267041817853976) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 882794046778015752) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711701987074490430) (lf 1044909887320277000) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319057) (lf 954857689941966892) (lf 137454926381166) (lf 1319057)) (node (lf 1468220762355195970) (lf 9372026939125384740892) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 1157559254183215118) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 7748524300655548481548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 115454224154644) (lf 95118293082253)) (node (lf 3288719377) (lf 1117009266760155220) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 9372062974519473537064) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 1098968479837356068) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1243039680132513813) (lf 138549404860483) (lf 1098962979258679322) (lf 1243039680132513813)) (node (lf 16711622809) (lf 8043681215233716191248) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 8043708259921224646714) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153058410315284664) (lf 1157560360137310318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944730714125) (lf 981874339434151964) (lf 16778215462) (lf 15944730714125)) (node (lf 516129) (lf 6862900449926877265948) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 76974471151628) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 8781541966586139164680) (lf 2105597) (lf 2105597))) (node (node (lf 810742502000967812) (lf 981880387217866798) (lf 9076897070334237114436) (lf 810742502000967812)) (node (lf 114912455614661) (lf 9297933719155262193694) (lf 114912455614661) (lf 114912455614661)) (node (lf 23757406274) (lf 107762944606228) (lf 23757406274) (lf 23757406274)) (node (lf 3211559) (lf 6051225688587089690638) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 13221601413) (lf 3359035) (lf 1125977980355788814) (lf 13221601413)) (node (lf 1044931881915941000) (lf 918834390481076278) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1495245659191222340) (lf 7379535385880762466334) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 909419) (lf 10805755926) (lf 909419) (lf 909419))) (node (node (lf 9961593105863934074890) (lf 3309929) (lf 84672461881366) (lf 9961593105863934074890)) (node (lf 64324987297813) (lf 5829855753602429288464) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 8855274920576303972398) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 17248583748) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386017198226) (lf 963859940119330832) (lf 891802890870767652) (lf 963870386017198226)) (node (lf 4094124085) (lf 6346391613663047041048) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568553951430) (lf 9372026969911710318676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144052860663513274) (lf 891787497707831304) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870935) (lf 1080953531370700830) (lf 1108016358136594470) (lf 34636696870935)) (node (lf 1515697) (lf 8043564128240474112028) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1071933684510367756) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 9076473701182937939980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 8781596013080202592270) (lf 92919001391241)) (node (lf 1417261) (lf 1116994973108994106) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 8043735266125826129950) (lf 14832738501) (lf 14832738501)) (node (lf 62129856700463) (lf 10805788698) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361882121) (lf 3342711) (lf 115458787917846) (lf 44531361882121)) (node (lf 135802102669463) (lf 8043483056850111528976) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089988771796639890) (lf 9150548926545760272430) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684415537855774774) (lf 1157533969039278148) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 32437673631771) (lf 900803493190197272) (lf 8560172045895129923620) (lf 32437673631771)) (node (lf 16980091061) (lf 7379472332187444281368) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978131) (lf 725156514947497992) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980549853) (lf 738665108229881864) (lf 16980549853) (lf 16980549853))) (node (node (lf 7010483411371519295630) (lf 1116985077504344104) (lf 137452242026566) (lf 7010483411371519295630)) (node (lf 112713432342661) (lf 9371783744745506291740) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 10805690382) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 1071933684510408716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 15944059559947) (lf 3162451) (lf 90162503909396) (lf 15944059559947)) (node (lf 7449468943) (lf 1117004868713644108) (lf 7449468943) (lf 7449468943)) (node (lf 131405666967695) (lf 8043618178033072422952) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323209264) (lf 11006148641) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 9224443976037650251798) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 7379481334988652527632) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 9371846809433940754486) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 1098993765584617505) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407060603027) (lf 783712101566103580) (lf 9076870031144286797860) (lf 120407060603027)) (node (lf 12819325103) (lf 9371846792941266337816) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356819) (lf 1157540562082611208) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824383) (lf 1125974681820905480) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1315079681447624741) (lf 1116987276527599660) (lf 7748524331441874059332) (lf 1315079681447624741)) (node (lf 13826064583) (lf 6862945487022662680606) (lf 13826064583) (lf 13826064583)) (node (lf 106390194915959185433296928) (lf 141297310679060) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359007) (lf 693632409685622798) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479093893) (lf 3318163) (lf 135247849373716) (lf 112710479093893)) (node (lf 7583703085) (lf 1080981569252753494) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 8043618180232095678508) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 2105382) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447000599) (lf 734172510832263184) (lf 115459056353306) (lf 47832447000599)) (node (lf 8254890043) (lf 9372026932528314974224) (lf 8254890043) (lf 8254890043)) (node (lf 65426781003799) (lf 9150566947541339553850) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 630578717172793352) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069837) (lf 1134996726765027356) (lf 1071964470836232230) (lf 51129237069837)) (node (lf 499745) (lf 7822131141761518780444) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 725164211797442572) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 9224443968341068857352) (lf 3187075) (lf 3187075))) (node (node (lf 161631833538599) (lf 1144009973803499566) (lf 8781596043866528170054) (lf 161631833538599)) (node (lf 128106595147913) (lf 7379481342685233922078) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 115454224113684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 7748326143371455447054) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 22541666230281) (lf 3408193) (lf 127552879132686) (lf 22541666230281)) (node (lf 3959808045) (lf 981884785264377910) (lf 3959808045) (lf 3959808045)) (node (lf 14027432133) (lf 7896044219945569435678) (lf 14027432133) (lf 14027432133)) (node (lf 16174915757) (lf 1044923634303172630) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198713999) (lf 3375473) (lf 8560027923010472411158) (lf 113811198713999)) (node (lf 103366442524836) (lf 6641512492847125954576) (lf 103366442524836) (lf 103366442524836)) (node (lf 12470404365078758056002) (lf 7600959373956556062766) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1135043461982863572) (lf 15570575464) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13745439023113) (lf 1134996725959720976) (lf 1098968476816818212) (lf 13745439023113)) (node (lf 4094074925) (lf 7379409281792660979736) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568553853078) (lf 9372081014206750490710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144052310303523002) (lf 6051207670890045292552) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52231030431771) (lf 774711505823563816) (lf 108864805060676) (lf 52231030431771)) (node (lf 2105521) (lf 9371756723147742019612) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1107974028415385612) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 756688309946753156) (lf 3375433) (lf 9003083042754686468110) (lf 756688309946753156)) (node (lf 11068316686594672459788) (lf 918844286085726280) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 8855419026968287068190) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 891797393312587802) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 82209907429036952849072136) (lf 3449251) (lf 137449020801046) (lf 82209907429036952849072136)) (node (lf 1107989974287310998) (lf 6641539514444890226704) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369477) (lf 9298239972726016966702) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672215) (lf 1157555959272161348) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 32437673615371) (lf 963859940656201752) (lf 9224254832549881741348) (lf 32437673615371)) (node (lf 1564735) (lf 7896026202248525037592) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 141296371138568) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 8560027915313891016712) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 783720897659125804) (lf 135254024044626) (lf 1318945)) (node (lf 954875284611965060) (lf 8043708243428550230044) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778333) (lf 891801246435426318) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 115458116829196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3342675) (lf 1044925280483049492) (lf 24740957921293)) (node (lf 130854635831471) (lf 963883580894396494) (lf 130854635831471) (lf 130854635831471)) (node (lf 16040845519) (lf 9150485872852442087464) (lf 16040845519) (lf 16040845519)) (node (lf 16175194345) (lf 882795697723179044) (lf 16175194345) (lf 16175194345))) (node (node (lf 115459056910483) (lf 3383707) (lf 7305649328194964455450) (lf 115459056910483)) (node (lf 12416639145) (lf 9371765723749927010320) (lf 12416639145) (lf 12416639145)) (node (lf 134155184283858) (lf 9371909859828724056118) (lf 134155184283858) (lf 134155184283858)) (node (lf 113643749955258445950812216) (lf 1126015363751493665) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 837755297094647836) (lf 9224480012531250675748) (lf 120409073901723)) (node (lf 12819292319) (lf 9372026936926361485336) (lf 12819292319) (lf 12819292319)) (node (lf 16846119123) (lf 1071945231127920648) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099197104318) (lf 127552476479496) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413531813) (lf 819750800632234030) (lf 8781596042767016542276) (lf 99517413531813)) (node (lf 57729259987013) (lf 9297915704756752678942) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 90170758299668) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 1071934784021889038) (lf 3490079) (lf 3490079)))) (node (node (node (lf 918820095555379332) (lf 3473761) (lf 14093533204) (lf 918820095555379332)) (node (lf 11879702701) (lf 1080983768276009050) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 7822230230848925761582) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 141300532297766) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033116695) (lf 774708755769425936) (lf 135250265948186) (lf 1252047979033116695)) (node (lf 67624193450011) (lf 6346382606463792283672) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 9372080998813587701818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243630651) (lf 5682236760618164142088) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127663781805736280084) (lf 783715955963707422) (lf 945864778902454310) (lf 85837127663781805736280084)) (node (lf 401441) (lf 9150296715071022415900) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 141296639721484) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 639588115450806284) (lf 3260675) (lf 3260675))) (node (node (lf 22542605918217) (lf 900818892459933748) (lf 9224444002425929318470) (lf 22542605918217)) (node (lf 1044949476249747652) (lf 6862999530218191224862) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621357445551554600) (lf 134148203487252) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162411) (lf 90169483231246) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1335429) (lf 3326251) (lf 9529769998) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 981883685752750132) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14698537165) (lf 8043591150937750011934) (lf 14698537165) (lf 14698537165)) (node (lf 136904835670185) (lf 137449758998548) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3195235) (lf 16778215444) (lf 1171471)) (node (lf 11879686289) (lf 1135039058432458864) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9150404811357684154414) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 130849265991713) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 118208171548823) (lf 819744752043212816) (lf 8781532969282489057306) (lf 118208171548823)) (node (lf 104466222637210) (lf 7526974227183351070744) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631447) (lf 9372062992111659581512) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140443) (lf 7305550239107557474312) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 846764701413228684) (lf 837756396606275614) (lf 1071972167417741350) (lf 846764701413228684)) (node (lf 1564849) (lf 8043537106642709839900) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 891789696731193356) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 9224011624975863758860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728962057) (lf 3547567) (lf 7305793436785970806798) (lf 1188989886728962057)) (node (lf 3959808011) (lf 900822190994817082) (lf 3959808011) (lf 3959808011)) (node (lf 13758931085) (lf 9371783745845017919518) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 1125982378402258966) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113261375897743) (lf 3506545) (lf 945838390623125526) (lf 113261375897743)) (node (lf 1098981675520925860) (lf 7895891089861657165840) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211795902611) (lf 9298086850338686091310) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 16375881844) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 756694357796782104) (lf 115459727441956) (lf 101715094462601)) (node (lf 8389107741) (lf 8043492068447412797464) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 9372081032898448162936) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227422780) (lf 8559964864919107715080) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550798358) (lf 900812295390167080) (lf 135253084520516) (lf 86441664369572614550798358)) (node (lf 680003) (lf 7527109337371195686940) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 725164211931660302) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 7231862344203410636812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006739467) (lf 3391821) (lf 1071939182068416532) (lf 1006739467)) (node (lf 12684992653) (lf 1117002669690388552) (lf 12684992653) (lf 12684992653)) (node (lf 12322920488879407095822) (lf 9372080983420424912926) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139654084813006) (lf 1071945232335880218) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 114908697059465) (lf 3219847) (lf 8560181045397803286550) (lf 114908697059465)) (node (lf 3825655861) (lf 7895918111459421437968) (lf 3825655861) (lf 3825655861)) (node (lf 51132995510293) (lf 7822257255745224917044) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310192311) (lf 945864784204152902) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404368998033204142090) (lf 1144003925751349272) (lf 8560235096289913225252) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 8043618169236979400728) (lf 4228309039) (lf 4228309039)) (node (lf 14832853203) (lf 74769341095944) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634747966) (lf 882780298319020040) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 918828892922937388) (lf 137454523727976) (lf 1319071)) (node (lf 47834058006599) (lf 9150566931048665137180) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 1071934784021995534) (lf 761937) (lf 761937)) (node (lf 3277083) (lf 137448349712396) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887797121270329483274) (lf 3424599) (lf 311316) (lf 9887797121270329483274)) (node (lf 1450033) (lf 963886879429279828) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9371909852132142661672) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175145169) (lf 1044925284308811812) (lf 16175145169) (lf 16175145169))) (node (node (lf 1243022086335823893) (lf 3539327) (lf 945840589646381082) (lf 1243022086335823893)) (node (lf 16711622837) (lf 7600959357463881646096) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 8043681238323460374586) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 1108013062487457896) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983818403986) (lf 954852741669879836) (lf 15972810790) (lf 981886983818403986)) (node (lf 9371806279240076607646) (lf 6420178592157042720796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 725157614727577612) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 8560172030501967134728) (lf 1056889) (lf 1056889))) (node (node (lf 810742502202319010) (lf 927837191689322542) (lf 9003083072441500418116) (lf 810742502202319010)) (node (lf 99135164195684672269221896) (lf 7822194193255813709854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1712289) (lf 1318932) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 7748308128972945932302) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 11074084997) (lf 3424565) (lf 1044913185855160334) (lf 11074084997)) (node (lf 128104984289417) (lf 1144013272338382900) (lf 128104984289417) (lf 128104984289417)) (node (lf 1786060) (lf 8855256897381701435422) (lf 1786060) (lf 1786060)) (node (lf 136355079848104) (lf 738678859641421846) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 43433863553039) (lf 3342691) (lf 1098987168514752532) (lf 43433863553039)) (node (lf 16174686353) (lf 1144050655733727352) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 7822257252446690033710) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 137447141064737) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 918813493921603600) (lf 8781596019677272358938) (lf 118209782210711)) (node (lf 137451571470490) (lf 8855139800492854706200) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804653068487) (lf 9150666037728258162766) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578857179) (lf 74769340989448) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 990895282853224588) (lf 954852741804097566) (lf 1071984262045827110) (lf 990895282853224588)) (node (lf 1548465) (lf 9297933718055750565916) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 1157540562351046668) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 9395404812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 3293509) (lf 7748524301755060109326) (lf 92919001325701)) (node (lf 1342130966160048138) (lf 981886984287633466) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14027432133) (lf 8043699237328807100446) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929871) (lf 88521021112346) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44531361898509) (lf 3211639) (lf 1125982378402299926) (lf 44531361898509)) (node (lf 65424633159703) (lf 6862891436130552741904) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605092909203) (lf 9150539919346505515054) (lf 133605092909203) (lf 133605092909203)) (node (lf 69826975031351) (lf 16778535034) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101165808427144) (lf 819744752580083736) (lf 135250937036836) (lf 101165808427144)) (node (lf 16980091067) (lf 7379454317788934766616) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 141302814277665) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 693629111956094984) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014032031895) (lf 963862690173468712) (lf 130855172161606) (lf 105014032031895)) (node (lf 1459212463588810818) (lf 8855274910680699322396) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070879) (lf 88520215805966) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 9395552268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122891) (lf 3359055) (lf 891797393312530452) (lf 122891)) (node (lf 4228243495) (lf 963882481382768716) (lf 4228243495) (lf 4228243495)) (node (lf 14027448463) (lf 7379508369780556333096) (lf 14027448463) (lf 14027448463)) (node (lf 139654017433774) (lf 90162503909409) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 114910844559497) (lf 3391869) (lf 9076743922658138800150) (lf 114910844559497)) (node (lf 3825639465) (lf 6420241635954756255760) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 9372080995515052818484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371592886) (lf 1107994370789785670) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 102815008792731) (lf 774708756574732316) (lf 8781695104366632828964) (lf 102815008792731)) (node (lf 8523341871) (lf 8043681219631762702360) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 1157532865501102088) (lf 14832853147) (lf 14832853147)) (node (lf 140204578889967) (lf 1071931485487153160) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1351843) (lf 963864889196724268) (lf 135256305746036) (lf 1351843)) (node (lf 1468220762757849154) (lf 9372080982320913285148) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 729121) (lf 1107974028549603342) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 8781541968785162420236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112710479126669) (lf 3391835) (lf 127550328455188) (lf 112710479126669)) (node (lf 7583703087) (lf 1135023665269669972) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 9372080988917983051816) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 1157559255659610148) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 139648916504643) (lf 1125984577425555482) (lf 1237015)) (node (lf 9150418326558640242840) (lf 9150485859658302554128) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232641470487) (lf 9371873833230728282170) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315186360) (lf 1126035157578367094) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537051025429) (lf 981870486714081308) (lf 891820483057057830) (lf 33537051025429)) (node (lf 1056831) (lf 7379409283991684235292) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 141296639574028) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 8781695088973470040072) (lf 2105593) (lf 2105593))) (node (node (lf 30239724216359) (lf 1080959579020197934) (lf 9224471022924181962820) (lf 30239724216359)) (node (lf 128106595147973) (lf 6641611579735509680158) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 141300398063636) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 693632410490978318) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13221798021) (lf 3391803) (lf 107761669537806) (lf 13221798021)) (node (lf 1044936279962452104) (lf 927841589735833654) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249052440094493409292) (lf 7527109338470707314718) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1007723) (lf 17248206870) (lf 1007723) (lf 1007723))) (node (node (lf 9961593105864873598986) (lf 3211631) (lf 738672804811276310) (lf 9961593105864873598986)) (node (lf 11363464596172608667668) (lf 6198790635077291409424) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8855378520966094717072) (lf 9150422825756193669166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028021) (lf 13288874054) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419859607) (lf 981874338628845584) (lf 945846087204519972) (lf 963870386419859607)) (node (lf 4094124077) (lf 6420178589958019465240) (lf 4094124077) (lf 4094124077)) (node (lf 999917328870719638) (lf 9372081013107238862932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372081034555501002938) (lf 1044909887320129544) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52228882915351) (lf 1116982328389730334) (lf 1126030756914511910) (lf 52228882915351)) (node (lf 1515681) (lf 9371729701549977747484) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1157555955514064908) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 6051225687487578062860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187435657) (lf 3260743) (lf 8781695092272004923406) (lf 110511187435657)) (node (lf 3288703013) (lf 1135009371618508858) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 8043744273325080887326) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324303) (lf 10335821850) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 130851950936086) (lf 82208726765350394861289480)) (node (lf 135802505322647) (lf 6198817656675055681552) (lf 135802505322647) (lf 135802505322647)) (node (lf 1089990970819895442) (lf 9371909855430677545006) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672243) (lf 945863679390810145) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50029859676187) (lf 918823944382414872) (lf 8781532974780047196196) (lf 50029859676187)) (node (lf 12684992669) (lf 7527046284777389129752) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278171) (lf 1157502079175065608) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549821) (lf 90169080578056) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140627843104918) (lf 1134999476013858856) (lf 127557442535506) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 7527172387765978988572) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 17248141326) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 1125976880844161036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42332338626571) (lf 3195219) (lf 11006148628) (lf 42332338626571)) (node (lf 61026049777679) (lf 1135019267223158860) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972615) (lf 7600959370658021179432) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132323012656) (lf 11007172644) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10403111059) (lf 3506557) (lf 9224480004834669281302) (lf 10403111059)) (node (lf 8120639529) (lf 7822203192758487072784) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 9371900852629469298742) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 1157559258746617938) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120409073885339) (lf 810737553593761820) (lf 9224443983734231646244) (lf 120409073885339)) (node (lf 12819325087) (lf 7896125281440327368728) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 1044909887320236040) (lf 16846151899) (lf 16846151899)) (node (lf 140204310388959) (lf 107761266884616) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 160531650773029) (lf 1135001675037114412) (lf 8560181070686570725444) (lf 160531650773029)) (node (lf 14362935495) (lf 7379454321087469649950) (lf 14362935495) (lf 14362935495)) (node (lf 1827037) (lf 88521021014036) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 738668406630416398) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552835717) (lf 3375457) (lf 137447141064724) (lf 112711552835717)) (node (lf 3288670225) (lf 1117010366271782998) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 9372026947921477763116) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 107762944606246) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 702640711203520528) (lf 127553684439066) (lf 47832447049751)) (node (lf 67624059232283) (lf 9372080975723843518480) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907527) (lf 9298140900131284402234) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979451) (lf 76974940848136) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51131384569877) (lf 1144003926019784732) (lf 1098986069003108390) (lf 51131384569877)) (node (lf 466993) (lf 7895918118056491204636) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 738678858970333196) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9076897037348888281096) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 819754099167117364) (lf 9076843028238220197958) (lf 1384489)) (node (lf 114912455598217) (lf 7895990176750040891422) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 115459526115348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 8781343811501069385742) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 40133852274697) (lf 3440961) (lf 130851414065166) (lf 40133852274697)) (node (lf 3154485259) (lf 1080963977066709046) (lf 3154485259) (lf 3154485259)) (node (lf 1712333) (lf 8043618172535514284062) (lf 1712333) (lf 1712333)) (node (lf 16980222125) (lf 1157552657650221078) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198828687) (lf 3408241) (lf 8781388851895389683734) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 6862873421732043227152) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1522263958689046594) (lf 8855337970971087274030) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135043461982863540) (lf 17248878696) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84626873552489231146975240) (lf 1144003925214478352) (lf 1107975676205776932) (lf 84626873552489231146975240)) (node (lf 4094074909) (lf 7526983234382605828120) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 9372026973210245202010) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 675614713446580232) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 783718705078321192) (lf 115461874925636) (lf 34636696838159)) (node (lf 2105505) (lf 6863008536317934354460) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1125988426924900364) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900803498022609028) (lf 3424585) (lf 9076870019049658892302) (lf 900803498022609028)) (node (lf 11879686309) (lf 927851485340483656) (lf 11879686309) (lf 11879686309)) (node (lf 52232104501263) (lf 9150566932148176764958) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735759) (lf 891801247240732698) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849055752) (lf 3473785) (lf 7305793441184017317910) (lf 82209907429036952849055752)) (node (lf 135252279746710) (lf 6862900443329807499280) (lf 135252279746710) (lf 135252279746710)) (node (lf 64327135158341) (lf 9372026949020989390894) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 1098986069003108385) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859659787) (lf 981874339165716504) (lf 7748524313849688014884) (lf 50029859659787)) (node (lf 4228341815) (lf 8855256894083166552088) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 725162012505718792) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243729007) (lf 8781388844198808289288) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 810742501865848876) (lf 137453047332946) (lf 270367)) (node (lf 112163609419908) (lf 8043735265026314502172) (lf 112163609419908) (lf 112163609419908)) (node (lf 778329) (lf 945844441963970574) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 127552744914956) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3391829) (lf 1071946878649925652) (lf 42333143965709)) (node (lf 130853696299150) (lf 1080977171206242382) (lf 130853696299150) (lf 130853696299150)) (node (lf 14966972559) (lf 9298059825442386935848) (lf 14966972559) (lf 14966972559)) (node (lf 16175194321) (lf 891802890870751265) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004497941) (lf 3408255) (lf 8781388854094412939290) (lf 29139004497941)) (node (lf 12416639129) (lf 7822257235954015617040) (lf 12416639129) (lf 12416639129)) (node (lf 134154714497220) (lf 9298140897932261146678) (lf 134154714497220) (lf 134154714497220)) (node (lf 113643749955258445145505848) (lf 1157562557281550418) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073868947) (lf 900809546141335580) (lf 13153894438) (lf 120409073868947)) (node (lf 17114325175) (lf 9372062965723380514840) (lf 17114325175) (lf 17114325175)) (node (lf 14698569883) (lf 1098966828892192776) (lf 14698569883) (lf 14698569883)) (node (lf 9445881518900173848766) (lf 130851011411976) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 95119098552453) (lf 837765199141748782) (lf 9076743947946906239044) (lf 95119098552453)) (node (lf 40136939708425) (lf 6420241643651337650206) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 141298250317844) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 1098956382188765198) (lf 3522847) (lf 3522847)))) (node (node (node (lf 918828891648401540) (lf 3490145) (lf 15570108436) (lf 918828891648401540)) (node (lf 11879702697) (lf 1117012565295038554) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 8855247898978539700270) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 141301337702438) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421443301523) (lf 774698305241579536) (lf 137449289236506) (lf 87421443301523)) (node (lf 8254873627) (lf 6420169582758764707864) (lf 8254873627) (lf 8254873627)) (node (lf 103367511432038939215052822) (lf 8855365006862502707272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243499579) (lf 6051171642093026263048) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 783713201077731358) (lf 1071965570347876390) (lf 85837127663781805736280076)) (node (lf 1056817) (lf 9297870667660967264284) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 10805673996) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 78074720927756) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241189) (lf 918833290969448500) (lf 8781695129655400267858) (lf 57727112241189)) (node (lf 936859236700815496) (lf 7379508364282998194206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843598065704) (lf 141303619682324) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195179) (lf 7748371179367729233934) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1335443) (lf 3457325) (lf 882783596853903374) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 1080962877555081268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14631420108) (lf 6863008537417445982238) (lf 14631420108) (lf 14631420108)) (node (lf 136355549880520) (lf 141304022384660) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 17043571204107) (lf 3228003) (lf 1098986069003108372) (lf 17043571204107)) (node (lf 16174686381) (lf 1144046257687216240) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 9371765740242601426990) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 141303216980006) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782161559) (lf 837759150552727568) (lf 9002893898167406329882) (lf 118209782161559)) (node (lf 137451705696443) (lf 7600761203478323494936) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 9372081006510169096264) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140411) (lf 8559928836122088685576) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 990879889489084556) (lf 900809546275553310) (lf 1098993765584617510) (lf 990879889489084556)) (node (lf 1564833) (lf 6641602571436743295004) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 891801246301208588) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 693631310173995020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 84122371432581) (lf 3178821) (lf 7748515294555805351950) (lf 84122371432581)) (node (lf 7181131823) (lf 927843788759089210) (lf 7181131823) (lf 7181131823)) (node (lf 1810637) (lf 7600959365160463040542) (lf 1810637) (lf 1810637)) (node (lf 16913105068) (lf 1125988427595989014) (lf 16913105068) (lf 16913105068))) (node (node (lf 1187857) (lf 3539313) (lf 1044917583901671446) (lf 1187857)) (node (lf 1499191) (lf 8043465042451602014224) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 9371873826633658515502) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511255) (lf 17248977012) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87971199107208) (lf 774708756306296856) (lf 127554355527716) (lf 87971199107208)) (node (lf 12685107381) (lf 8855148807692109463576) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 88519813898248) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025498824769596) (lf 8781325793804024987656) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86441664369572614550798350) (lf 918826693899681832) (lf 137452107808836) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 7600896313666168111132) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 1157509776159227918) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 7748371178268217606156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1812045835) (lf 3440973) (lf 738675003700232212) (lf 1812045835)) (node (lf 846773498580074636) (lf 1135017068199903304) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929432590) (lf 7379481348182792060968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654084812974) (lf 1157559254988521498) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 114910844559503) (lf 3244411) (lf 8781541974282720559126) (lf 114910844559503)) (node (lf 3825655849) (lf 8043492064049366286352) (lf 3825655849) (lf 3825655849)) (node (lf 64327672045589) (lf 8043618184630142189620) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050661371822294) (lf 1044943976006484038) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10404369013426366930954) (lf 734173611149213724) (lf 8781596025174830497828) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 7527172385566955733016) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 88519813152776) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 891787497707978760) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 918828887084392492) (lf 134156391448686) (lf 1319069)) (node (lf 12027664488512367419458) (lf 9298140883638609985564) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761889) (lf 1071934785297694734) (lf 761889) (lf 761889)) (node (lf 3326235) (lf 7305793435686459179020) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9887797121271134789642) (lf 3490135) (lf 107756703236116) (lf 9887797121271134789642)) (node (lf 3288719405) (lf 981901277938794580) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 9150566937645734903848) (lf 131406606491791) (lf 131406606491791)) (node (lf 16174948529) (lf 1157552658589745188) (lf 16174948529) (lf 16174948529))) (node (node (lf 1243039678521868309) (lf 116559171977283) (lf 1044919782924927002) (lf 1243039678521868309)) (node (lf 12416524441) (lf 7822320286348798918672) (lf 12416524441) (lf 12416524441)) (node (lf 48934106488855) (lf 7822338323837052616762) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 1157560359734657128) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983952621714) (lf 963859940924637212) (lf 16375513126) (lf 981886983952621714)) (node (lf 516153) (lf 6641539521041959993372) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 1157503178955145228) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 9224254817156718952456) (lf 1056881) (lf 1056881))) (node (node (lf 774711505958748292) (lf 954858789453594670) (lf 9076870048736472842308) (lf 774711505958748292)) (node (lf 99135754527527676485877768) (lf 7895981169550786134046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153043565163184288) (lf 2105364) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3326245) (lf 8781325797102559870990) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 13221568645) (lf 3359031) (lf 1071934784022036494) (lf 13221568645)) (node (lf 828759099802157192) (lf 837769597188259894) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1786062) (lf 9150404802561591132190) (lf 1786062) (lf 1786062)) (node (lf 1117024664621220008) (lf 1157515274254319638) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43433863667727) (lf 3178857) (lf 1044950569250865172) (lf 43433863667727)) (node (lf 1482805) (lf 1144052854756982908) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7896044228741662457902) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 137449758998566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003801809042) (lf 927831143100301328) (lf 11006165028) (lf 819742003801809042)) (node (lf 137451705688218) (lf 9371648634557661675544) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804653068439) (lf 9372026966613175435342) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204578660539) (lf 9126969352) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 963859941058854942) (lf 1108013059601661990) (lf 1302559)) (node (lf 1548449) (lf 6862972507520915324956) (lf 1548449) (lf 1548449)) (node (lf 9298154428528259072156) (lf 1044912086343491596) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3547567) (lf 1098955282677137420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 8781541969884674048014) (lf 110511187370117)) (node (lf 1342130966965354506) (lf 981886979388497978) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 114912724033677) (lf 7896134291938117009438) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 84671052693530) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854089) (lf 3252619) (lf 107762206408726) (lf 26939175854089)) (node (lf 11437512784544570728470) (lf 7379400270195359711248) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1089990970954121427) (lf 9298113871936450363438) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684415537923154006) (lf 17249026170) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1269787) (lf 837759151089598488) (lf 137449960325156) (lf 1269787)) (node (lf 12685058221) (lf 7822176175558769311768) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 134151224172660) (lf 8120901657) (lf 8120901657)) (node (lf 16980599005) (lf 84671522357256) (lf 16980599005) (lf 16980599005))) (node (node (lf 122606218076311) (lf 981877088682983464) (lf 134153707094086) (lf 122606218076311)) (node (lf 1459212463857246274) (lf 9150422815860589019164) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967038159) (lf 78073982926862) (lf 14967038159) (lf 14967038159)) (node (lf 3293461) (lf 882782497342275596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 221195) (lf 3408207) (lf 1098962979258581012) (lf 221195)) (node (lf 3154436111) (lf 981896879892283468) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967751) (lf 7896026211044618059816) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 90170758316068) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 9076843001849941131286) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 7895981161854204739600) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 8043618185729653817398) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050111280234678) (lf 1126008769299300422) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120407194837147) (lf 774704902311346204) (lf 9076843009546522525732) (lf 120407194837147)) (node (lf 8523341855) (lf 8855337958876459368472) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139035) (lf 891801246032773128) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578889951) (lf 1098953083654029320) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1351717) (lf 981879287706239020) (lf 137455329034356) (lf 1351717)) (node (lf 118211393167559) (lf 6420223629252828135454) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056849) (lf 1125988427059118094) (lf 1056849) (lf 1056849)) (node (lf 3473693) (lf 9002902897670079692812) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112711552868493) (lf 3440987) (lf 130849265991700) (lf 112711552868493)) (node (lf 3288703017) (lf 1144030864524427348) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 6862999537914772619308) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 1107975679092113444) (lf 16846332147) (lf 16846332147))) (node (node (lf 30238650343447) (lf 734170311808974864) (lf 107762474844186) (lf 30238650343447)) (node (lf 1531963) (lf 9298059812248247402512) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 8043735281518988918842) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180968632) (lf 1157562559697469558) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51129237069845) (lf 1080953531236483100) (lf 945863679390810150) (lf 51129237069845)) (node (lf 499769) (lf 7526983236581629083676) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 725162012774154252) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 9076842994153359736840) (lf 2105585) (lf 2105585))) (node (node (lf 161631296618535) (lf 1116988376039227438) (lf 9224480030123436720196) (lf 161631296618535)) (node (lf 110514274869385) (lf 6715398556030482104350) (lf 110514274869385) (lf 110514274869385)) (node (lf 1982626) (lf 108862456250388) (lf 1982626) (lf 1982626)) (node (lf 3309863) (lf 84671925010446) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 882795696314450053) (lf 3350935) (lf 108861181181966) (lf 882795696314450053)) (node (lf 1044936280432255112) (lf 954863187500105782) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1495245659191222284) (lf 7600896314765679738910) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517069) (lf 882794047717539862) (lf 16980517069) (lf 16980517069))) (node (node (lf 96217938927759) (lf 3285391) (lf 90170020102166) (lf 96217938927759)) (node (lf 11363716799950966136852) (lf 6346364587667236257808) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 14094180434) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419851410) (lf 1080953530431176720) (lf 1044925280483065892) (lf 963870386419851410)) (node (lf 4094124061) (lf 6641539518842936737816) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568553951382) (lf 9372026971011221946454) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144052860663316666) (lf 1107960283042840584) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 1134996726899245086) (lf 1126034055449444390) (lf 34636696870927)) (node (lf 2105529) (lf 6862999529118679597084) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 1098966829160628236) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 693631310979350540) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 9076842997451894620174) (lf 110512261177481)) (node (lf 4094009381) (lf 1144016570873266234) (lf 4094009381) (lf 4094009381)) (node (lf 13758931085) (lf 8855401012569777553438) (lf 13758931085) (lf 13758931085)) (node (lf 69826438094895) (lf 17248239642) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907356971112272592904) (lf 3408249) (lf 134150485868566) (lf 82209907356971112272592904)) (node (lf 104465954168982) (lf 6346391609265000529936) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089990970954113170) (lf 9371927869829187059758) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775538391) (lf 945863684692525124) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50029725442059) (lf 927831143637172248) (lf 9002893903664964468772) (lf 50029725442059)) (node (lf 16980091053) (lf 7895990173451506008088) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978075) (lf 725157614459142152) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980353213) (lf 7231862342004387381256) (lf 16980353213) (lf 16980353213))) (node (node (lf 8191210140627843104910) (lf 1144006675268616232) (lf 130855977467986) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 8043681221830785957916) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966972575) (lf 882794047180668942) (lf 14966972575) (lf 14966972575)) (node (lf 3375385) (lf 107761535320076) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42333143932939) (lf 3277139) (lf 882795691481792532) (lf 42333143932939)) (node (lf 131403519221903) (lf 1144026466477916236) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 8043681228427855724584) (lf 16040714439) (lf 16040714439)) (node (lf 111225898279995991730552880) (lf 11006910500) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161207443) (lf 3539325) (lf 90170288537626) (lf 14161207443)) (node (lf 8120639513) (lf 8855220860888101011472) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269653364932) (lf 8855401025763917086774) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943320) (lf 1108000967859552338) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 102815008776339) (lf 819744752848519196) (lf 9076897052742051069988) (lf 102815008776339)) (node (lf 17114325179) (lf 8855401009271242670104) (lf 17114325179) (lf 17114325179)) (node (lf 14967070875) (lf 1044923633363648520) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099734106334) (lf 108860778528776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 160532187643941) (lf 1144008874291871788) (lf 8781541999571487998020) (lf 160532187643941)) (node (lf 14362984647) (lf 7895963155152276619294) (lf 14362984647) (lf 14362984647)) (node (lf 1827025) (lf 141297579147284) (lf 1827025) (lf 1827025)) (node (lf 3440927) (lf 78067875872782) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 13153894420) (lf 112711552966797)) (node (lf 7583703081) (lf 1135024764781297750) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 9372080991117006307372) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 141300398063654) (lf 16846315731) (lf 16846315731))) (node (node (lf 1252030385236410391) (lf 734173610343907344) (lf 130852219371546) (lf 1252030385236410391)) (node (lf 4228341787) (lf 5829873772398985314328) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907479) (lf 9371927876426256826426) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732002875) (lf 8559919828922833928200) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 85835946946058649289785356) (lf 756694358199435294) (lf 1107993268392067110) (lf 85835946946058649289785356)) (node (lf 466977) (lf 8043492070646436053020) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 1157515273583230988) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 5682236762817187397644) (lf 3219847) (lf 3219847))) (node (node (lf 26940786663461) (lf 837768497676632116) (lf 9224416980828165046342) (lf 26940786663461)) (node (lf 128106595131529) (lf 8043564129339985739806) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 141301337702420) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506473) (lf 9002704740385986658318) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 40134926016521) (lf 3473729) (lf 134149948997646) (lf 40134926016521)) (node (lf 7181033517) (lf 1116992774085738550) (lf 7181033517) (lf 7181033517)) (node (lf 14027432077) (lf 8855274911780210950174) (lf 14027432077) (lf 14027432077)) (node (lf 16913400012) (lf 1157555956185153558) (lf 16913400012) (lf 16913400012))) (node (node (lf 95668115996815) (lf 3441009) (lf 9076536757075279380502) (lf 95668115996815)) (node (lf 134153036562613) (lf 7379382255796850196496) (lf 134153036562613) (lf 134153036562613)) (node (lf 1522266157712302146) (lf 9150485876150976970798) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1117027414004367540) (lf 15973228654) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 84628054252200188107210772) (lf 734172511369134104) (lf 1125990074983694372) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 7600770210677578252312) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 9372081016405773746266) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227619420) (lf 82472499068936) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882882575) (lf 810740302842593320) (lf 127556503011396) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 8043600157037493141532) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 88520215658510) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 7748326142271943819276) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294115631236) (lf 3457353) (lf 9224443971639603740686) (lf 900812294115631236)) (node (lf 11879686285) (lf 954873083104755784) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 9298140884738121613342) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 945844442769276954) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 3506553) (lf 7748515298953851863062) (lf 79724190736521)) (node (lf 1107989974287310998) (lf 7379409277394614468624) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 46734814781461) (lf 9372062977818008420398) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 1157559257807093828) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738740763) (lf 1080953530968047640) (lf 8560181053094384680996) (lf 50031738740763)) (node (lf 4228341807) (lf 9150404799263056248856) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 725164211529007112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243663423) (lf 9076536749378697986056) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270365) (lf 819749701120606252) (lf 130857453863016) (lf 270365)) (node (lf 116561655931012) (lf 8043744272225569259548) (lf 116561655931012) (lf 116561655931012)) (node (lf 778321) (lf 1157540562485264398) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 130851279847436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3424597) (lf 1098968476816801812) (lf 42334217707533)) (node (lf 1071961176731410574) (lf 1117005968225271886) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 9371846801737359360040) (lf 16040714383) (lf 16040714383)) (node (lf 16175194289) (lf 891802896977936420) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190542357) (lf 3441023) (lf 9224110711864247484442) (lf 46731190542357)) (node (lf 16711622839) (lf 8043618164838932889616) (lf 16711622839) (lf 16711622839)) (node (lf 134155184283844) (lf 9372026953419035902006) (lf 134155184283844) (lf 134155184283844)) (node (lf 113643749955257345633878072) (lf 1071984265468428392) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 837756402579759250) (lf 918823944650850332) (lf 13288128550) (lf 837756402579759250)) (node (lf 12819226783) (lf 9372080980121890029592) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 1157559253780561928) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 134149546344456) (lf 2105473) (lf 2105473))) (node (node (lf 99517145063557) (lf 900815593925050414) (lf 9224317900536851087428) (lf 99517145063557)) (node (lf 57729259986953) (lf 6862963501421172195358) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 10804838420) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 675618011981463566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 918828892453732493) (lf 3514795) (lf 15972810772) (lf 918828892453732493)) (node (lf 11879702673) (lf 1135026963804553306) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 9371756733043346669614) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 127550328455201) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615582834835) (lf 783715955024183312) (lf 7305793443383040573466) (lf 100615582834835)) (node (lf 11585104751533025091610) (lf 6641530511643681980440) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 103367511432038389123694614) (lf 9150512912042392404040) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13946297033705294348346) (lf 639585916427550728) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736230924) (lf 810737553727979550) (lf 1107994367903711270) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 9371657643955939688476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 882782497342234636) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 8781289767206029213708) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 927840490224205876) (lf 9224416987425234813010) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 7600869293167915466782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 135250735710228) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244331) (lf 8560027918612425900046) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc45c87870f12233444f86590b8a11fc3938adb064a01bc92153178ed21db46708a23073a0e5c29085270a5614bc66d8cd519a62d04252812d005e002298ac76f0ed6187c3b4876d19c2338c2ef867b0cfa335421184dea627178c1ce839b00de034a988c82f0fce0762984c7e5105b21cc4164cc38ede1dac31087690eda33846718a23072e4c3c6614c718ed2288c6389309261f19c42f753098ed21dbc66f876d19c217d4628876b19c60e5c3108cc3a546330c76ac67f1d4d391e314825e98e31da43b78cdf0eda33842f98cd30ed64c24310861f1daa10dc1d8876b0ed2338c3b68ce119aa19f47238c709dab1da43b78cdf0eda33842fa8c51072e0e4476a930d83b60a92985c78f0f813b563b4876d19c21dac6718cc30cfe3b542ef84d71d7e335425f8dfca6131dbc3b586212616177c26c87690eda33843b78cdf0bea31443b5839707224c22985c76f0ed6187c310876919be1db467085f319a617d4628839707220ec4984c6a3260f076c14d5305886e01ea981ce010da637e2980c1390df2392a97fc3ab25fb17ac41388c311054bee1cd839124c1391e6cc876925f2391c5d052f98bbe0e741c8818ca48706345d04e479c8e1da41ce83970722035414f81291bfa330c06e8b409c8f391c0b58dfc98e31da451185df073a0e446fe818d174200246388769073a0e5c921800d19aa04b406f8b4098e336643b4839b072239b4123823918e14bde3b7876b0c3d215e250877b8002215c44b877aa5eb06ac0b052f38bc6004c00584028f27230c3c952778fd607ca3f8c7f124ee0f2a978c50907ad4bbe06c8008a5db0a4c0ec52eb8466309a974c7690b6a179a973c6010ddd2e369738319062a2e32973cb8906462ec2972c7650a42164c2e952e386fe1b7495a881ca59f122496752e1a56605fa96fc3890bb206da0a8c15100114b760e38188a5b3174c96c8746a5b7174c94b92d9a55621d296bc331038e054c0c452cd838e160496648d991b2236c46552d5838e0cac1a8839ea5a70e4c1c18258a5a319bc2f752cf87620ff2966c5a90bcd4b2e24185a91bba179a964cd811b060e7a963c5d90bb60e7a962c673057537762bd857d0781376e6ee8ddb073d4b0e40d837ea427184c613c5eb242608b25f9cc27011a022c5f94c27984e022464d52ada55a0dfa960c1db04314afe0e6820ea57b19b436452bb8ce61b1a95cc78f11014ade3b0876518d54ad63c488b8a567174c3e588cf10ed0a5619e829490fb071c2c5807703152176467885c8f1b1e3443e85d2a5630c8c2ba823b08322024425c87f10954abe16286ad06fe4a5c956c8192557236c46c47b3918a1eca14ac313058a0dfc95582949017233c40552ab9016233c40d47c3915e1f0a6bbc6050ddd35d6141832f03b635dc6ba839ea5530a0c19781db048d4a9e0bf82990f9a203645d880ca54b19cc2f752a383b64a86197829c836707140d9529f89120ec42014de39bbe378c1cf529d838a0724588529b86a20c12400c7c5112e2002095c1c902554a56192929489db22bc3cd44e589da13942e952998e9a1b3a409c8db10251d2e3b085a10e954a5e3b0874aa52b1d8c2bc837f02fe206c949c8cf0f954a463b38657251f0dfc45088a3103d231e45788c690c7236c431528d9136213646d884ca5171fac0f74885910a17aa944c7ed0f6b225c3da41598bbe17641ce838902b2158c06b81b4a50f178c1ce839b00de033a3bec76f0ed20e6c1c4877d0c8a191c942c45f04b14a0e93983c8a50321cc41b5223809e49f4911527f809a093c1185211a47a1fa23bcc77924211e163c28804a4fb1dfc401527b8f0a1fc293cc7f1079a49de3c28838a4d30e949344799918a1e6293ac3a30ede1db4303860907b207d41e481ef24e720dc43987eea4e3003c1de526f8ef60002936c00f001149ae1d284ef24d30f3425088339066231442a477d8ed61da41c883890efa0c1438b5267875e493e41387730ee31dc4000524b89b6335291bc3a5097a494a3f3c7850fcd222630992168efb156c298839b07123a6412d924b1d42184c1d2876d0ed20e5c1c486731d560ae42f582511112493c3be8857246e1282932c76f0ed64932931c013084a0f02930c2470c41497e3b7876b084a187a92ec3a5093d1fee91e87faa413184c904525ba462214a92cc39707220a7a913c001244e07623d5c8c30f55495e023816b028d21664398858a4ab0e9434192538bd6127c444889710ad4946128822ca49f0e943b687690c2609442f58c87190a2224353877d10ae12823f5c5eb0fd62314442524d8846187a925c76b0ed20e441c483050e25492612a81f2a48f07f40f8524580260022921c5df002a137a920c16b01d548fe44485eaa47b230c3ef523b915e1de291cc0bf014548de35592358d5a32fa919c779000148c64618826a45f1db43b485070d8d1dde3bb87eaa45b17ac445877f8f021dfc000522b83ae48a600092278fbe230c3b8522582d6019a911c04f046148861e6921f90661dde3bb87758eea000290ec5eb079a486e4429219918a20ca90bc5eb242608c23ffc8af0ffd221e44385eaa42b142425b5209a41217ac909c7ff115e221a908c04f0001483e3fe920d918a1faa70fc2511c3d482e02782510c2608c2904c04f04a208c2903c2511dc1126e1d2849aa40b11ec13b85f70cad) (ReplayFast.packedGroup 6 0x34842908a870ebe0e440048101053e19ec36d40fd873a0e5c09687690eda1dbc690852110ee1dac6918579037e2a1c3af8039005a340c23e85d30b3e310c07e8008815f1da43b7881b0ed6348c19281bf0eda34843af8105020e310c56d82cb068e0dfc3b4876f0156332c3ea81bf02161db469085e3073a0e6c1cb812d015e31d45798033019e4c9430780851bf236440b581a098eb042c3b7876904ea09c463492a918e902be3b78769006a00e4579827518d102ae40d87d50f721dac3b4876f1a460c940df810b0eda34843af85e3073a0e6c16892bd16b64d0c2de85210a56345c681936f020a041c6218adb068e0dfc0d48085019e2bcc057876f0ed20e5c1b48275015631a40d480391886041409540af8ed21dbc3b68d21268614ac68185211a2e16f43dc92bd16b60b4440d87d50ed6348c19281bf02161d7c6b88105020e310c56d834706fe06a413a80af18d200e469a53438ed21dbc3b68d210f724af45ad82d10ed6348c33f88b7150e1d7c1ce83970db61b7c0968129260604040045325806600d462f40ad90ee1f543b587690ede348c2bc81bf02161db4690875f0bc60e741cd86ab15b6040c621859f0ba6068c04280ad019e2bca080c7690eda1dbc690810101fe345c3558adaa60700bc0168c5ea57b0b440df852f01ba047a93ac1c10af203749af4ed5a60637f270fc3b125ed386645187f49c2307049a94da3884a02025cdc76d0ed24af241bc76d0ed6134c338869a8f970dfc090881d0f7722ec3dd478185364cda232c81d06fd0afe2ef839d0722052c0c44203861233e2085c76f0ed22a1c3b68d210f020afc004820318860424085937484071dac3b4876f1a460e4415f8781150e002406a85df073a06245e5832526e22d6c232867b01da1db469082d70a5e07043af839b072e0e243e587870f72206c45b81210dbe1b6c00c85f10d4a085c15c8c6915b6080c9b047cb8ed61da43b78d2307220afc3c08a87001203542ef839d03122f2c192857926e22d6c232867b01ae0704028875f0bb21f2c466817d0e4604d437885631a3911963b587690ede348c3b68d210bbe0e741cb839101ae035414f84db0312332c6898b9b0cfe37f215fc7810ed21dbc9b88b5b150e0e5c1c88465001220dc14f876f0eda1dac3b485d9072e0e2415f82b70d362b6c0798d17094a4c9428b48378ede1db43b58769199620dc3b587690ede348c3b68ed51a4120de34e82bf8ede1da42ec8397071219b433882bf0a2e4dda3c0c76f26e21db41cd83970022002c10793430c124bca232c7811c221dbc3b488371b46386465e8e1f08ca192a70cce11106e368c3b4876f07360e2412d84650c8920de3b7876907360e24042937e8f0338443b7876907360e243c0937f1b451e067088e1926e24e041249275010a1da43b6876f1a424dc45ad82d70a5e07040288a890032002c05f812115e600ec01e87bb03ea0f643c481ef0f461fbc05b878108e620dc1e4527587120e6c12d82491c2238643b7876926f249d421d8644a70338443b4876f197a191c70f537f84b2093c65e537d8382048c05e937b8f7622ec3d153798bc60e6c1cb821708024d0a9bbcd1701e62b6a9b8d36f26e21dbc3b4876d1a42040407f93759a2e2b6c36686ab1d5520463c78810a6e34dc43b78769150e00229b9c2531d0d203e46d880ea6e30e741cb800b02594dbe1ce839702514ace959817ca6db22fc9b5c87f0f7d4da61368658a6cf4d9473d83db240f481c7414e7b9cf6094476553659d76094473b53498bee4d229b1c10702554d861a3837ea6bf0c940bf4c518cfe31429a5c76f0ed6188262fc76f0ed2317c2f9934a98bf1dbc3b48c5f1a054b061cd839725814cee2fa933aa6bb4d5443a535b8ba64d663dd88bb10f11e2e3c587a4a6af226c9aac8db0fa54d4e091932d02fd22b646288aca6a31db43b4839707120adc15c866d0a221b1a9a7c76d0ed617b434e534d8c0e08429a5c5f918d107a60e681e898bf17d462f5349803e35629a3cb5d0d562d629a2c76d0ed61da469286ab1a354d0e3b7876d0c1e1da46908b5b18d2340c2fc80211ab14d061fb83bca67f4c240eb533d8f1e1ea299dc01b1ab14ce690d85eaa66f1db43b585df0d3a1a8c33884d8a54f06fc95353358bc60e741cd803701a54cce97e83aea663220c2f5532f8a421b7a996c7cb119e1ee2995c78b11414ca62979314a64f1dbc3b686090072181a736c76f0eda3b8c736820b0c1d4c963b687690d914c8e36f83e9264322f4451883e9737038406f8b9aa63f0044004531d8016002298dc83d1176227a98cc39b072e084410b9317801a0022925c3e9074e137a670c78f0ff1337e3b6876b072e0e4435183c1002a0a6a66ac0d50011334e9188830974309e423f80bc95b71da43b68ce10ede1dac2ef861f15b62e84293852b19aa334c1d884d898e309e423f865898a30c7c3934ba195b61dbc3b5861f0c421da42ef839d0722492c6288ba100ee0632628cc710ed21db4670876f19be1dac671875f073a0e5c2bc83250e4e4c54466837505aa0b5c3c38c51168222740968659007211ec669524b8ed21db4670876b19c6177c33d867d24954c5619285790dbe1c9c921c8b71987233c4664adb8ede1dac30f862118e21da43b68ce119be338c3af85df073a0e446618c5105aa09dc98a93170dbe)) (q (ReplayFast.packedGroup 6 0x19ec3b68d2501561d7c1ce8397051e0b4499b86a3074e2f245af812d00322f045e5c47b0be614ac9914bc98eda1dac14793370d461da469280ab01ba37e42f98bc19c3e341a38ac2bb0e292e6e6fc8eb9097e3b4238ac71519c52d769a48d0696b71dac3b4876d1a4a17641cb83890a2e0aec68d8adb0d5603d471148cd8af24d7c5bf872690bf142408848278eda1dac1cb8391104e00241db801505361a8a413c3970722073414d934e8f0f003c1f783bc83c307849a547158ed61da49a288271a35078638a867b0eda1dac3b4875f0bbe17641ce839b072e0e4412381cd031a078400480d501b22f040948b5b161e2d745af8579064a1c9c4668787116e2f2456d8b9b0596145c5ac885f0a421b6a5e4c71507220e6c12381cd03c2002406a8bc897831c541c8839b048e07340f0800901aa38525adc3910736091c38a81cd03c2002406a80d91bce177c1ce818d0cf602ac3b6876b0ed21d7c2ec8bc915b62e6c07985171a3634645e08b5b01ba17d466492a918c92f261c8839b048e07341cb838915e60aea5d9c1c105ae14bc08f936d0dbd2e562bc83250e4e05ec5bfc8d50fa321fc3e84b5b85ae4ca2579c66d0bdd2b863b7876d0c112a261f7804090bf1db43b4934683c3078400a9336904f03cc71147158e2a0e441c48304893f127c5e48bb3027e2dfa24fc49f184a04d467b478f9b22390c0b58df88e2b177c3b6876b0ed2176438a88270ac61e443388a370f1e1a7434d84a7001207849a548278ed61da433787128f1f0e441cd88268e2b1c543c74827848e4d2a38ac76b0ed219bc38a478f8bbe0e441ce818b0ed2178c1cd83890f1e1e4467b87dd019e4b7c5708c25026a369c045808919da042c22b825e8fbb116420747919c6e0bf4757478f8ed61da45e68bc917661be475747898f1e1f723b9c5f505aa150e9478658893f04e40998c408407076c99b410b8ed2042c5ca41a185fa08ba085c76b0ed2330465b9301193102ae3b787690bbe0e741c8810b015606345e540fd87de00f2057c1bf040502ae05580ed0ed61da43b78d23064a15e43b68d21073a0e5c0d0812f015e006407e8d131ae2149c0df82d701be080e091932d02f503f605781a10ede1da41018d1d0aba02ac2ef80fd09b21dbc3b48a8724d903f62b080ed0ede1da4543839d072e0e240ac8129188603f45ad40af83421dbc3b482031a3a158405580ed150e0e5c1c4812b16b602bc0ac8c4301fb03bc0788adb1a2e31a415d40af8ede1da40d0812f01fa02bc68940fd8ed21db43b78d2107360e5c05580ed02562d6c16b852f0bc60e7408580d315e61dac69183250af206fc3af867d01be03f40bd87870f9a1ee445b878902461b7c42f801d0be2133468183a7080502be3b4876f150e002425c87690ede0e6c1cb80ab01da04ac5ad85e3073a042c0698af30342080c68e855d1512150c681801d1a6a354c02e849f25ee214c05787731a9a209c1d745438bbe0ed426c42038ede1da410185931a2e02ac07685d90b2a343c1c4839d0b32310c0dc84590a2a125c3b58d230af2068409785bf010a0264579809d197a09ac63a879110d6150c378853101b205a40b28391060d31d605580ed0ed61da43b78d23064a15e40df83970f3e1f2405d817b0032046c0958b5a84071dac3b4876f1a46080c67c86f918e9080e101839107120c1a63ac1a1025e1dac3b4876f1a460c942bc876d1a421d7c1cb83910a8221ac3c888cb0e4619ec33f829f1995080e29880ab01da1dac3b4876f0bb20e741cb83890e2219cc33b82bb0a2e2b6c68b80f31ae1068605580ed0ede1dac3b485d9073a0e5c1c481b51886068468e813526062d6c0778adb0406392c962871084071dac3b4876f1a460e441c486f10df2080a0d0c0ab01da1da43b7839d072e35c43b4876f034231d468980df1bad06863b4876f0712176405580ed073a06d46218391032a04cc67c92591a264c0c5ad80df03421bc41855303815603b49b752598ed21dbc05580ed073a0e5c63a8d7182522d6a63ac7690ede0e242ec80ab01da0e740da8c43150e03c40778d1715b6128c28b8c698d8617ba40dc3250af21c8c92186da83431dac3b4876f1a460c942bc81bf02161db4690875f0bc60e741cd867d0a4e1c8c46687870f7221dc2e992f7080a343c239846f15e6340c0699335006a00646348b5b05aa048a080c4a309b102be3b78769001e0ecc1db8d031a2602bc08040ad8ede1dac31240ab81561e1c466876b0ed21dbc69185790eda34843af80ad034219ec92c41a18ede1da40558787119a1dac69183250af21d7c39341018ed21dbc2f1839b073a042c0698af3072e04b469d801d16b503f63b4876f119a1dac69183250af21db4690875f0cfa1c9a057c76f0ed20e741cb80df025a2d6a056cc51199502ae3b4876f037e042c3b68d210ebe178c2ef839d07361ee445b80ab16b614bc16b8121023e006406f80d31a262bcc00e8d031c3e100c26f867b0be21b7a055c39d072e04a445b810b0ed21db43b78d210ebe178c1ce839b015e345c29080ab15e6034c9928033006a31a430782d51b2237e436e816b015902ae3b4876d0ede34840578d1701560b5407e8c6881571da43b780ab199602bc68b87690ede1d7c45b876d1a4214841ce8397072204b4080800d26060a9433d86de82030e5c3b4876d0ede) (q (ReplayFast.packedGroup 6 0xe9c07088b491731da43b5936f16be17641c4839d03723114683801903be39b470784c71b5520fe3b587690bb20e241ce81b9188a0a4c6e98da1098f067c0de876b0ed21db4692852b015617cc23d81df0ebe177c2ec82d701e2346c28d86a50dba22e445e88bf1176228c43f8879107e1efc2e983e90246131c1d388b589be345241dc46904c21dac3b48d1101563304319876b0ed234443b78cc10c9602346e44837914a1e3e43f87a68daf09e423f80b8876706e40cf8c4483bf077c2f8867b0ed61da43b68d250ede1d7c36b878f07662d7c16b852f0dbe22e445d889f106e4cd430448378be202ac3b587690ebe31c457a43b383be4c9c1d9482790fe2294638478f83be0ecc3b587690f1e4c9c5af478f80a20ecc00c81df0be219ec3b587690eda3494055875f03820b5c29786df117222ec3d1878f17422bd23c7c76d0766077c36b876f006e182238ac51b1a3513ae3b684ea8767077c2f8867b0ed61da43b68d250ebe0e742f18397072204b45af86d70e2a03b45d983b3266e0ff40f0841500220a6a20ac7690ed62d7c547839d0bbe0e4466a8189179a037c68a84d901ae00221d9c76b0ed21db4692839d072e04b45af852f05ae19ec0ef85f10ebe1b7c45f887f0f7e070438a80ed02421b5c45b88cf108a178c2ef839b07220e9c1d9878f0762342420a818d01a62f3457a92bd0036333463692a90159105605584770ed61da4547839d0bbe0e440288cd503122f342bb84148f1f1dac3b486d707661d7c33d81df0be20e741cb812d16be1db4692871501da2ecc2ef83911a2a0f0406f8bcd0312035441343b387660ed466f47158dae1dac3b4876d1a4a19ec1ce8397025a2d7c16b81df0be21d7c29786df117222ec44f878f07da2b8438a83cf1a2202ac238933703be17c43b587690ebe0e5c1c8829b03b631dc13986588e2b1da43b5839d072e04b45af876d0e291e3e36b876b0ed20e741cb812d16be178c1fe88370f1d1fd63b687690d8d1e3e2ec85150eda1da438ac6d90cda1b1a36cc76b0ed20e5c1c487148daf1db40ef84eb8ede181a0efc76b0ed21db46928a8f01560e742ef83970722077c0c4818d09d604b45af86d71a0e17cc6fc8d59003a046c57a8e1d00d2335236bc76b0ed21db4692839d072e13ac0968b5f0a5e0b5c1c885df03be063402881890cf62a3c055875f0bc6100c97983a7106e002415f815301aa311468f8b5b0d4a19b436d869b116e0ec44678d09108a11dc2b4841489d70e442ef839d03be06340c4812f0cf61dac3b4876d1a4a2a3c055875f0bb20e5c00c800b0012054406c82bf02a6035467d8c451a3e04a45ad8341037a16645af86a50cda0b5c29786db0d3622d426c88db074e1f4c5e581a51a0e03c41f78c4289cb4cec63641df8ed21dac5e08ccd0eda349454780ab073a178c1cd839709ca1b5c096840316be341c2f98df909d63564010811b18da387410c80d703be002236bc4e50ed21dac5e08ccd0eda349405585e30dae17cc2fa8d0718da0fec018803703c20e5c1c8930700f11b5e3b587690eda349436b852f05ae00642728bcd037e19ec547875f073a17641c48df909d61b7c06f88bf1a2a21fc3df812101da1b64005800901b2129c0da8e431a3e04d462246d98db21dac3b48bcd09ca13ac547878f01b24c6236cc76b0ed21db4692867b0dae0b5c297875f0dbe22f445187f500322f0466680ab072e0e4463682770412073c14d46d7803213943b58769179a06fc33d876d1a4a02ac3af839d0bc60e5c5af81290dae0fec01a803903c22bd4636805104f211fc2fa82d5017a13ac3d3850910fe346c45f932e8daf0e741cb87690ed62d7c09484e50cf61db469280ab0ebe341c23d85f30a5613ac06b86d718da09dc16a86df117222ec44f86588daf1da43b58b5f151e00b400444eb8ed61da42ef84d917363452272c7690ed62f046668bcd037e19ec3b68d2501561d7c1ce8397074e20dc2728d0708f617cc2958df91da21b6400c8bcb07d20d9c1ba82cb05aa0b5c41d8841107a338c6368b5f11b621fc45d803302521f4c45f87a315ea03b408381030dae02f468d8c4502d613ac0d246d981561dac3b4876d1a4a17cc1ce85e307360e5c0968d5916be008400e8c6d15ea086496080d303be368a272c3a70ed21dac5e08ccd179a19ec3b68d2501561d7c1ce85e3072e1394096840116be078416b852f00a2004c2128d09010211dc2bb92c118da17d436f88b7119e211420a44e58ed61da43b68d2509ca13de16a82d718da00e45af44e587de006441b867b0ed61da43b68d2501561d7c2ec86d916be14bc27285f518da00dc57a827908fe319436d86a50a26346c27b8d090762345406f8df7179237c227bc1bf0aee017405e87a90f4a209445188810f7a174c27b812098cb02ac23f82790ed61da43b68d250a5e06fc45c88bf117621fc3d187bf017a048c02e80df1a120ec468a44e58ed61da43b68d250db22d7c29783ef003220dc0df867b01561d7c2ec8df91da21b7c06f88b9117e345445d887f076221e43df8d09024211dc2bb80ed09ca310e28a8d1a8db30fbc00c8837037e19ec3b587690eda3494055875f006a00e457a8c6d04f211fc2fa8ed11d922f2477386d90cda22e434d88bb07621e8c684805d01792f263b587690bb21a9427785131a352f063b58769179a) (ReplayFast.packedGroup 6 0x3b8c733876b0ed20e5c1c888b88107073c01881df0ed61da43b68d25151e02ac1ce85e307360e5c1c8808315ea0344067800d015a341c2f98e6d0ff20ef4037829f03d502b60ef876b0ed21db469280ab07de0fcc01b87f918da17d477140838062077c3b587690eda3494055839d0bbe0e44041800d015a06345e683b307de0fcc26f87f91a2a3b8c6fe8d9901c617d402d8ccd18da076c63b43b38ed61da40418019015611fc01883c30eda34943af8d070be614ac1f38827108102b600c80ab08fe09e40e1803107861dac3b4876d1a4a014405e87a90f4a2094451888110861ef40568d070be614ac1f340ad803200c40ef876b0ed21db469280ab0ebe0e742ef85d907120fbc1f984df1a2a149c05687f91b963b8c75f85f5098a31b42e9803916be105416b83b302411fe63b587690eda34940ef85df09be34540cfc39707221e9a056cdfd1bda3b5425e843d1bed020e01881df0ed61da43b68d250bbe0e5c1c880ad00a200440cf8d07010637f427283ed09be1efe68a87a78d02183e14f8ccc89cb077c6fe876b0ed21db469285df072e0e4476a829f199a1a0468a84db087b19d491740838ed61da4028819f1a0e0e741cb812d16be029c01881df0eda349405585df033a2f3406f8d1509be0fb404184e4833f1da43b5839d072e04b45af81df0eda3494055801d0f4e357c3078d3a815b1da43b5839d072e04b45af81cf03be02ac2ef8391031a10f45e680df01ba345466684df015a016c02e8c771a12076c1d88c6d15c22d72056c3a70ed61da43b68d2501560e5c1c48d350f4e006c6838c6d076235d405640318ed61da41ce85e30bbe0e6c1cb83910062034457a819f025a06345af8bcd087a037c68a87bf259e4bda3dfc19f0ed21dac2f1839b073a00c40688af50eda34940558d070be613ac6e18d590152364221ecd6d1a7602a46d0419f8ed61da40cf8bcd0bc60e6c1ce803101a22bd492f843c8f4f14bc23f8279038617cc00e80bd07d21c563d484c7904a210a21ec7690ed60e741cb812d16be077c2f185df07fa137c6838d15003a037c69d419f8ed61da4547819f001201cc03888b518ed067e3b58769033e341c2f1839b073a00c40688af50006077c3b58769151e0e742ef85d9072e0e44096818916be335406c8153003a136c28a8d1f1aa6345424c8d1a833f00c42f183fd002606743b4876b073a2a3c2ef85d9072e0e441c4812d03122d7c66a81b91ba6311407782b719c506760ef876b0ed22a3c1ce85df072e0e44096818916be002406c84db053e05d668a80e1199900c63b587690eda349454780ab073a178c2ef85d907220e2400c843d0be217cc2fa8d0718da20fc1fd8039006e00c45af8af503820b5c297847f098e02f49be87a70f521e9443f88251146208444087bd024203b40dc8c4501e2346c28a817501064bbc0c4408383be1dac3b4839707222f3406f80dd1a2a33341d882a503b6020a0bac76b0ed217641c4839d01da06e4622875f0bbe0e446b3818d033a067c5e6837f02ea174a263c7690ed602ac3b68d25087a17cc68385f518da00dc57a803916be20fc00c839d0bbe0e440288715098e18a43df818d179a016c06e8c7703b633323dfc0ab08fe1dac3b4876d1a4a2d7c29782d703821d7c09187bf10fe229432a471580a202ac3b4876b0eda349421e85f31a0e17d4636803916be379c0ef876b0ed20e742ef83970722063415284f7979a0374666443d8ed61da43b68d25087a13dc21e883f0e2a0fdc3fc87690ed62e6c45088a3117a1db4692875f16b631b401c820b16be14bc26186de973702ac3af865896b707d457048b58ed61dbc11986249077037c2b98e108ff300640ef876b0ed21db469280ab073a178c2ef839b0b92171423f847715ea34240678037006a01bc036805118da2d7c63b8bcd05aa0c8470880df11691c5621e883f01561dac3b4875f073a178c1cd8dc307f63b2441d87150cae11fc23b8af51a1210940674715887a077c771883f00321dac3b4876d1a4a0e5c1c888a1114e228c41287f90e2a2d7c01c8c6d05aa08240e788b99bf20a941498ccc8e2b1ef445e8d2d1d921dac3b4876d1a4a1d7c2ec82d70a5e1b7409086a509f203b438a483f81561dac3b4827704f231b401b8af4887b00640ef876b0ed21db469280ab0ebe341c23d852b087a2d7c2758ee31b863b246fc860f07d2210443f88a51076195c902827918da00cc57a483b8ed61da42f185d90c5210fc2348d108c1f077c3b587690bbe0e9c26488b4898f178c2ec839b071220ea21ec4c701da1dac3b4876d1a4a341c29580ab08f600643b7875f03820b5c09087bf0f8221fc41288bf10861b7c1f483a7087a183c10584c383be1dac3b4876d1a4a177c1cb8391054a137c66686811a2910f63b587690eda34943af82d71a0e14ac00c84c701da070409087bf10fe02ac23d87c1104a210c1f38881114a178c2ec8dc30986174c21e8d1108d218a432844c381561dac3b48d0708f600643b68d250a5603b40e082d702421f04412884307d20e9c3af87bf10fe22fc36f81df0bbe130c45a44c78ed61da4683801903be0e742ec8389037231149b78b5f107e3b8c6e184c71c3920fe3b4876b26de2d7c68380190ede1db4307820b11721dac3b4876d1a4a0b5c0ef80ab0ebe177c1cb8391054a333441f8bcb1bfa)))) (q (q (ReplayFast.packedGroup 6 0x207e43a85d286ff20841bf4783903e0dfa000c783000112761d2849c89430e9425041a3837a068a0d2c1bd0349069e0de81a68177070c05d43cd87460f320d4c1bd03511fd623d87f48f4f071c3d3407180e21fe227bc76b09ed1fc60e587f08db3072c36c4ca780264c120bac31f02e91b5e0e186d6833f15b40cf4c718ece31c2652c2e12545034e0e580d281a3072c06840cf8396033a0c3c1c7030d06160e381848317071c0c541b9838a06e20dac1c5036919ae3b7866a993f1d9c902412d839204b2093c1c9024d04a60e481288ddf1db4377475d8ed21d72376c76d0dd91bae3b686ea8dd31db437441e7839a079a0f1c1cd03c507960e681e483d707340f541b7838a06da3adc7690eb51d663b487588eaf1da43ab47398ed61ce23d4c1cb0f51130e0e484c29937160496b487d866a21f240ec37f103a1fce45d87f290470dfc2e992b91045220e2f587df1105206640c837e904b0dfc4128822993306ac0504c8b817e01f2131c0d50356059a12ec25d070a098a31dc6110c75020e1d180828c5b48643f040ab8c6a18b40554c85881e056c0524c7781ae0aea63ac3a3267131b60058cd48793487c1e4479d90e61e72635c4f90799319e3b587691916329c65286f51d5d1e6e025879a8d631b4c3584bc18ede2f0463385f90bea33f2633c76f0eda34342fb8cfe9897157420748b1912e22c25e6c79117990e761ce85d9071206dc06a81b8989315843be4c458eda31125e0c76f0eda2f02622cc451892312c2f98c4698af319c2f98c5698d3093c9b94c65a4321ff25afc3a307912d761d183a11d652b6e5af8b5d0ed62b6c5af86f519b92e6e1d18b9a91431dbc3b488a098c70e8c94181f28fbf230c3ef81d4988b1dbc3b68c4498c3136434d4c5f89e22fe25e5cbcb1ce52ece3b687690156317c5d985f71a0931262fa85f7193d311665c8c490bf23272621c0d50356045a464c4f917f1201621183fa8e032014380881711912fe61d19220979b1dbc3b687691916326464a8c9319021aa43178eea97973aac1568e1497931fac0f84bc198c2318c2f98c5497671db43b48c5f18d518ee39e863a8f7f1db43b487bf17661aa43538c8297671da43b687bf15b61aac65a4ba18356029244ac8c511292e6e93c81f2911b22342f54b5f8ed62b6c66786f319a12d7637e86f900612d6e17e922295eb4bac3104ad78c5e2b5c0458bf895cb18dc31980aa9173022c0468bf6916b17ac90d83c89143326c680863119f9210e5f98ae48f37064404a800124761e6a3e0c1bf01be0b4c09144c7898e1f0241fc01d04e2016c9be48278d1a17ba3fcc33503191fd63b382770bee19623f8c285019d1f4e2d885128f7f321491a8cb28f53124c14680d08f4f002c0c347a5891215f42f346578ece195a36cc491019d183e136865489ef1a642c2873889d71dac17286950dd506360e3818c89cb0c9439244c5801e4d02261c10705ba04a2254c5af0906179a252c5ff0c0200fa20ac3a908ea10621f2c5d326ba06a21d9c13f057f1be487e41df8a4a0ea41f2419f837e0c5c09c817a833b070c02e857702fd06260df832100b605fa0bac7630ae21a0c39340ad852641e201bc2d70a5e174c9ac811e806305d40ce8031010a1dac3b48a8f01560e742ef8391006e006405f800915ea02b40e1827908fe02ec5e6879f0312054415f815311b604bc67d8c451a3e1f4c1a08599034d00de0ef839707221da43b580370bbe137c68a876d1a4a1e9c3b4876b073a0e5c0968b5f03be00dc2ef84df1a2a067454783911abe37f406f811b179a388466a8188833b00dc0058011082905d63b5876925f22f34056c03703be1dac3b485df072e0e4426f8d15015a038c30740ad8ed61da40ef80370bbe137c68a876d1a4a0e5c1c887a71bf900de01b81df0ed61da43b68d25073a178c2ef839b072e0e440078013002a063406982a5025a2f3457a8ccd16be03746fe8d3b0d02007468a83b51a0d00de3b58769151e00dc00440838fe207c201bc175006e077c3b587690eda34941ce83970722020c6fe83f7025a2d7c05687be82eb00dc3b58769073a0e5c04183f7025a2d7c0568d1501be06745e640ad83be177c26d84a9094a035c3fa86d8810713ac01bc031010a077c3b587690eda349405585e3072e0e4404180ad1a2a149c0ba85f30bea341c6368401006e00e400c883f15ea2d7c0e1847f01760b5c3d288a30f7a048c070860e82eb1da43b580ad1a2a1db469281df033e3b8a056ce9d010600c404281df0ed61da43b68d25151e02ac2f185df0be617d46838c6d08020ec41da8037003220fc684800915ea11dc0e180bb0f52209444084db094a129c68d8d1f0ad24b92041c08301561dac3b4876d1a4a341c2f98e9c81071dac3b48a8f07de020c00a800903be1dac3b4839d0bbe0e5c1c880ad01aa036409484e5053e136c0ba8b5e815b077c3b58769073a177c1cb8391025a13940c4829f09ee2d7a041c76b0ed21db469280ab07360e5c10c8c6d0bea02b2018c08300620ecc26283f307da10560ef876b0ed20e742ef839707220a9409684c309be33345af84151bf913161d980830062077c3b587690eda349405585df07360e5c1c882a5015a33342fa8c6d04320fbc01c8de709be2d7c20ac0e11a290ece041876b0ed21db469280ab1a0e17cc27580ad83be) (ReplayFast.packedGroup 6 0x10ac1018ed91dba1cf40f04203874e080c1cb83910f01080e3b5876f0c3e10ac336866f16ba188420880650e7e2ecc0f0820307ae13846288e070e7a3802101c3a726a211646da8c69040631141e787bf1d552ece1d38bb2978318ac2f54bb39d3a080c5704b5d8e7e3a8257ac25304a236c2450c251184d220699588e090571dbc3b5839b0722073493046cd95ca1dbc3b68769197218bc65f45fd8856102a032cd8915ea178c93283fb0e7e1dbc3b586210c3e08cc208842b0bfa0194366861310564d9c73b8d90905731145728bc080cb178c1fd8b5d1d763b2c7708d9500920f6c1d58c4517662f04415882d0b420d343cb85eb00ca1854239808d0e92111442888e08bfb08cc2fe46cd8ede1da44508ae5193a18bc65045fd83ea2d742fe8d951af6184c90245fd83ea1db43b48d211d763b2c7708e8707b60eac4149219241a22041e581f10bfa138415386ab0d9a3baa690c1f51b063a0c30992071a41360e0fa8d8315ca02ac73bcb5d1ced08b6024822c9cef01246134d89a4ca1dbc3b6876b0bc60e6c1c886070c42187c30483fd0856082c12348838472220a57ad26525521cfc5ae876f0ed6187c2158af51d763b2c7708d9507b601246d04af58ede1dac310861f08561cfc93292b9046607d4954843b15ea360e5ae8d831b1239ec02492129b074af49b383db0c26360c73b8d21809234840f752bd96be20c441c923124f64af41d59364a57b07bc1d58e7695eb1dac3b7861f24ca2d7439f8af4a5734aa439f843b25723aec7658ee11b470f6c6d14cd399a62d7a95cc73f25ee4aa45ae843b25722bd6903861308563644024876f0ed62bd295cc5e307f61cfc622936726ca39ec6d1cb5f1b4620c2957c3db25fd4aa63b7876b0822187a39fc76f0ed2191a36ac27908fe0c942bc81bf11aa229439287270caa196436a873f06fd4a9e321875ca5470b7c3765295802a0ef2941c35f036d49e601c82e7025936e66db8db90bcd497e33b855f01b212d292cc3d90c1548ee1ac923585ba0ae2917c0a50142488613f80d2a43713bc1e64e1d87b20f5270dce1d1c360e7a902c251251544de66192c2a1331e5c919505f81ae42d2773c35506093b8e15681f09dab138425c84b29da3138425c84ae9d93157c06c8da69a0708cc6814ebf860a1c6a0a2d26f0f8a05126c6cd8d1b160e7a720ce411c7e0e7a75cc447251a195a6fec2331bfa079a759c22d0466079c757c1f503dd39ce25e90709cdb22c43f64e679fe20f7477d4e4b89de0f2a721d2ad0e9138de298925c9c4712741ec84e107a934ee1fb8d3a9c4348a40ea4e1f8ace0eba70ac2df0dd50fc622783f107a5383e1d582c1a612075215ec2c107060af26fec1f5251537e61ed83aa9bef09240f94df189a60efa6f6c2ad1fc1379e06e81229baf36ac25a4dd38a8e154c2f34dcb80260ef26e4d23d1ab1370e26984b31b57000c1e04da78cee12da6d1d2310755368692783aa9b330f641dc479d8f3a200a6bbc4b924b935d618988229ae309fc12d4d6d85ae208a6b3c3eb07a5357e1f683d29ab307ec0ea4d5384a608b26a6c253184d34ee00783be9a6b093c696c2ad03e534963ed837e9a4710ec0c780a49a43483c1164d1fa56a237a68ec24f03e5346e42888769a330fb41ea4d17a6720f2a68ac60b0c0e0ba43754d138a621282688c2dd0221343e1ec84b9077d34360fd928a9a13093c1164d0787b60f2a682c0bf007d340e0fa81e6996b32d42f54d01879620ce419849c99ff1ed49374cfb860233ea67ec66f0e361c643a9872d073d33ee181839e99f31c0c2f74cf78b1a33b619c818c886b10d41e04ce389de13cc84c4cdf897a130482b4cdda26e12fc82f4cd183ea0752666c8590fc9332e124864f0c91314625f8c50999302a4919879700c9330625e849c997b1e344714cb7802a0f0265ac859093932ce3ba92190795314624e8b95a4b60eba56bc1cd25a11abe39d86ae9513195446dd32b10ed233e1a492ae8ee709dc3b948cd837e4b8241fc47d107d231631b8ad690371d8c40d4037838200da461c1bf119922ee18e92a6915f1d8c98a483b8a5220ea454c1bf1729228e0df92948f8314a43e0460f8ece183a0efc47503bd225e0078a88882b15bc20a44e58ec61392448c76518a1223e3b39368911706fc9af487f8eda4b9a439c2db056d21c63b68d76875f0e841d746df8eca1b7a36ec7650db905f60df817c82f706fc0bd4177837e05da0bcc1bf02f105fe0df817e8e8f1d843a347498ec21d223a1c7610e851d163b08744816b070c05a40b7838602da1d6c3a107590eae1d083aa8db71d9436d47218ec61c821e3c3a3078d0f2e1d183ca817b070c05e40b9838602e2329c7670ca519463b386508cb31d9c32c41238382048a08fc1c1023d04760e0811c8243070409047238ec61c8a393c7630e4d1c7e3b1871e8e4b1d8c39246558ece1952433c87f10e1210643f8866902f21fc42047db90fe1f6a000c81700011f1e40b87c68f63205c3d847af90e61eba428c8a310a121264518848900f228c40348659176219241ec8bb107921b6467886c908b233c4224815919e2052435c8db10d51f1644b87c48f5b225c3d64797915e1e5a440c8c511211e56462879490f7230c45448799186223a2f5c88b0bd5174e44085d290ef21ec2e9487590f2174a410c8770ba5)) (q (ReplayFast.packedGroup 6 0x313474852f78dc21832626cd7d0022002c626801b1a9131366268395038e0e6497592e6989b0e540e383991a86006c9738d4300360e541cc80dd189a0e541c7829a9063072c0e481f50036010c69946d38da620c2979c34f16a54bae06f80dd191104062f08100a5cf083c5c14c4d841e313202bc0131af901560e581c700aa015c55752e587c20f6c6a75255890e4952970c011048607aa131c1ab04c6035496fc15f25b316040c652d787e60f4a96ac2d903d14b36020803b09220e7a965c27908fe195a962c35f0b7218fc3ae52c185ae14bc090937b01754af6044834b03514ae623c856f10e94ace16b86daa55316e40dc42418a76497211ec241047a0c3a92dc4bd093a496c1d644f7866613da953c45908154a8e777866b092600fa943c7290e254a1622f840aa4fb13c424e526586c616e40db52618cfe42da92ac27f0136033a927c2810c413aee1b08ebaa42700541e0840d252a16a42bd8483073d48462d387a4a40f162c0c65205886e100a777c48f0cd53bae8d583dd233d3b862c1839e9dbb079c19781e89db31bbc3644ecb8b6a1d6a75dc5b5254d3aae2d485af096d3a9e1ed83ac9d43156c6d3481d903a08126c4cd8925453a76195815525b93a66210839e9d270d6c08685b303713a2e26483ac9bbf38b40b58dde9cfb39f41d74e8990b61272743c411075d3a0e02680009cfb496c92e4e7b87b2010a73bc4f124d1381e183815e9b9307ec0f78dc90fd138062c487389ba7121432082810cd5372e1ed85fb16be4a044494dbf8b5e0e7a6dac74d0d8d36c619a92dc9b2b191404d86469b2338546c4c6b90bdd360e35f8e148a17035c2858675096521c617488709af70cf416292c29a4315e466192930e4a0bf40be4d0b8af201840be8b7f0e493416081812899fb108c2054cfb85d604b2666c28d01a53326005818c997f156c2064cbb886e372a65cc65b19620d843224cb18cb61922657c57d0b0612d2656c65b0c4500c60188cfc995700c46e94ca9806233ea3d2c0310f4912a601884a8994700c49654ca180624b322f3c03125a90e7e01885e6861f00c41cf430d85fa4122151c30d07020c3a150c2a307160a8264ed24f075931966328b5e992f10ec2074c958822324e21d840a95eb2bd461f4bb1826a2ec2455c0450efd1a26344925d10b222aa646cccd24b9322e440865699134cfc1d64c85874248b2640c5a5069e4b6263fc34f0e9131f62d2834f104531e6955874898d32ee4616813319d1157e06c855f02c1319e5b18be902722f7a624c5ed0e22056c3894c45817e00f2613c17d0dae30963c587ce981b0b5c29786dd0cae4cac45e4bd183fe07ba5e6c2fd04612f2e32b883701752ece5e88c4f01e22caa5c8c3d916bd2d7696e807a845f1e141174b3da452356257accf502662f1a572c79901252b860058c8a8e2b1c541f34adb897a0eb2160c2c107592b560268092918b1fac92448b5874648b2433c55d08191e763ce80949057306c60380f31631206e91883ae8f7f1bcc6124791884a102a3c0c6a50e8d1df60df832100c24aca3b5c26b0ed51dbe43d93308edb002c682476b834e02ec3c587d88ed307f40f7475fa4fa08b239fc29303ad1c060fe81d5242207ba369d23107590e26440865480630e24018439b90660f321c4c76f0ed20e6c1c486d304b51b561ed88b48da74a1432246cd8c2608b2361c4590bf919e638082308bc7078412345df88220eaa018c0310ede1dac2f7861f085620aa2ecc25503dd12b6025877e887b4bf41d6439d936226dc318899c872f27cc31789ec872309440f741e1839a17ba0acccc31041042e63888370dad02ae12881f2806300c43b5876f0c3e108c7494065967a03c4606403183c20e9c3b7876b0c42187c032876d0ed21d7c2ef8391071210ac0ac80310de219dc26b80ab080a116438b9287060a04bc0c6810b196232ac6568caf172232a456a856d0daa165c4338540815700c433b815903c22d742ef83a709ae02ac085cea7097a3a62055c76f0ed232c4655862f194500c63be81590ed61dbc30f842b03c20e9c5ae86210bda019439f87690bbe17641c88389060e178c65286d303ba4a1c1cb86a5087a135c256810b07ae14440dc8c670f021b342988ea7015600c433f8c7e815702ac3b7876b118a18bc6df8cbb24aa31f2085c39107120c1c3b6876b080a002497c839d02c6042c3c88c9118f2323464b8c95171e0b4434085270de6206a256c39107120c1c3b7876d0ed617641ea83d30d86144420281b925f2058c3c88c8918f232346498c97192a2e3c64082c50d0214942f988ae872f17b433c839707aa12b4004439787220e24183839705722b8420283cf00121efc06b8eef17962b6a570c39107120c1c6258bcc8bc71df40ac81e1074e2b842f18c451d39178e2f183970722100c006829f03d11e061e7840e8efb1dac3b7861f08564bea0acc0650ed61dbc30f842b02b21b4c57a8b5c8da71164051933507a505665ae8ae503c21dac032873f0ed22b840ac86770ce631a43698c490efa1c5c57a845919091b4e2ef83a709ae1db47418e8b1d1239f46d886d3097a116468541598ed61dbc30f842b0c420e6c1c88159048d080e0228cc882b32d743b7876b0c42187c2f6806515ea116405180a5081e4c4c0ac931683c319b4338866f16ba1dac3b7861f00ca) (q (ReplayFast.packedGroup 6 0x195261ecbc5026630f272dc1330af230fa714c1c5038e072459281331615349607782c91a4a06a270dc1c5038e1bf437a8af4984707140e386f317632ec46114e17884a004c3c8840d19460ef266fc58125b9337666f8cdc9c1f16046d84e0d84720752684c04d1a11345e1d183db1a2d37d60df81c30092018a6aac2e3025935166fa8d5503fa35126fac1fb040239fa6f5c2530c2618e2676c58519d9376e0a78581031536e696887589b0304342d981b49adf0b9434b86ee9a970a140694d3f8096000226ac4d5073d34e6211840c9a57013c0004cdb87aa120c1eb4cd7865e0a6a64ec337191309ec1234c4d8ce61c6a369c6d3078d1e763ce823098731034240840e986f19bc3948718985f003c1dd4c25890a19aa5dac67103c12e4600192f496b3184c2f54435802610d25abc42508112d4e2408677195e36fc6d34b51897e49725a7c50707ad1f8e11c924103b21eb43f14b4d87424cca5a5ccfd168f16a42064b33874a494a25dc00300f5014e25d84970bc214c4573843b080a2ccc02984b9168e497442a921909b22d265c883bc80a72b9c202805307822d1e02981cb038e329c42f80030092072c0e38053194e2ccc573843b038a072404f8249168e044408784e1054e2e6c6bc4b478092072c0e38053194e2ccc573843b097614c473b8d6e80a714c425d8ae7080a2ccc024843b0396071c93484e109e2014c03d8d7c80a70f0c0e285e50392000c0888d6f1c2e002c1fe8d3d07ba014a5a1c25b013d2cce5998b398f923a52599c04d1b652bbe5778045009635ca577cd65008e3692576c74d0c892ba60248d8695cf072c0e280a10bfa217a029c05300492b8e0e281c919ae30dc0778b5695b307140e48cdb187203bc5ac4aaf89b21a8254fc4e1022124ce0e281c9163e03cc617485f809201346b240558396071405040538396071c02a8ae300a62ed2414d27316bd1f260e581c508b202823d8cdbd0aba36923b8c3d9007912ee02684bb009e01243b88793872a0e3c1cc83871b1a15746b947718396071c2f28ca7085601ec953800b07fa00943b88e390aba3ada3b8c6790aba3b141ee8d508cf338f41ee8d3e897736f42ae804f1b490b061ee802482f307140e480d710bd04060e581c5013d01d60bd81a526aa1f2202bc395071e0e641c38d8d097e3602012c1cb038a071c2f081c90006015c6be8011001600945578a9f157e01d406f80dd15ce2b6426f86970d3219ec5768aef05ae14bc192857902f204040b08aeb026a05f471c8d3f1c521f3497592b504021b7a0bcc1cb038a2afc0e48a9f038e2abc1ca838f07320e1c0888ae901e2383469e8e1725d607d4100860d1c3505de3dd846480eb0e546be838f070e0e640088ddb001634e4012807503f6378a043c5a5069e069a03ac1cb072a0e641078aca804b35f4005801100ae0e541c78399070e009469c8deb1bb601d400d877102f217142b98c8905820c7413886790976021c09880b9184a05da33ccd3900360e541cc81c50cf105e60018d7d0022002c01280750ee234e400d838f072a0e641c38ddb00ae37ac0e281c70f2605e40b08c291baa04dc25d4793800635f4008800b004a01d43b88d390036015c6f5838f072a0e641c38ddb038a071c0bc8161097604c46ea47719a72006c1ca81c707324b9a0bccd7d0016009469c807500360e54008839900ae07140bc8679841e2f520bccdeb071e0e541cc83871bb6072c0e281c70976021c0988d9f02f202843e788490cf2383c119840500fd19e623c841689770e840e581c70ee2368491e84111a96075203ac057004a07140e381c916062c6c03a81310cf215cc25d46799bd60e8464e44bb9afa009402b8deb00ea07240e28b1b038e2c0c09a813316862d3400886790f261c2c25d8b5111aa1f4444547938392071c58181c5163601d4097813316860e3c1c3830a8cf30e541c785e1039219ec25e82a51bea2ce42ad86830e722d4203ac1c7004a000c0e28dd502c2157403a44bb8de21c2c5a880b1864a1c8a03ac0250392071c58180571afa178426c8b490ae605e49498df51bd612ec00181c51baa057c17781610a622c6c695800b1a7206ec2b08e050c2a01d40448087016219e42d2882080eb07140e38003004a37540b0856102be072458d85db03960e1c6cf80a1013e117c499875b25e500966be801100ae000c2ed81cb038a071c2f285e1039231345818b1b0f26021c098802525f236e471c92ff0142385c2ae84591d6e3ac428a84f1169500960e481c5189a2c6c0e38b0300ae35f43c981310022000c0128e2902c201d45a484bf0aba398a03ac1c5038e05842f087b0804b07240e28c4d1636071c58180571afa1e4c098800b000617840128d3f02c201d45a487b18aba136203ac4bf0aba3542012c1c9038a313458d81c71606015c6be87930262021c0088395071e4bf41d68829105e1e543d8802501d209d418e81d1166601d45a3857708f205f461280b8926707240e28b1b070e1f243e793550f16069c36b85a5169e2d4c320870f1d951e4e008800b0f2607240e38b031266396c0718c9c9cb70e541c781c925f5352e119807e8f2707244998d4b1cb61dc43c9802503f639d297fc1c9038e2c0c1ca81c5071e04440808b4925fb038c97dc29b16714be60e481c51636071c5818161169a04d471c4c4d80ae) (ReplayFast.packedGroup 6 0x16c02e878d18e631a423f861b19e1172e0e48b4505ae301c1648b9d145a36420e9c1c9168a28b433d81d305920b5c5ce8d91180d074e1c785e10cf6074c67a873903922d1451685cb01be33bc41884da8b97072c56f87cf18e609c409881c9168a058c0dd88090b96170c2978189180e1f44984837e90130e3c2f0867b03a633d439c81cb15be1f3c63981c9168a28b40b181c5038e20fc67288090aee15cc6348cef0762135c418c6770bdd20260e58adf03922d143e78c73107e339402d82710cf604c40e28c1d02c606ec0c48e110f9a1f4400d87bb18a6047c4388193180e1d941bf41d383a6301c33e8cef0cfe331c0e48b4505ae20c40e58adf0f9e31cc02d82710cf604c40b18395071e178415284df039e0ec411d8ce5260620220e9c67b03962b7c3e78c7304e2074c6788763026207245a28163072a06ec377930910fe17fc6298ce505a64c0c1bf48318cf6072c56f87cf18e609c40e98cf100b607245a28395038e33a403f8a2f180e1bbc43f85ff1062314a517c1cb15be11e43e78c7300b609c433d8395071e178433f867d198e33bc15284df039e0e9c95847cf8cf6072c56f8395071e05c457a868f04ea09e46298cf110fe301c33f930d198d1a3e0b88af50af2072c56f81d319e2186c674847900ba05b40e58adf02e22bd40e98cf10c3633a402e81c9168a0e541c787cf24ea4c620e9c5790ec604c40e58adf03922d140e28c1d145a058c1ca81bb038e0bec23f8c070dde4c242f88c71114a229c995878f104a4ca41648c53173a21c49838ce5093e14b42d2887682e304c40e58adf03922d1430c861d19e233a402e857702e21f3c0bf81d301ba331a0e9c395071e0a7a0b8c1cb15be11fc0b6c849082d04c60b181c5183a04c40e58adf03922d141b78371064205c418e816d064a31cc6638cf50c3233c4347801b03a6314c33d8ca48d1f072c56f847f03922d1405e937d0f1e14a429788a519de301c32c85f11add074e6398cc703962b7c0e48b45145a28bc00d8c530efe076c3f281d30bde1a3c735533b8e4e11e40ac454384f211fc2a15337838e072c5598bab02c609c413c8b8b0c322f0a346c1c9038e2c2c346868f177a2e640708de49ac7185c61148db88fe236c638486188f2017438fc821108a105a059c1c5038e058c61b9335099604d44c18cf3093e165c3b081cb157a15b45e2867b03761a4c34a8c1917f614a406f82cf0165132e0b19335178a30dc33d81cb038a06ec0e38959155a2dac6798599093e1d8438f86930d2a2ea45cb85670a520b3c07080b39c0a14ec265867910c221746b4930b104202cc091471f838a071c5b5834f0b32072c5568bc5072a07245d88c230ad61c7c46588d325564cac3a387490d4a18a437685f118e22eb430085ff1ac62e0299acc370cf6058c1ca81cb038a071c0e48139027e2aac4a38af719e6127c37e859706864cd45be83190e42232c46992ab26561d1c3a486a50c521bb42f88c7116f218042ff8d6316c14cd60e281c9038e2bdc349869516e62d9c61dc0e11c092f0e0e281c7178604cc61d4aeb838a071c0b185db070e1d6424f83950dda38a40e581c90cb618042ff8043266a358400d802115d54cd60e281c7170a04cc5ec4e1995e63862994c01b05a602f40b888249c330e5437681cb15be07245a2865b0c0217fc6298d638086006c6b0cd631ac21cf46ad4cf38bb60e1c9944c0782c6301c6794ccf8f0638641044af582c607140e38af4998b0d0c3a34c3d872a0e3c2f080df01ba0a7c26d8cc4980f07140e38c3c973b058c0e281c7199e301c09a8b9ca66707140e4800302214cbe2f084da9143184c450532d910e1ffc68447038cb617bc99387030c3d4ca65798758a64f196c32353258cea141c25b532388be103a98cc29f198d4c5e13c8654a62b2dfc0be4a8984f211fc5444d6d8a5e35b2989c73d0d6519e6215840c82c707140e381631c65009671c85e50cf20ff401252e38416079a620c2d70a5e4b8a3dfc7bf0df21bd462047bf8f7e307290fc1c7038a072457b89470a4614bc5ba8db916f50f1e90f83c6a5ff4c2c99e92fe98ff169463f419b833611fc13c882306fe05bc0b9878f26d61b5c0c8811e833709e40cd42fb84f214bc16b83252626066e0cd8199032a0dfc3c7936b05f54c4e192857908fe09e429782d71046174c0cb8193267a1b5c0b58036a61328b40e28c1d038e0d3c1a3849f260e333a981d36b0f1e14b498052fd838a0b4c1678bd9180a1a5c43852fb872a071447288d70e8e1a94375867b0d264c0a6dcc5db072a0e1c35d8db90dd53856983849e8e830b4c13a801b06fe4bec3c792fc8e4707140e3813313224c1c24f81cb158e11fc18b8395037613ac3768e151cb630fc38b85f10cf63bb439188d311aa4cac3c6874125954c1e2ed83870d7a36e470a530587320e1c12d53038e4630fa980c01d08fa4bfe09192fd82d602f297dc01b04ea05dc09152f98032100297ac69717794bce40c880f055d4b9e43a927390ca13ea934c1c5038e04fc09c86f916f9494e0e581c5157a09e460f4e7f838a071c6108135175d2ec60e281c717612f1e0e581c5157a11fc2398c1f0c7a305a5e2c1c5038e0724580813516310bee36b816b023d0bd60e581bb038e07245d58bc7178a2acc5858bc305ea0bec3b182d704f211fc731c825114e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c362849e88830bd40e38131175607145bb834112d606ec1c4844106fe0c4c5cc85bd02e111060e3813112d6058c0e28761101234c21c4c1c9038e04c4585896b05920b3c5cf8b99260e05c217ac379038e04c45d58163038a2ddc09d834103962acc57a82f50b7615d42b88c69177a1104221849f0e2e0e242e780bb0f3e170c95587808b9f07240e38b0b03962acc4b6801d176e36842e5c3b11d85170e22081c702622eac57a83190ec607145bb834103922c2c1ca81bb0f421e3c661837f0e420b5c33d86eb180d0e262218717038a071c0b182f5088204c457a8571177a15d46348b7703962acc2ed85e50bc202140c8808b1c4e2eec1c4846902f2108c26c43898262071c0e28b7703962acc0458bbb01122e4c0b18443093e11041bc8bab0c52190463f83891785110e0e381c502622ddc0e58ab308862eec2e180891726190c98245c38262071c2218bbb15ea0bd42b88bbd038a058c2ba8c690b762eac18c876306f22ddc1a081c91616072c559896b037634945cf9307180e0b5c3c1837f0f161f6c05d81a9003200740788bb7177e0f3c9674443838e04c457a82f50ae22ef40e281630aea31a42dd8bab06321d8c1bc8b770682072458581cb156625ac0dd808b1a4a2e7c9838c0705ae1e0c3c588510176006400e8bb7259e0f0c2214441838e04c45d582fd02c50bd60e3813117562bd418c876306f207145bb834103922c2c0e58ab312d6058c0dd84410dea127c0b98bbb0116168c6928d6d173e4c1c60341738de2176c1c381c5038e058c57a813117561bd424f87590eb618a44b5817305ea16f635a85ee8883071c0988bab06321d8c1bc81c516ee0d040e48b0b12d6058c1ca81bb0e4a232c46a88d72556209416482d7059e2e7c6038b99260e127c2d287470f1a1a9429492f50dd50de60e38131175607145bb834103922c2c0e58ab312d6058c0dd85cf0b8a11e423f847318d22f0c5dd861b0c2e2bd45c681730e4a235c41282d305920b5c5c28b9f180e18046c4417382c6176c0e281c7070e1bc437a816f893e18f43ad413182c604c40b9837905ee05ba1bcc1cb038a058c0988133158e071c3b38763178630fc30b8619185a01fc02e8d2882e7072c0e28163026204cc56385db038e0e1c138826b04f2319c5fb8bc30c3205cc31f823b8eb61d740e9c6730e3105ce0e581c502c604c40998ac704f22f0c0e3827118ce186457a87170f7e3ab20b7c1c502c604c40998991062e38a40dd81c7071e17840b785bd0b86148c294852f0a5a30d46198c07185236e497e849f104a4bec3788e1b0d261ce20b7c1c502c604c409989911c52071c0b782c905ae0b3c6058c07180a4c1c24f817115ea396c38b8e1b09ca235446592ab02e6167461a86bf15d61c8c5e14173839607140b1813102662b1c0dd878d08fe1d1c5e186a515d505c61c785e109d61a54626873882df072c0e28163026204cc56383171c5206ec0e385e50f062094961837f100e212499588d725264dac9818c2902e21d040b981d31046396c2bb816f0ae631a40918c330c2e00641d88bc3080617c42a141d382c604c409981c517b230a40e58ac7062e17941cc85bb03a619545e186030cd608ec57a87250f7e18f431f88b9186108ee0e581c502c604c40998ac7062e38a40e386190c2e319c616805b04760624975841883a702140e28163026204cc4c885db038e17941c38629088230c423483cf186a167424f875b0eba19cc0cdccf90e3105ce0dd8131062e4b0c0b8882511ae1e0c995878b039607140b18133158e176c0e3838702e602e42dd805b00ba319c634861d0c362bd45e18725262e1bc43df86290eb505c60e581c502c604c40998ac7062e071c23c847f18d22f0c30b861b15ea319c02d8d208263058c1ca81cb038a06ec0e38387039228b460e8b4515be04c40e983790b96301c3b2852f02e230dc679849f069e16940cd8cf10f9e17c44188ceb1ba63244579826b0112349415c8b9c906306ec0b181c5183a072c56f81c9168a172c60387650a5e0de409881c702e228b461b8cf3093e0d3c0cd8cf10b4a074c239808b02e609c4639861915ea15e417dc78d11aa1c9a0b9c78310461e2c0b980b882e307245a285cb180e14bc3b283790262072c56f81c5183a28b40b181bb038e0e3c2f0817119e20bec0cd8cf5069e1ce4404ccf9093d05c60e28c1d145a058c2ed81c7070e05c41a7834b093e324431f868f8eb64a943ae417183922d142e58c070a5e1d941bc81d30262072c56f81bb038e17941cc87cf0be219ac0b888250d1e235c639805b1b2e01fc30b8af50af21c9a0b8c1c9168a172c603852f0eca074c09881cb15be071460e81630376071c138826b18e632440b8861b0c7e2bd4674849f0af21c9c23c85a502b11f3e3b288af0dbe33d44608619104a09c463945cb86f2074c09881cb15be07245a28163072a06ec98485cb1a5e1bbc2f8854319e221fc2ff8c530086006c6ae45cb82c64c241bc81d30262072c56f81c9168a071460e8a2d0376071c61b8cf3093e1d842e58cf104f2066c41285c30a52235c67787270d2633d22e5c1c5038e058c5168c3719e6386424f437983a604c40e58adf03922d140e28c1d145a058c0dd81c706f20b2416b82cf173a301c6639307093e16942e586950d2e2bd467785790a52037c39388c311aa) (ReplayFast.packedGroup 6 0x31c445293030f1a0b242cb8e15173902ce0b8813102c6019c09a81c5027230844c1856d038e17941cc867b186e33cc059849f1762165c61183250e4e232c955817306d2494c3a486010c5219aa0b9c67b00ce058c0988139026a071461080b317620c942b6872711a64cac46592ab038e30dc4c18cf3093e308c2cb817103962af41ca817306ce1d1c35286ed0be2180409d8659183d05ce33d806702c604c409c8135038a30840598bb1064a15b439388d502e207140e48b191306072c55e83952606304c302817282e304c40b18067026a071409c8c2103922c644c181cb157a15b40e38bd3003605c433d8c3719e602cc24f8bb118460c9439388d10f761f0460c869717f60374702417182c604c403381390392071409a8b1903962af400d82751842260c1ca81c70dd61bbc09d8171017a016c02e8c67182a18742f78bb10d6a1ae435b86730f7e20ac08a8e2682e307140e58abd072a1bbc09d85f103922c6400d82750bc21e8c3c787bb107a22943e086591832307c2ff8c130a5a492a09dc47f08fa307c2ff8c1280cf04c40b183950396071c0ed84cb02e21bbc09d8067178a2ab414882a508fe11f45d685ff17450a960e581c7155a2e0400d827505e202ea148c1cb038e2ab45c0801b04ea0b4c0e28b6b072a1bbc2f881bb071e02140c8808b032e2e9c1b78bad0ece31c42a188a5114e4dac670811d0412073c14882a5172d0dbe2ed81cb0bca07242ff865b008611a469e82f58a220f52178c1cb038e2ab45c0801b04ea07145b58599072a1bbc2f881bb0bc207243d1878f267a20f44528659175a17fc0218ba31a4e14b41f485d3074e159c26f8ba880cf0e5409884cb0dde17c40b886a502c6072c0e281c7071e072409f8aab128e2bdc1788b6105a609d400d806716f217fc32d804316da356c6ae852d08fa0bd43fb8209040e073c1b780bb0f461eec0918293054a2d9a1b7c1c5038e0e641c3808504aa09845b242f5838e072c0e28aab08fa072457b852d0bb617943c7881701760f9c04283c3087e11a45b84067838a07240e38163026204fc57b81cb1556006c13a82d3129205040dd876708fe31c444d88a5114e4aac3c78ce1017a082493792330f5a1e5c033921f093e1bf46624067a6d60b4c3c681230ad2159c92081d100cd04ee0b1813103b60e5426586ef0be207140e3813b10e20dbc09f894705e90dbe0e581c50376071c5e28aad12b62dac5d68ba3027a16643b3847f18e214b400e88a5102e1e341f485690ace499a17ac3950262132c37785f102c6072c0e281bb038e07240a0813f1556252457b8b7916da1d9c23f8c710a5a0074452932b102e0fa4000882f05e221dc2b48e1e85e304c40b181c5038e165c2c9849f1b722dd20edc1c5038e39fc09f8b7a82e304c41ca84cb0dd504ee0988395038e04ec5d784cb10fd04ee0988163072a07140e3813f16f64cd443f413182c60e540e581c7026225ac5d58ab3027609d413c8b85178605c4603887f0c0205ce57986ec82e304c409d8163038e2eac0e58ab304f22f0c0b88275170a0dd40e28b7703922c2c1c3852f02e6048407680ef10e62e7a0b9c13102764cdc57a81c703962acc1388b8b02c62eac13c8bc30c362ee42ba847906e20df40e28b7703761ee43dd8cc310ea1c942d18173177506560c8819926b604820b8c1c703962acc13a8b8503922c2c1ca8399003200745db8603042d04ee0e281c702622ddc0e48b0b03962acc5d5896b02c60e541c782f5032a02140c8808901162e4c5dd837902760dbc18a831317162e640b88c070a5e0bc4090801b170a076c152868d0bdd0bc60e38131032a02140e28b7703962acc0448b9301162eec1bc8bab02c6127c178819906821edc9558440827707140e3816302620bd40ca808516ee072c55980891726022c5dd8379093e1d84178819903222eac1a081c916160e540dd813b0886301c1c4881908ca4aac3dd874702421a9429486eb0d262ef2221c52f05ae1f2a1bcc399070e190c12f413b85e2071c09881c516ee072c559819501122e4c0b18199010a0bd45d5813b06820724585896d12d606ec00d801d170a2edc3bf8379180e1d9416b881908ca4aac95a8443101211061cc83871c8e1d22178c1c7026207145bb816305ea2eac09d896d12d60e3c2f082f0832b0bd40e381311756058c0e28b77027625b44b5838f0bc20654178c6f10e7233cc24f86fb245906560e381311756058c17881c9038e04c458582f503962acc0ca801b170a00745db8379180e0b5c3b28bab02c607145bb813b12da1dfc1a0896b03760dfc40c84650fb64aac95a844319f21102275c1e1043111060e38131175607145bb834103922c2c0b1839503760e1c24f8c4d0b4a06a469280ed0881110e0e481c702622c2c5c28bb706f2301c16b852f11262eac0e28b77068225b44b58163071e178439c867b19e61b7c24f85a50e922f042fd43798392071c0988b0b10e230dc34a8693173230ec5de419585ea0de40e38131175607145bb834103962acc1ca81bb01761e3c0ca8443180e1bac1c484eb186e2e64698831306fd110e0e381cb02622acc1bc81c516ee07245858395070e4b0407680ef08830aec5cf4195838e072c0988ab306f202ec3cf92ab0f1e2eac0e28b770682072458581630d4a110460392c101de03c40ca8b9f177e)) (q (ReplayFast.packedGroup 6 0x48b209bc1c703960714555847908fe2dbc30b8b78816700dc1a181310b2e1bf40338163027207140e481c7027e2bdc16b852f03962aac3b2839503760e1c00e847d103e174c955930b0e8e048435286a901da0aec5b4403780ce1d940988163039607140dd81c7178a14bc16b80370cf630dc05981350ada2af44c18cf3093e165c09b801d08fa0a440b7878d06e209c446a872718ce18645d84137826207140e38163006e30dc0598135130633cc24f859703962af42b68067178a14bc3b281bb10c204c40b180b3026a07140e38037186e260c679849f0b2e072c55e81370ada19ec0338bc505ae14bc3b28c15027605bc30d8c670642016c70880dd17f620ec2f78691183105be0e281cb157a06ec60f925308fe05ca09ec0df0246133442e87b88277071460a8c13130a072c55e852f0eca179400c801b17a61dfc6d081db02de100c45b83b110ba306406f84cc816700dc61b816302622f140e581c5038e2ab44ad8b6b027a02cc00e8ba3027615a42b38537174a36842e58ba8827704c40b181c5038e2dac0e58aad178a02cc09e895b0efe007400d8037186e2564679849f069e166433d806705ae14bc3b281bb027605bc45f88c10f1a209423c847f174a2eb430d8617171905be44982d70a5e1d940dd86df0bf62f04544413b838e072c556816302622f14059801d1746006c5c08279175a180c0b840b3838a071c0b18037186e2564679849f02622dac2cc81cb155a19ec0338bc505ae14bc3b281bb02de064c5d680b306e209c45c4861b0c322e9499d8bb08167071c0dd8bc503962ab40e28b6b0b32064c5d6834f027611e40598d631749064e13c847f027505be0e38163006e30dc098895b0ad2159c29b8ba508463b0c1d78d2b105d00de0e3813102c600dc09a813d178a0e3c2f081930ad615a42b3853517622ea439c819b02c604c40c98037026a071c2b48ba50ace2ea40e58aad02de2eb423f827912b604f40338bc505ae14bc0e28195010a0644044808b02422e3c5d387bd06f24cac24f86550c5648b20cdc1c7174a25644ad81cb155a00745d18da10bde0ec433b8eb6832b072c0e38aad08fe09e42f080bb0f1e229463885f309be0ec45d141938396071c0988163006e04d4556816f175a11fc13c859900ce2f1416b852f0eca06ec0cd88db0ba62e042f8933d02e2065405d4171872a0e6400c821682df072c0e3813102c600dc09a8aad0b32019c5e282d70a5e1d942ed81c503760e1c0e9816f170205c42e988770f1a4cf442488d505e22e2413882a5174a185c0c98bb1171a1bc43798823093e0d2c3ad863f171d0bc60e981c7072a0e3c30c8bb111224c345cb42a58396071c55685e504e2017c05e8419003200741d38ba30c06100a0c9c1d3038e186c30b8b8d0e4a2ec20b8c13102c600dc09a81c702de2e040e58aad00ce2f1416b8765038a11e4239847d174a2e9c5d1861b0c062e240b88271093e0d3c15280b282df058c098813503a6072c0e38aad0b32019c5e282d70a5e1d942ed81c503760e1c0cd847908e62e945d386171762064c37886f302dd064e09a81c703962ab40dd8bc50b32074c0cd8479174a185c5d8861b171a006c13a80b30e4a064c46887bb0241074e0e3856b0ad22ec430b8ba48337006c13a813b832a174c99e80ba8167072c0e38aad0376171423c8ba50c36185c5c68bb1104a235c392403780ce058c0988bc505ae072c0e281c70bc22af45b5813b17a6006c059849f006e0a9423c847f182a307c30d861718ce1c5c190805b1b3a20ec21b84df183102ce0e2813b17a6072c55e80670262058c2ed8387016611e423f8bc7182a307c3ae875b0c2e074a059cbc5038a072c55e801b04ea071c5b5856d13060b5c297876503760e3c2f092ff11ae174c29c80b2827707144c181cb157a058c0e385e5073204ec929827104d6319c5f8861b182a11e401b819b0c7e19aa09dc131038a071c5b5856d03962af40338163178a0b5c2978765037604ec24f85970522304c0ed82a5006e11e423f8473182a307c60b861b0c2e374c6338bb117e20c84392834d226d00de0b18131038a071c24f82a50b2e2dac2b68067178a14bc3b285db072a06ec1c785e1070e07243c688d509ca2ec439c8c4d0e3619dc61e803701da0aec28b882a854b0e3c2f086f10e72308a0edc1c503962af40dd85f10c06076a148c01d08fa05ce97f85d2827704c40e281c716d615b44c181cb157a019c0b18bc505ae14bc3b281bb027605cc2f8819b03b7236c60f419b8bb60e1c32d868e82e707140e38b6b03962af40dd85e5073205cc60f866b02e218a45e3863f182e207c2e98bf1109a4cf498592ff011a111c98080190786100460941738bb60e540dd8399070e11fc54485d30c524bfc3ae875b003219cc275413b838a260c0b18131178a019c2ed83870b7e16542c98c17183604ec0b88c1f02e61d743ad86c1033505ce0e281c716d6072c55e82d70a5e17943148457262e2294453930325fe4be460941718bca0e6431e866a827707142c98c1b0b7e260c2ed83870be204ec32c8c1f0cb61d7436085ee8277071429c81c716d615b44c1838f0bc2227466180b389ca2ec467c873880cf04c40b18395039607140dd81c70392019c09a856d02722af44c18b19184205c405988710dde21fc60985f10276307c929852d0ece) (q (ReplayFast.packedGroup 6 0x8e497647e385261f8a619c4bd24f930c60238000985b012445a4c2985120d9a611c03b0db20102610c4bf097a3e3a5cccb991725307e93380010822216c71b840c86df117c1b74c1d897a1fda60dcc9f1833081c60bcce1114d305625e8ea69827011c3bf4c0b874601343bf47cb88221f2a603c561081d3016025922c97ef0f6c3b94bc7809a48b25d5c41119262d7a276c55b08222eaa04ac4ed012912b61d184ac978b07f40eb4b9da50221644548b9c97870e8c69f4bc1a08603548244bbf80022ef641c885b115d2ede5db90d697770c5c41d4bb987b63cea5dbc0d5212d18b631681d49763449c0ff910e975f417c8db4bad897e12f48404bab881e10ec6d14ba7809e3fc25d2c3dd16bd2e8e99c8b9c973f09fc1874b9d89e20f323e5c00305261f2a5ccc43b11252e5e1af81b4972712fc4074b8f8a62076a5c6c4f107952e2e2c0840c971301e403e858b25b92e1696385149703388c1d64b7d88520e7c224840a96f711542144b79838e072c03c4b77864e0a723c3c1bd0f0d2dce30a933096e30e8421e462d8c5a2d7a5b6d311075d2dae64d808096d310c4065807c96cf184c4464b6587ba1dca214c41f08512d861c181b8969f0cac96e4b4b8372381a5a2c40f187236fa585c5d509bd2bd62ee84de95d701ec19a807c956712cc55984b695bf09fc0684a2f945e407a559c57b09bd2ab6194807e95130d843ad4245848a08fc18747cf875e1f3c92e4a2f85263f624c2c74d0d9125b617e920a92d70f741d6495b87b221cc1ea48db89de1df2467c57b0b061032461c5310cf122fe298840c9173112c20f840a915f0f34454c43b1a26103a449ccd3075921c61d085eb105a21cc438488b8ab632fc5a9840e90ff0e8443f928a8fd307f41d087e910fe087c1148e2090ff223491687e7043a07523f4c1fd0ed24a2c3f787e90efe48f411181d490e713843be48719c3a0eb2430c3f307a921762788d16885310a41cf48538ac600da3dec4f10f7920fe22b883387a60f5c2058831a422103a415c04f1fe5208e695885a901f102c20784110a6239f2404c55b0cf1201e22b8b4e8fef2ccc5a687cf8a62104420647cb81d64bb40b4823301011f0620883d90ee51efe25e84bf1fb91ef624e885510a6486491883af192a0f323cec1c11ad91e1e3b08c7c8f030704692477d874a32d23b9c3a11b411d063b088ce827b14a409e44438382110a2a1c1c30a851c8e0e08c408e4301343ce4717837a3202362c5770ef91b063b2877282df0cf40b74067858e019a0a0c1c302811ae60e192b88d1f0c4c6bd468d87d63a6231ed213081518d61d09232806300dc018462b8a5a20fa2e9c32511850ac624082b0847709e411d416384da058a2e7c3a30001172e16d92d48b87108c5a543238646342a2dec00b188915b63b188a88a7b0e8c635421588fe4c5a058c5790161084e10a8393042514e629792b28a6f035c90a453585ba3412275c673253113963398db4899b15e427244cb8af2222a24fc2e910fd11061ac887287130d6c6c0437d86c64aa21bcc2eb0ddd0dd62498ccc86e30bac09440718b0e01c21b7c41108150da672584ef10650d9e24380ce85ef108c3c342f18cb61822158c48307790a961c28393056d0a462b78416847711fc05c8837262d076e2608b3283a713e41e5419b8a5617cc36e41958afe1ce20c9c27b04b105ce0e082cf258505c6136865682df0c4c162878282c718cc32b413b84fa04de1ac825882630e4c1c6829a81674c740674067869a148c07986ad03da0484158880f0f6d00de2ed81c5038e0e1c0b18131006e04e409f80b3093e04ec03385bb0b7e16545b8813716fa0c6439288d3265608ec0e381cb038a2aac314863d262e2de209bc1c5038e058c059849f026200dc09f8139128e33e41c785e1026d04ee0e281c7027204fc4a3838f0bc21bc4934813799e61ce2033c163006e0bdc0e281c702c602cc24f8067026200dc09c81c9027e2bdc297894703962aac3b285db070e04ec453817118ce0c5413881370b8a15ac2b48b7d16de185c5bc816f0ca904de46b81c50376071c2e98725026e2df20b8c1c70396071455581bb02e2174c23c847f16de186c5bc4171838a071c0b8413b80ce058c0988037027207140e481c7027e2bdc16b81cb15561d940dd814118ce04ec0b8c56b0ad22df430e8b6e8277058c0e381c5026200dc09f81bb00ce1d9409c81cb1556072457b82d70282319c059849f0a5e251c2ed838702762df430c8b79151205be3148cf90eb5050618a8271104904ee0338163026200dc09c81c50392071c09f8af705ae14bc0e58aab0eca06ec18c8725104a235413c82710f1a2de463384790c362dba059c06702c604c401b8139038a07240e3813f15ee0b5c29781cb15561d940dd86fd0b2e0d0c0598b7d0ad60c6439288d511ae1e34412847908fe09c45b78b790c36319a059c037068604c42cb86fd00ce058c09c81c50392071c09f8af705ae072c55587650376179405985690ace2dbc5b986170c3a2de46338279062a150c41285f10be623945b687490e8e0ec431786a707f62dc41e78b748167058c0988037027204fc09b83430b2e1bf403381c50392071c57b852f02821d940dd80b316da207c955886b0e921d1c35286a716ea04ec24b853c827707140e389490bb6144c1e78b710c6a) (ReplayFast.packedGroup 6 0x4cd603587f0a64307040de93212653086c58a52ff80da4bfa990c1c3037a0704549931f84fe04da98cc5d5030d02ce05f80c901654c5e1ad814f0b5a16040da87a726194c4e01d82db0f691a8e35184b11bd22a8a059c35b036606dc08485d70165490e92186dea5f3124c97c4ebd838606f42c5858115822b1c75ac3a909323ad26fdc0ff001137ce26182dd030e160409480ff096137a66f48eb51be613247694de99bf637a42608ebc9bf712f425f8dfaa6230cc414d530d821200223dac335061e0a0c3da4cff829a1fb6195929a8f6b0a1401d40f799fe03da0f8c0f70f6a1fb40f8530b86620632268c4d125e9372e0e081bf038606f457b80271555368e16e936280b307f41ed8da31b962d7c44988390ade49ec0f783c900b211dc20b884b114a094430753098696069a983c0490ee94c161d2877e841b033410683f9008505260258148a30f00540f4516f919e2d1231dc8950c7541ae739916f22ea13048334e73a30e39cc8355187899212fc8c35303887633f297ec31325f94c06249866aa5ff162c0c552fd859a206297dc38d25b94be614680cea5eb19c425a52eb86b20a0418752e1825a043a96ac6230c3e0cdc967c5850e714b1e2bd85a7073d49f693e83bea587123c30f52b986aa0c1a959cc3925d2103a958c2a3060e0d540b052af864e0a6a954d211084212a420752998b621c6a93ec3c1242212d293bc1cd05413b861df8ee1077949d61278253230949a625f907ea4cf094480e5259851e387a929c459180d492e22f880ea4930f740fd80828f030d1c3c047418b3a1d02920c3a30efd04f62b9813c90af0e9442b45438ece150a1e4c3a307911c5e3b0871696d3002c5b445d38ec6174a0d0c61503412f3630a8bcc82c711c40b140fd801e03f26e1c6711b85487e1279000a42b09443099276a4270bbc0b3520b85de063c0b34d4d8c2635322abc557081d480631391fb86520c12869c7290e21008e02f8022a087073498f4e9988ae1d3441f864d070e0e6412c4e1b88ae0f5a6c4c43b080d3576105800d03d12f062d786ce973b11641eb4ae78e52189a3decb9d0f7a35746c48ae7208613bc5e084bf1c353a262778e1b9d322e4a60fc65b0c0d2eae9408baa975b173c2778e888487000c1214b9d983e2e748698e1b1759434e02785cf1d85417e39486209d3310ec1cd4e37a43248345af8e3703dd1c36207870d0c89340625e8d009c2b1c746d047cf90b620bc25e87ce9b4308cc3134c518cde38523decc5120be31445ce80070f7a12f496890809abb36845ce4c51973a36845738d5d20f22e748788c512361387e3378e1e9abb0e8460f84f1009e2efa60fcb9d15ce001c60f84bf097a4b448464c1f809e0e8460f4b9d9d322e746ae8b9d210a12fc57387bd2365417e25f87bca0931a2c3105043a1e203548584ecb837e070407340f7837a070407b4e7f8bfa3e8a5cece7f1d322f0476584f10c2a0e845ce85eaa03f0f645c64ecb95ce41e274ccecb009e3a6484284bf190a184c8e58b9308be408c5e18ec29fbb13bc24e4f8f88be32c2765ce9915ce46ca761c82f10b61f3a759ccc30e4d30c61d08c309d4f117c5c941a1809e068274cc04f0c2a321273fc6151b3939f630a861323f52dae394861e848719e4215824316d64b82573cae71cf91d5e2d887569cfb0e8473e861320fe256c5ca8e83203939f621e83a1106222347418fd89cd7184c30a90d29cb7196c3054e1f8e52387a723c53124ad38de0fa92589c530e846094e2785360b9434d4e2385b60ae2710c3630eb934be3098d2e9c3f1a8446784d89c3b010401e8289042135ee3088d7a9c37001c9684e198466188a5cac4bf08b24a9c20784110a622e5270ac7290d4137f63bb92489b7f01247c24b95972a2d426adc66d1ab536e630a8613240105260c881489b6b0b9c095423184a608c22a6c44908aa0e7c213854d0819349e25e8b8090c7218c27e48538c26349a184c3870bc20e3c18488529b43001c9524d9d897e1fda5e6c04f1799356e3708d5b0d3a161426c4ca580960644652926e9b231a6c199829a9b1343ec06a90b898a31584279840d082231426c0c7b501f535ee91f88b1262535be30286ec9adb4a5c6b1c1a90f131e244724d5da176035487e4d5b8dc21a7a69ec2511d6534c637086c695cf115c57383d30f82102a395c69f0d3a1cac26c4d2f910a0ab490680aa9a53116496b4d27809e09446fe88a09a4b0f642ef4d2188224a9a31ac7ff0c6933a60fe8ce89a270d843218eca9a170e845ac4cf9887618e24adc4bf12b533d680c80d91fdd33ce127879a99e30cac0c24cef8dba4c841f34ae7907e115c5734ceb9bc20dfa674c7770bb133962318451073d334e2b08678999b1fac68e4cc796fe1332662c56108192df63f781f096f72dec2aa854b16f932d61d09266994b1f140a44b7b881e2dec20648318f9220c24adc85b105e2e0221ec4bf0742256c21e4831a54e11641e9883107ad326e89280d7212d324e85780d7233932460fe8e20990342bc06a90ee9883310406c80d7212531f683d80d7208531ce83d80d92091211e426844487d30fa441e8846887b12fc21e4c71809e22d2635c4bd0ef931a61d192ae98cf01240278f9898a713249334c45809208e49134c41a16603548794c3f9f3203647dd4c3d83fa383261dd077186b)))) (q (q (ReplayFast.packedGroup 6 0xada018c00b004e0d6c0e081c3006202fc01d88ef001204240a581b50b6e110491c40318016009c1ad81c1037600c403580c919fe060c18781810165060e013803119fe01ac00581c10306052c0a8800925a6054a0c1c0c900160d6c0e080b38366042409b81510166054e493821b1251054649780088063002c013835b038206ec0e1931300762a5c09d8a99043633fc54e40278382009c0de81c31526054c0358b13017e00c4005892302a24c8458c4153838606f40e080271526248c01881bb030600342e581e316260cd4142830f0bce0d7458c8b2903e207a40a992ef164a1bf40c69207053e161c65b8c3716423b0476d84bf1c0507c60e081bd004e060c00685cb03862a4c0f18b13050a06ec19a830f06ba2ca42f38b19124600c40fa8153164a1bf466a82a7057a313474681f11c49078e0c1800d037a070401389230062078c0a88b190fda4ca20f1c233030600342e581c3037a07040138a93124600c40dd81e3066200b458a821b02a22c620c1c1bd0382009c491803103060ddc589823d0c4a0cac1988b19162e086c58a87ed266e2c423f6ccd5088118960188027037a07040c18377162608f449181510062009c0de81c103060ddc589823d03862a4c49181bb1632086c58a802d05b20b6c58b8b1103a2054c97781671cc21ef40c6920717ba161c1e04377866a091a11ec1bd0382070c5498029162200ac58d800f000606ec00c8bdd047a0cac1988b1902ce2c5c10d81d1162a37640179255164e2c7c249837716424b1c59183d1078a39721bbc4bf0aba398211ec1c1037a070c549802b16363324903823c8307070c0de81c1004e2a4c1c6828504fe2c4c58a821b1632060c007802b19922f749038b1b047b161c58e83a91641060e01881bd0382009c491815081ff0a0c123402f86f60ddc2fb87f5182e0822016c359173d009e3f68cf7005a00cc01387ed005e08f407f81e9030503fe16e81bd0b0e04a40c680ff066a2f3a1ddc0cf25f212343124183847a00bc0168035004e1fb401883bf09860b740de8183031a0e0419a832b12f22f9c5f58be517be054c5638be91bd2126437c8e1f1db5060e26182dd0b1616040c1812901fe12c41dd8813850a091a1ddc1bd17ce2f845f18be91d6a2f9211ec02d0066009c3f682dd00620cc498585dd025208f414d4263851a189211ec1bb03ce4cd411e835104c500be016802705ba00c4017833102520a6c0e68cd4805f08cc01680350066009c3f684c3006206f40f183bb065600bc5fe8c0317f6086c5f6925517fe0f4455c43bb805a1fb416e818d240e161c09480ff077500be11981e3037a00bc99b8bda805f0cac11981e3037a00bc99b8bd2805f04bc2e3837306d600bc39288cb10260bfa55cc3c51b0a08e472e402f8466078c0de86f91ca607444bb815317b100b63f682dd0062070c0de802f15722af419a8331156e2aec0948ac9001a00b499b8ab4959306f40e188f719a9054e0a980089587171c2e086f9093214fa55ec3590376063490392eb061e163413d8624805f1fb426182dd038606f455e812901fe2b0c55f802f19e12b0e0c68587240e0f646178ac2957b0cd41958ab704362af2561c1bd03862b140c692d90b0e2b0c2588ebc8fdb00c416e800b038606f43f688f719aa04a23f6c03105ba2b243f68181037603242f3830f06b206f400582dd025203fc6368b8915c3086c4bd47ed837a25e43f64ac980620b740e181bd00d623dc3f6cc6d025100c60e181bd00622b843f68c77001602fc04f8ab7049209ec19a8ac898ef2b843f682dd038606f40c28335156e25e409480271bf51fb657081c1038606f45498b1300d61fb2570c031046631dc19892dd030a162c5704c77806207040e181bd18ee002c05f8a9319e333c416e80ff025131de63b818699e3070c0de88f7001131de2c5858718ee0b740e181bd098637cc09480ff077623dc5618ac50012003c0178ebd157d0eee11981bd004e00cc01a81e307762f746788d7f075226240044d7f931a0022678c987001131de0e081c3037a2a4c6788b1904362c5492a81870b162c740c384110b0210225eecd7f047239624bec8d1101a0a623f6c335030900c698f8031004e4cf416e81bd0fda03242f3897d025203fc5c4821b179f25e40044b89930600224bec0310fda032498f8027267a06f45648381066225f412c8bdc92fb00c43f6931f004e0324564838105ba179c0de897d04b208845f84ac985ba06ec0de830f06b204a44bd8dfa92fb4cf498f80310066009c0f187ed019206f4153838104b22f3c4bd897d17da00240e880ff01ef03dc7054ac7896212bc33a8c768fdb06140c3838d0bba033a018d33d263e0b740e181bd156e1fb42618185030e2b141c0838d06560ce419885870b022af45648abb158637cc563821b0d06126437c8ab91db63b4c018825e8fdb070c0de87ed1582162c005933d156e2e245a78381071a2af410d825915711fb60e181bd26861fb455e534586560c129a1d33d00164c7c0de81c3156e086c55c813b156a0b749a183311576078c99b5343882206ec97592dd26831634312533da63e0b740e181bd066a4cf447b818500164cfe6fd8128a63f07040e181bd15264c7c99ec33500d64cd42ee818aa63f070c0de81c115262c4c3f68b1904364c7c58a533b84fe096299bc1d11ca5) (q (ReplayFast.packedGroup 6 0x5e61608d7d02f23a54719855b1d5a0bf41d18e3300a614c41fecde524ae1f0c91942c180a205e474a85e50b96352454d80131d220ff41604a9b80a62a6c74883dd0c4a072c0e3807a9537072c0e38ca68b9705e474a80d700a607140e4800b0222172c27083d912652a4e1c783870ab62a4a54cc55f1c792a5612c864c952700dc2af830492670e8c65948f188460ef21dbc3b70969232e952830891030c240e281c7071e0e1c703486ba5a20c262ed83089087093c9454817872a0e3c1cc83871a66361c1ee92c88fe313c427c8ed68fdb2cfc59d86a716811ed633a85ee8f630ab475447a781e22fe23ced20f1a391e4e29888568e2b03540b046b781e603d458a46a387b20f22325c3a12659157e0e281c7071e0e1c06c855f1c0d18d633b81e08ba306440e289331811171e3098d528977072c0e384ba86e7083c305436b849e1c02177c3a118a5080e10081ff1c9d07761198411038a071c1c783870856171c0ee8405006e179c01b82ef07420e540e581c5071e0e641c387bd06d603646a88d8d040601243bf8dbd1006027c124822a86d700dc1c78387060907762e3838f073210ac1d0823308220e540e581c5070e07743de840f01420dac1b9855b1aa236f41018d8c86e7014c1d083731b4a373c2e6c63503410dce6be82031a910dae09780d90f621e4c1018d5083bb0e3c1cc842b0bc2091c2ed81c5038e0e1c0ee840f03c219c433783070b9907760e581c50ba202841cc838f0856091c0ee85c70bca0e9c30d839503c20dac305860907fa1bac35b83d686d70e1c0c985c70c3618742f283a7072a100c37783d306e60daa2e8c42b07320e3c12381cd00110dae1ca8399042e0dac2e8462588221dca2f3c16106090dae1c3819306d636b46e081ff1a6d0dae0e581c506d517460e581c5038e072462c8b2d17aa2e0c62e8c5b1596311c3b3827905ae15e4192847f06961e742a185990b46315c2028c548b9b057c2b145c78856173420885c68b9b072c0e28399070e217c02a809f08be096a2e3c399071e171c12345cb8396072401e45c7801a072c0e485c18ee21dca220c24f03dd0f9e1ca81c5071e0e641c38d9f1bc638146e88dd5049e0bf40c88bf08777013c0268da486e74b946ab83dd1d8d0dae5f9836b15a6023c55f436b8396071442143678a620bbc01b4263860a00da11ec2e7025107c61fd8401001e0f020f4c28901a5078e17e90d6837706dc1c092dc830b16141cf4183822606d20abc6cb0eb1054e162829682970b8c0944109877a136207bc52b003e17e438a80ba819315a4059c821005321b42a0402780520b74682802681330f141f34031878a111a013c1bd037e009c0148dcb128e0b7499f402f8fe6227c32c402b8ba20dec1b585c10c5e195c44087488053009c0e081bf038606f457b8a9106b600c47498b09005200ac0dc837d0bae16b42db802f01322bec03784088133070401381bf037a2bdc018835b005606cc7498b0900520df40dc85d70b6e00bc0e18a910192026412c8afc813300a40e081bf123e06f457b821b1602055c004402f837e07045838b0f03862a4497c80cf0fe22c34144827f15f618bc3258d930472079c734402b804e00c40df81c1037a2bdc7498b090052247c9864029837e07040e18a910ba2173400c800b005200ac97c8af916062c342fb809915f600bc11c860b1b1d026697c8b0d0bee0a141b38b070fea0f14452881707cd00c60df81c1004e248448f81c3152206f457b80bf01322c1c0188109021a06ac0048b09001a00ac58183d1078a38ec6c28e5d009e08e484c8df4806306fc0e08027037a2bdc1ad82b7037e070401381c3152206f457b809715fa00c457d821b1602247c1c582d905b62bfc57c81d12536055c004800d1ca500c60df81c10386009c54880bf00620e2c0f140718b5a103a018c1bf0382009c0de8af706b60ada013c02706b600c40388109029602ca038c183004e0d6c0e081bb00e20b64198830f19fe03dc1428153004e0d6c038833103760b6418780f7051a0a140188cc9240e4d0207bc0f70306009c19881c1038633fc1ad81bb05b20c3c11e87b503d103de19882d9001a0a6a038c031004e0d6c07b81f100e206140d582b680e307c407b8183004e0d6c0e081c306560ce415b810d035601c447793170012003c3d3858709620dca038c0710306009c0e080970132088400287a70b164c5c20441f180e2060c01881c1038607c41c6832b067204dc1dd81e883e3009c74980f700e2060c018835b038206ec6ed81f1061e054c0078cc9240e161c2c684b104c60dce0e081c3154e2a745528aa3155212646f486f9186e3b6a0a9c15102a609fc11ec27d007503de03881830062009c0e081c3054e0e4c1c582df05b6376c07b8e931846003c66485dd0b0e163406786a281ef06140f881ab01ed07c60a6818481ef376c07b809903e108860a8815382a600220f8d207081103de0e081c311e22a6c54a8a97153a00ec0e88221001a03da0f4ca99152e086c54e4071830600c4013835b03760cd40f187b50376009c1ad803103060cd40f18ddb0382070c1878285154e171c1b9807119920614551858d025e053455482b7153a1be4392810d11962a944358ac283c70e4c123800d0b95060e29a80268303081c67088c081674c640da4031804e0d6c01882dd0206) (ReplayFast.packedGroup 6 0x7140e48b3101de2f5a08dc3950dda0e1c2ed875d1572046c56c8c8319b2313c31885f51dbd046e1ca86ed070e176c3ae81c502362fbc6088c0f0c621a9c774411b872a1bb455c81c901e22ac43f68b2b0bea3b92032cab9038a07240ee806515c5024e55c81c50392046c04941dd957207140e48ae301ea03cc593411b957207140e486b682030e1c1c7830b15720e540e38399039235e46f18d471bbe220408d8b0081cb00940bc83950396071c1c382b7194e039433a81010bde0c240ee8807106907761c78387060a00dc02983a3000220e4002802503ba33f2184cab9038a071c0e48957123e03bc4a34261920a07b447f41dd887610145a4410181ca05e41ca8387056e0e6413081dd04b604020eec1dd1d29098633a85db070e141c3678a930eb507761d18025038e072c6538aef07320e1c1308179071e0c145498db31afa38cc0a1816b07cd03960bc8395070e0adc55c85db0bca0e6418481dd04b603941e18515020236cc2348e330ba210fc74f41dd82f20e541c78399070e13ac5c287c91d31039659c8399070e096c1c78025038e072c65381c91afa36cc74a80fd11960734123879c80ff108c012405780060eda012c05703d6009202bc0250abe1732012c5df004a01fc1c78387060a0f4c2028036804b2ae4719802500fe3a440ee83a10856015c2e0853d03ce0794006828f1a9e37bc38a811b24de1eb4072453d8b82073403f842b00ae361c7198e9103ea1dc429e8ecc8b83015c72f80251c66015c2e045df804a3a443e0807e8b833a4403f842b0822072c0e485c103ea39e43b981fb1cf6353a2e0ce911b0e383471487e48a7b2ae473c8e29055a2df202bc07f1c66009474881dd0f8a015c31285c1102e072c0e48ab9004a3a441d08001107220bc2ef83d9008607d43bf87e50eea4834435853d087601547718dad1bbe050a435ce0d1cdd177e74885df00fd205e00692e28b8301fc0128e910822072c0e48771000a1702312ce91004a18941ee8d488ee317bc33a88ca80af3a4403f842b0822015c40b877280af3a441d0807f08560004417841102f2176c3b88003000a35a417783af1b2e12e402b8af30ce2146c259477180fe3a4420881cb03921dc41d547c580fe3a441d08411000220bc6fc8e9a804b013c01283bb809235ca012c04f00fe3a440ee805110d62de401287c907751896748862500fd024e5fa80ef166d01fe55c807f0126331471c87c51b6e32fc2058eb708760e943cd824f1ce91f16049807f15721f2402a840d197e3ac421d85311cee3ada1fec061152d0b060e581c703920d9c57d805f1521050e55c926f0f8a050a049c3a100fe2ae41c78387198a0b041fe804501260c1401b8531028a05ac6f2409380fe2a4c03f8cc507fa0b0402283a1072a0e3c1cc83871c82000442d80931baa12fc24e40938742011455c87750f3213842788e3d1c360f541eb8e4507b210ec1298d4d0ee6017c04943fd858201fc6628ab9072a0e3c1cc838707fa36943e4840d009232fc71e8531097639021fec07f039607141cc8387197e0ff46de8aa9a50a2d0a1fec3fd15722aa42788e94955703d40f94aa9881a14c4160804710ad0b0603f82c1198a35cc55c8395071e0e641c3804f155235943e48055197e361c21d8c5f1b192aa66628d7307420e541c78399070e34fc42d840d0a62156c6c68b511ad10b0603f82c1157e32fc0028aab00fe331455c92d115512aae1cc83871b660404942825a95432aac55b4367838e072458281cb03922cd402d8aa0828706440a1836702892aae0e581c5038e2aac5b7805b15812aae0e581c5038e018402f8aaa95930e840004ab7839607140e38be316c6017455b4a9b838e072457d805d16692a6654c8ec4828b06440a248819c5a0bf474744bb89e2215a1fec7c91b6501fe03f83fd071e0e1c18380370976173406c84a71d223a947568d7d1c66379426482fd1592339a1fec3fd1102173654d8e9087fb2b2c03fc1eb07fa0e3c1c38307006e014c0e581c71d223ab46be8e3300fe08cc2e643fd871e0e1c183803700a614c47488ead1c660e8417e83fc9597001c9874ac98396071c56e805d17512b0e92e8b5f09723662435c00b158621aa0f5c1c5038e07ac0b04ac78876312a561c1dd16f12afe00882c0957b156c69c4abb8aba34e2351c43b0d452ae60bc8e1295632cfc0788cd89553178426b8395071e0a740e28e331d4a3a4472a8e971bca064425e829318012a9e21d8bf8954705e470484f91c912a7e0fd81d6953b0e8c3bbc77703dd2a6e3de8e9690d7072c0e3800b00f51e760e58e551a9239c4127879c906b38f438acdef02d6361a101c71504063a02358c83511621ac238ac1fb03fe39920bcc179006e07140e3838f070e1c54182479d815208e4566471d90ae36f22e5cab1159e018457844a18f3a49fa0bcc17901aa07ae2ae8561110105e602985310396071c0bc8e97074a07ac6538e9105824ccc2708de5097e1dec24d42c18396071c215807a83d738cc0bc8e970a6207140e48d7d03d63a443de8c3110b62a7c25041eb9afa05e474b85db0bc2158c29882c1046608e472a8015084607ac65b8627051e12e438e87290d123a92160c2c11caa07342118cb710d64cba160cd7d071e0e640e78247039e38cc1ca81c7071e379414d816b170e2534149886b1d49))) (q (ReplayFast.packedGroup 6 0x493a348c9d901c6279a346c27b04b5194e314865b0ca6281c0718a688c7b07f40fd81f903ee157c00385ed0d4225544b9896503a20c7c1e3876302ea253475191c111ae34ec41291a30676093425f8951237209ec12d8caf0cb6187a2f2c55f0bda1a8484043238abe41942f2829314162554346857b0646281409781390c7a27da346c67b0abe280433e80df141224ac1b88cfb05d60de43758d3b0a1641aa191c55f141617b400385830af62814313868d0af6160c2af8955000e0ca431e816125720c062af89fd14160c942b286f106020c8c26689bd11aa15343e8805102f91a3638c89f702ca1be4876463d854617b42c1857b0e220d5c90046258652189a2f2c55f0bda459c46786a08abf109c2af45e196fe02c22e6c007064e4ac22afc5cd0abe189a2efcfc505fa3e622edc1cd262117460448950833f29b4514819f0df2331a2e6c1cd0e660a822e5c039257d17064e580611495163602d805d1389157e93b8733065e233c2f681cd1c4d15360e6861f050e091a29ec007000a24f44a183250e4e23543e8817d025e04e41828150899729f454584cb0fa2235426686f10df20c1c51940c98b2a11b406444eb8de20c1a098c1cd026113562f881cd004e351472681ff1a8112ae16a85f50db912a613c80ba88af0f5c66d84298b52024a1fec16b028900de0888037022d0fb600385ee83e70584195830681f707cc94480fa87d7184446243e78b1a0ce496e43d19e6a0f1e7af82931e1d0eee2d783bd09020e62012c02509650ede241848f15d90e7e45c854b01250096012927c805b00940164399804a3b820c2c02503090e5601292ea871f00948b74387804a4aca1b3c02516890c3e01292c6861700949544309804a1532160c02510650aee0128ce484c700945bd4245804a222a10cc0250851085e012883e8407009412241eb804a13520eec0251c2d072e01292cc8393009490841c7804a2d4a0e2c0250d1905e6012863c82bb00946554143804a32a208dc0250f4903f601284a881cb009465140db804a4ba2049c025073d01fe012830e80cb009421183b907da0fac2e1883f1a720e7c2bf861f0c4e0a1c777405588b233f2029c01503ce4a5430d860a806f0b740964025804a071c0e58ca700fe00dc03280e500aa157c6dd8053157236f4278840d0a621c7202ac0370abe01546c580e51b0e2ae427880530f26103202ac0e5006e00940bc85db039607140e3838f0732157c20685150a620154049824719fa10ec06d811b18562dd402e8ac481b7009494a83d90396072406d811b01fa2a9208dcab909e23a5a07ec1c703922c2402e8b5481b70e8c0298ab901e20f1a049c05500a62ae455080db01161e9c04940db95722a8406d80f10396071c2e540e5878622fc02a40db839607241b383fd0581024e1b3805f153501960e581c507320e1c5544053804a014c69c405580aa3a5401b8025038a071c07280db02be000c0038cfd004a138404980370abe10140e48025039603f42708179072a17841c385ef07820adc26d869100c9039606d803702ba07aa06dcd390049024e1f683d1080a0ef2032c025072a0e6410b8093230e080a02ac037025e015454c8025038e072c6538ae910ad015601281c70396329c3e4885f006e157c42b8e96806f015403280e5004a072c0e3838f070e329c06d8eed1c923b346cd83a3008e48cc3e18dff061600dc17e8e4681b700940e381cb194e046c06d80e502f2176c032851b157207140e381c9106a24844a480f112d1036e06d8065004a071c0e58ca70236361c02392330ffe050c02a80e502f2176c032851b004a17842118d391b86158a0a1c06500aa046c76780db004a0e3c2f087390846189c11981a082372ae406d802509f2013c10c40db804a071c0e58ca71ae6012407280651c7a2a8c10c802480ab015407280651c7a2a8c1d18025038e072c653811b15262efc71f4055804a071c0e58ca7023603940328ab901b62a4c0a18ed71d9a13c45538054828703945498ab9004a071c0e58ca70236050c3f88218828701945498025038e072c653811b15723b142798ec5004a215c2988d3881b700940e381cb194e046c0328ab9038a07740c8814304c6036c38a894881b700940e381cb194e046c0a180db04c72ae401284f904334c0c5fc4143804a071c0e58ca7023603940328ecd0746050a0eecab9004a071c0e58ca7023603940328dbb1b9a0e8c27c800117f210ec0ee8bbd1b7907762ad840e8287366c6e68dff02d6050a08dc04f0775040633b84ae81b7019471e8835028636ea032c0e5004a05e42ed838f070e01940028305006e040406d8d188203072401281cb01fa0e540328015073208641c78387060a00dc002817901ca0aec2ed82030126036e28b84ab0bdd01961c7838700ca098a049c1dd0611019608085db02f203942ad85171c361f241c383950576072401281cb01fa17941cc8d190cd6019406d81cd257e097c049811a81b705e406d800882031f241c380e50bb60e643ac810108ae2a52080c0250bb60e1c07287590f92071c0e58ca702f20e5415d81c901fa2ae41cc825f1b66040412787b115a2321c6be80a91ac107760ee8ab88407080c6ab8d4303fa351a184cab9038a07245d9409387320e541078ab901260c240eec1dd01ea03cc94e430983da080c6a341dd9572) (q (ReplayFast.packedGroup 6 0x415c785905b07c207fc4d24433839a0ffc12584351e6e3ce41ed8432886b073412581ff22220f84219ca450bea290a125c9b1136617cc4d2419f800a00f40e68941126224942fc8f3b003e23ba0c4c283257d04e652f83c5148902be4678625039a157c2f686a1015e44ac219819f0272062421c858e8273157c0e680af086617b43508189086a14f41258a290272152c15f41398272073405784330abe067c2f686a1031210d429e8a6d063e15944b28051025e05f43e888d5049628a429884cd0dee44940ed9054849700142198189033e15f4040855f0a8e073405785ed0d4210d429e813914da19fc5358965037e0c7c3b180510aca0ca430f849f13560b3431e812f0a9e05f418387d106760d4c1bf824b13cd151e05781cd221d10ce09c80af0bda001c25a85490a8e0a8c15f8a350d0628a215fc1cd057d06262af8005033e06242f686a1027202bc0e684330afa377429e8a6d12ca292c2e08763063e19fc0df805d0a9a187c535891107020e2c194849f06ea1bbc51489ab003217c432d82cd0d1a279c19f8269199d10ce0cf84270b1d062605781cd1f4504e631280af0abe17b40038005039a06243508a010272162c2c083c1096a14f209cc55f031228042f686a1015e00140e681390afe10cc6ee85470a7910ce0c4855f000e28042f686a1015e0734219457f8abe001c50085ed0d4202bc0e682a30afe10ce25a858f086614f22bfc0af000a07346ee85490a7904e62af8005031228042f686a1015e07344fb81391bba14f42a38549057f078c15f453d99ba44c48a484c920b10afe0e6912e8273157c4fb8955141602bc2f68007039a28140b2871902721be486f41898abe15ec2c382bf0abe161c4aa85830af60624313450b849e407215fc9f712aa282c2f68007140a059438c8139057d132e1498f8c8603152c20640af815e067e2c58b8a831317b419483230e220d5c18040af919e15fc312855f015e282c0cf85ed039a1a842f28a0109960a0c0c4824707020e2c10884270c3e27f424f86030cb628244fd825b0cfa0ea44ec917504a247920c4c55f140217b43508a0b0baa014410c861f0312127c28544cb8abe02bc50085ed0afe18943508a0b033e18844de84cb093e08e4285c92b1412037c33e85d28997157c057819f24f227ec173812d0066240c23e8019140217b42bf86250d42282c19285650c4226f424f8239046a282405e867d1d661e820cec1cd0652091a057c625015e1ada0c4c2e7000a020403d828300664afa0b6c2830c4102be2bf8625033e157c2f68005039a0a2c0b680af05ce172c95f8211148e00cc2f8860112362a2c34e852b03120a4c0718a6d0b06295403d858883130b4448d831d0aca132c36f88b7252606740c48a550c362752265c91b000a1a04536858314aa01ec02e8f8c815f15fc312816d11d6067c145831d0aca07344a182cf01ba132c95f821100321804545852f015e384432d804f04724194450907e899715fc0b68625128603742af819f0bda0ba4545869d21021a044678a6c82db067c145857f0c4a157c2f681cd02da17c4108838307160ba4173869d0a7a420433f868314d6160c2bd86270a16132a29ec5650526037407189390b0615ec313853d0a1701442a6416d833e0a2c312855f0bda07340b6821105d21a740f4d07d052647020b6c19f051615fc18e86250abe15942f686010c061a7438a8a4502da142c46888d311aa1eec42487d103d2294c2c18a6b0c36038c4e9823902fd07a62ee856508ea105c028805d123207a400c803312820b3c6f3450b82ea133453586f10b0615ec2858a7c82db15fc312819f0bba15942e4851f0a4a14b453a8a6b12820c3c2c182e714fa294c95f8033123205b426686f10a171be42858a3282db01740b688d28e2b1594002867f0e3a14ac2978527126228fc1738583257e28ec019807b1212162602e8fc08aff067c2af856512aa1c542bf89730b1217c4300860312e22574295871c8b13067c38a857f0b12160c2af895512e61ccc14585ed000a0734108821307060ba431389710d3a153433f807b017e09645178951049e459a2c4c9730516157c4aa85650bda07343508965093e05d44b888d105a2149c3dd871d0be2084410982e70032247c07081228aff067c38a8733000e00142bf85890c3202044a6872f04720c8c0b285df12b11cce145855f12aa15940e6838b042217c4300860312e22574295871d0e6e25ca38ec2d1112219fc92147158c4a1ade213861e833f067c312c5890afe1032285c62506450c06182812f06010c8e00392b0833f233c0cf424d88da11120cfc3230abe1594285824d11ce29b44b289ab140207dc0fc81fd03a241f44e586b7033e299c2be861f050e196c83f82511142279c024825b0676228a35bc1bf064a1d8c194863d025e05ec3e888d506fe133419d84ea8c7b4a6c1828a1706a607b44f3424d8a1609342af80070bda179483b84bd20f612d42a48547054642141868a350d0627da2f2c00508660f02285c24d0abe17b4350829314162554500867d01be13042648a09125633ec1bc837105d634ec375850b23390936191855f0bca09344cf894b01c626aa126c55f03ee07e40fe863d049a194e50580e314d909360df855f0aca1d8c192872711a6235c99588250676093434885ed0d424704329825b0d1a) (ReplayFast.packedGroup 6 0xb0c1c583930706006c4828903121e1e9c02887b1121601f4236880b0d26246c30f8419863e15d424787270806234c1d388490831202e48181c10bda1a8448887290c3214a42b78307122e241c3b382770f6f0cf46ba47b1891248123d3c903039a091c3d888fa827b1e7409186e705d20b9409e86930f4a267c4d580e11e1d04f62f686a10f4e134c09e848925851e9e05784d90762102a3cec0d302461b8c3738005039a0ba440583bf0f3a12e434987b70f4e00843e9c01d11f11e9e1e985ed0f723d847ab8f590f4e13bc46d89ad0c2a1f4c28985a70e223d8a405c3d301a6048c37382e910161fc447c87c5803a1f12419c1fd1e8a0f6c7a3481d83fa3c32406cf3917723cda405c1230dce073417487b7934a15943d38f348acb006c010890881a7048c37382e905d6034c2b283d30f3a1edc49887f11249201e2d887108fe31ee43e187a68fdb123430f47b7839a0e2c1c987b70f9b17f412347b785ca0ba4373812301a615941e9879d0f6e267c4fd87c980421e923dbc7b7134a1f0c3e2cf551eae0f6c7ad47c39dd60f7c1f0919a8f73073479a912307be449a3dbc1cd0f4a00844e187b183a22ec23d2c7a50f4f3d0c0fe8f5a8f4b073479a4565815e1244200856501251e760028df08f2704cc8494789933a07444dc40d3815e102c246809300e2034a3b8c9a100422842069c123081612341c1839301a6034417280af0126029412d87710ee716ac1c34771815e17b46ca84370c2e2aba3afc0af0126001c2d9810f0a3248141e947378b4e103a399c937039a0f5c49d840112620f1489146d9934203cc4d643ef93920f144e6432186422864077898e864303c4079898085f742f486283e11e450a564ae8967078a258a0b9c0e101ba2592091c6e30dce19ec0578007000a0ba417282df05d60b0c00c803b00821244049859102461a4c0b9829507f60e9c1d884d30e2a044c5a382fb064229dc4a189b501e6148c0a9812103da1edc4f8935525a6025c0428997068e06a2190c00500760e2c1c9831f07de0c8449a89370aea11b42b5872708322124469456b815e07340288247031a249c030891e87df02bc0e6838b0726296c526857508da1c9c469884908320144123818d139a01844b3432180320b0c1c580f30a46054c09087b919861c9c2ba856b0af2269c527895f03da4b644f080bf25a50bee4968a131442286450a81c10aea11b43b1831f0a460bea14cc09b25a50a560578005008200ec24880930aca225c26c4173815e0014020803b0922024c00c82c313ea24ac4cf8a0b02e60fec14a89d903da0a641eb8a030b6a019c506429993b2282c2f685af0b4e16c432689ff0e22281450686370de6465214ac83125a505ce3b1892b038227d42c88019000e0ec41f784d313fa1c542ba8113140603cc29181210f76054c43a81ed08da11dc4ec89ff1ba6281a0a9d0a3215613bc852413d815e024c1fd856509b1048e05782eb000a0ba4020803b0922024c00c86e30dce19ec2f682e505be0b0c1c583830d42160409e83c1052a02fc969817302a6048c14c89f513b2267c0f6915c8533001401d8019064224b414c89a08643457414b80e120ed0a5e49281ed1251054e028867b0ae61ca4183829701c60c740bf883b0f9a24b44068152852f24ac5dd89f68247001401d867b024627644aa806b137a086c4fb8ae7060d048e002803b00320c84492894b0a520384035812313361ee418d880b052d0c860e68299125a247c49481ed00d6249c0e89053097e445214cc1c10a52038409187b926d6202c14c831b0db21c740f6906485330a640e886d904d20c8438ec9bf00d6255a36cc9b900d62542190c1ed068a33aa0b9c051000a00ec00c81cd142e28044d589391496279c0e0826903da0d140b9896500d6272c0e8831b1ca220720b9c31d01ba15dc0bf8de1252605ca14ac6e705d6001417480410076124416f82e50dc604f41e083fb07264a9c36c413d800e00140578041007612440498581003219ec0e682c307160e4c14a86d9048e481c19083a707de1c7438a8113027a299450b8a01139624e44b280f301ba0744820413d800e044c0e68733027a255c4a6895512ce07442a380f320811cce0e6892b124e24ec2a381d120c2338c82c432190620fea14ac5ed0d42001401d80190cf60b0c1c5838300a201bc03680bf25a6185c3948307052a26ac492899f1336252c18d883a852b1cdc190895112ae25344aa896f123e256413681d10a8e0a52190c573064220ec3994321862e0c8418e8c6e8e6f279c50b8a01139629a449c8965145209b406e81d1052b1d9c0e082948e6724ac493854703a222ea38ec9ab124a04f44a547158b66043c28c46f7834a1e243a346db8ece09dc40c46b78b3e169453c463d8d020b4436d4625839a0a6a0f9c00705460d4c0f946038f124a5a2f2c4850125172616e835d0571170613e82588b1f1c1430f45538aa6057408d865d0c3e1c143224589815e0f541e985af089e024a2c3c007022248ec08b45818bda001c25985a7096915fe0e6909f000a08cc11c807d1f2515962f680070a020f5c2d484b68abf07ec54e454f84721d7a2a5c1cd042602bc002803305ce08440498283090201f22a3c0e301c2247a20fc005083e102c243807a893f17b40e682a105c6364221cc4890916181a21ac1cd20a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27d4235812301a6001c1c983830922123c4818a0704ea1ec412d87a90c8a17c437486bb0226280c07984608f63240c4ff89d9014607b40468efe8f530e4c1c192d304b602143148bca8f0f001401d849100811d7e330860a87e3048c0e683f102791b66494801b11fd11168c6820122310fc617486e30c160ece245840a83971984324412381a602bc00282e905ca0b7c17583930706267c22283b30dd2048c4d486d90bae0fc40e5825b0eba26744db86371eb91b6617481230766034c374844505d62494172899f05be2684057800701261d7c2ff8787022626b436c90b90d5a0c7c4db4787936226a449289a1000e16c42d989b70c8a043c4bb862f01de42d23afc005039a1cde02083d082470ecc17480d305be0bac0918483090a182c37443b3888a0b94174899f05d6034c00281cd05be0ecc09184870ebd0ece17480d3015e001c00282eb07160e0c3c387a90082124404987370e9e16ac2dc8739060e26bc4bb89b51346059c1d94737815e1e1c175800505d21ea4020849101260b7c2f687370d9d1ea622282e505d2267c3d3c0d30f3b07341e8478785d21114172899f01a600140e682eb0ebf00ec1e8452391f2001401d89a9124a2684003810f12ee0284077808b1df1111617482eb124a0704172899f05be2684161838b07260e0c22286e713521d7c35286e50f0e1244244848f11f2269c4d882790ece1e7435d89ad0db2148c3d389a3067a0c4c97947a7860a0c1c387812f0de203244d7479d936223e44d489b70c8a18bc12d899d0146023480e4787924a1b9c00283d3134a007447c848d077a1f0a3afc2e905d6249422286e701a61ba4371860b134a124c3e946e38912102a1f8c6e30be2175c49281c11342001c1c583830c520fc433086490a3626c468a92d3021e1d9c24881ab11f20c1413c92cb13464cac0b746e38be226a42eb846b124a26840038383022626b436c859b21721ab44db875d0c52198432489b11a2a4b4c248808511f24b2c423889a888b0ba4175892505be268405785ed000e024c09186e3088a0f5c08989ad0db242e435689b70b5612dc393d0b109de42ca222c0d30dc61ba417482eb05be048c4d480af0126164449289a1000e0e4c1c185b30b62043c4bb89b701de0d1c22289a50bfe26c4322862f216911164bb89a900320f6400e846f0c1623e43d48085014a06a412d87d90c52214422246e385d60b7c1748123015e024c2c88019124a26841c983830d4a1b94371850d0d7616cc20089b712ee26941a480ef003a23e40688085014a06a412d87db0c52238c94b46e3815e024c2f686cf063f16ac2074123815e024c2f680db178224944d080af000e024c06d85b70b5e1d7c4db40d3815e001c17482df05d61b8c069831f0e4e268449281230dce024c2db85af0ebf043c19089ad0e671ab485c46e7890e120c2cac8f908c700744d2412385d20bac3938925063e034c09186e3015e0b7c2ca809308d6121c23184830a5a26922cac9251342001c2db85af021e0c844d686ad1e51118e39382e911f20b944cf82eb124a034c0e682c307160e4c2428481136209e431182470c3e0144349937d01c226aa230c1cd08c110660e6841908c33d6c78d81fd1e39113e10090a6863f034c09186e30dce0ba416f82eb0706113c18f80af0126036c4a28a2308c210043e48a4888c316dc4cc839307061184231825b01a227cc48e81ed0112006c77f431f8dce048c1c182eb05d21b8c069844f0b2a034c240848708d60bac18f89348b2b034c241848702461b9c2b287a4889f02bc0028925136e036c2da875d090e120c227848111f226941de87c481a71b8c05785ed05d20b941c180d30b22024c39389a90b42166c2ca89b7135a26bc3ac87050d42128c2898d6709b11c9e37381230f4a10660e6813c880728f4248890e827b2ec40fd820122c5034e09186e7039a0ba4175838b0726034c09e892511de24dc239831f126a10644938247086e10c420187a50ad7007c498441985d604f4069893711de11cc18f893505d22494172892b02461b9c2f681d108321a8494f83d30f7224c220cc2e905d604f449282e512560744069893711de11cc18f893505be048c37186e707161a4c49c84190f4a0744057801f1262122404987330b021d7a294d05303fe416a20cc0af039a063448f854700b63e2218fc2eb11de0ba449282e512560b7c49681230dce19ec0578005039a0b0c1c583930706104418f8693127215ac20c892700fa07440c685471f1110660038005039a1864394893f060e054419e83130f4a150c1008bb0863f23bc13a81c3039a0b0c1c5839312861d8c18f85750832249c12380510e4e234c46b878b104a02e41a2808525a624a220cc4111b4104f606981230dce19ec0e682e905ca0b0c1c583930f3a04f44cf89a911f211cc3d3824713360c6c1388787134e017c2948693083114a64cf80af1356063429480e10ade252c6b588cc8f0f02bc2448093080610041d883d7135607242d985b10a5226bc4bb89b70ace1e1a3d3c2e9027a26a406988f908e61e7409186e70f4e1ec44d347a780a20ba447c82e5133e0b7c4d081c102461b9c33d800505860e2c1c1841100fa106434987290c3226ac18389b10a5215bc4d1876704f21eda20cc4110c3e10644da413d827a1e7406981230dce19ec00282e505be) (ReplayFast.packedGroup 6 0x1dc635387468eab1a4c375474b811209ac05d473781de0b24090463d8a4e18f238ec1bd08e6022c38e47338932164c973471d8b460f9235cc2eb0255077e35c883d03bd1c561aa81b88b73040c0dac5b903691b965c88cd48db3160c24480928ad70cac55644a985d61baa1f8c4770ca900c62cd8030863f0704297878c85bf1aec37542bb88fe12a214cc6750a0612da130c4811941048e93a900a823b196c32240e599fa34e407288f081e70e8c99c8e4a81a730e428484550962019e4678092805f0ba416f82eb000e17b40698123005e03cc2eb85a90b6e16d42d78847096e1b3c374806704c224b43b885ff023909862f686cf04c20c8449180f512750986130829900362514399893a85332474399891284c3073414c90a103f607b484f89f30d5a27a208ec0190bda1b3c05781cd072624b45118a19143a0c8400d8905053203446ca89db057618c40a981fb2139019e07980d305be00bc2da85ed0b5e1b3c37480070b5212dc17588470b6e048c057800505d2047401d804107ee0a642ff84d70c8e019c4968a1b144628644ed8a1d142e0c8431884992195019e2f686cf00ce07b414b89f313d20c84399411d823a08261048f42823b24b41908f1e81e700bc05782e905be0bac079892d02fe1dc408e417f8906024a08ec2e505be03cc4fa82eb01a600140e682e90e6d03ce017812301a602bc17482e505d6024c2358487090612143c3860b017e1e744818a0701e617dc4fd40f384ea3d2c3d481ed13b102fe2b2856b11dd00be36c802f02461e940bf802f0db20fc409180d3015e17b400281cd05d20b9416f82eb07160e4c01d86e901261a942c880f30cd618a43aa864d0d9e4b4c04b8503010a02fc123831f023a24dc53189c913161d8418d826f0f010476161811d07e60704077826087e7251449389230ec20d243a5831b04de06f4956411d810a02bc04988470b220734161811d124e074484b411d83820474130c99912f21d841a48260823b02bc1a381a90fae1f6c3dd88e3023a1d2c07084db14dd0c7e49589ff141a25fc1a4874b01de358a079c84707160e4c1c186e50e2a096c067831f125627fc50389d90c6607b485480ef01e625fc2d98a02863f1b9412d81cd07e60c7c38e81ed04a6401238ec0af13da1e244f2862f00de27cc30f874f0e710c7e0e6910f03da1f244f6862f063e27ca1f9d129040f45940fe91be82ff00bc36c83f10246034c057800505d20b9416f82eb07260e0c49689f5142a07040bf8f4300761ba404983f3143a1b9412d89db0c6645920bfc2eb05be24b40e08a1505ca27d401786d907e2048c06980af000a073417482c307160e4c1c1820700761ba404983f3143a1b9412d89db02fe07f438a8633243d1c561c983830dca096c2f687b7014a16e436746e58eaa19121f9c6a5142a0734161838b072619ac31487550c9a288c96980970ec202fc4c08247069e26fc130c74b063609bc956420785be0b944fa86d90f4d00be36c83f101a602bc00281cd05d20b9416f82eb0dca024c4238207005e17fc020820907a227d2104c7b11e3d00be1f8826105d60b7c17282e902461b6410380af012617c4161838b07260e0c41a825b052e1f240bf81ed13da09dc23883f3005e08221f9c1ed13b207343e6878882ff07344fa8a1d13b609dc0b188a5114e1f44670820903a226fc123806f00a21c74509831d01ba15dc0bf42078be21b64091800505d20b7c17582c307260e0c1f98a151e8601042ff8a1d04ee11c410387f3113e195c0b1862904b6276a1f9c3f1015e024c37286d90246034c003800505d20b7c175839307063d0c02083f707e617fc41d871509be160242bc9e514ba18c4531483b815e024c41d80af012617b4003840f0b562acc0334221800e00141104067815e135c835893914de279c0338a64908f001c08785b30225098636c800505d20bac01d8f4307e202bc049826100e202823d8c2ad1ec1098609182df25a6098416f812325a61f2417582e9000a00ec36c80d305ca1ec44ed808d1e011ec60e683d10f611f2650a81ed13c90a5e14b892c8db30fc409180d3015e0ba416f82eb0032024c3e48857125a24dc477801f1262211c2ff893f10be4b4c14b86d890bf0e4c1c180a30142096c2dc86448db34b4c32486d90c660234807485787e202bc04987c90032048c069800705be0bac00d8565120a243c42386e50bfe245c42b85b10b661edc322891d021e23dc969862f01de1b640f690a890af006c48285ed000e0f5c089891301e642e4356891d0b5616e425b80a102a64b4c0f686d8908f1ba4200883f8a1a0f5a3e4c39307e2006406887c900e2193c1c98383014a20ee12d8835863e19123e4c123039a1f2409e480b91c61f6c04347c987260fc400c80d105d60e0c3e4893f00e2202c05247c98dca0e4c1f8801901a2048c17482df05d600843e485ff0ee220d407980ef148216cc4c3483587a617b40038835014a277c2d981b10b5a07b452084b702a520d61c983831017196c12d47d38c7e096a3e4c5ed000e073450e87b707ae044c53980f321721ab454385ab096e054c0fd90968f8b4d5c0d447b787260e0c2d885b30c8a096c05243f187e21edc3dcc48d08151ede17582e505d21e1c3d387b705be27d4091839307061ec412d875f0f491ede17582e505d21e1c3d3892b05be)) (q (ReplayFast.packedGroup 6 0x2036419880c95a309dc32c4acf8c6602347ed4acd8e3216ac3894447878a111a55ac1bd03862ad2565c351057120762cd8cc30a1d19b605f84608a5320743368528908f022481a466f8cde31441978846953b063c270832101ea24b2502c97512a20de44b1466b850e19aa500c5a51ac61d12287c1c30a3e143a472c57d11b3169c049487589e60ab450c4145809e0512420c48b0b56024a410c371022e16b4049466f95ce1ca4310848b0cde1a6c62882e5104215f404985ab0e260c9c42048478cde1ca434d82e510832b5c14d482185ca19bc54e8c3706ae0c9c03f81310bdd1fce2ad84068c7711540bf83d48463184411882530c761ff23c4c675096d1a263448e15191a4bb2121c3a107b631a45d585ea802300440e6824300111dce2fb8c1a8e6b09f41ac825a80a7082c1fb80528b8f01342ec920f0b8d0e461c8920f0d9913b62768cbe8d2b02845cb80a28cdb07ec100906c8adb08040f4452391be219427e4115822a044c06a81b6882715bc209450f88fa208227dc3c5011640c217dc3c505f513ae46c8724882711d420944798d06038c2b6446583861e321f9c6930b0a135a05ac66d039a02d4199c3330d290dfe50689ff12fe27641bcc34b10e902d633680b5069b02bc3b98092816b19b405a85ed159a0d343678119005e02bc00386ef01260de456782a486f317b405780930d9e19ac39a835908b619321a6c0af0126169c1b342b581ba037c50042678232165429140b58cda2b34057826706f20dc4049850f0169099e3368acd039a00bc10286191256249c49281d104ce0a04146834d000a00ec49280af0bda073436782971e66024c05f850d0801099e336892b039a00bc1028925059a2b343528619015e17b43358629056a099c367892d012616bc2d983f3126d099e4a286a50d7e099c2ce893a856b19b40178acd056a0d3635f80b50ddd0ad60578847012508161458210816b17b456686cf0d4a186401780af0d26024c2c8826701da0ad439a828d050202d44818a031402283449589d90a3a14d41a6897f257a21d43eb89ff10ca16a427d8499140902d639a828105160a3413280ed015e024c2c88619039a02d44eb89b713e624744a2831b03a20b340e18535013e26641a592bd01124d546d48818816b1d8439a828b051a0e3413280ed015e024c2c882a70c32001405a8789137227a44ce89e711fe24a418d851d059a070c29a812d12f6006401f834f07b20dfc232847910821fcc0d484fd040a022c63140b58ec21cd4146838d04ca03b405780930b2218641a68ad10a6a04b400c8027016a0b3423c84eb0636074456588250fe623941028251252d13ae4bc92bd11f511e6166876126aa1f6c97e88e312d21d1c27589c0816b0a2c146838d04ca266c56988f912ee1f64044878b017602d423c805100b6269c903894a8e6b1cd403f4ad3851a0a2c47c92bd12ed2b4600380af01262b3e08880718b6e01c2133c02f039a0dc415b82a512562514493833b06b20d6c33582110ec20c6c49489230c52249413381bd252e0b349564acd805e1bb21f0cacd101a0f841ee913e959b3cdc89981ff2221074e63a81d2903b3c5440e8f0a95971d841a68464958b1d847214ac18a4a14b459742eb85d61bb255fc56f0a4a21dc424841495730f6c79046e98d1611147a6468b83f607f47b6466d8d164a9434585ef0cda1ba41c586ee956f41ec84084bd20ed1ba630b819508191a2e2f7868b0dd12ac63b0834318f24bf234ac2e50d2a0a722f0c34f0e8d05f62f0817c885f102c2aa817e873307242d38013085e0e62557c5b11539140e2818aed155b122c0494aa98836024a553c3db1d152a961ed89a4954716a42d680a495430e949984a9d8cde434a54dc3a517452a661d185ea952f11246b34a958b8607ac2268cfc9527140426780928d1313041498688952301ec707807c94fb120c24880a094db1134205405789a619c41dc8057077d299e2c1809291a3121c4684a5595da1934140813694770f6c7254a0b891a188a4fbc3a307b632ca1fec04907f927562d689d50ac602742be840a8f9b09ec3e649d58b5a4a0a4e5c4b30af70f5c66d85a90af6024a4bec6110bd51a3e189868f12e7205417f496984de0c6c1bf49598b522526240809282eb1a0c0ba80e312f91dee3bd849c926b0e041c6825884630134118492180060392475c5450125239e0b381610656481a46bc43f18c9234604d8ade8d9b094436648cd85b20ae41c0829c9197108c94248c5805e0acc365471582c21c540b248bf871a0e4c14e476fa50220b45af8c9507551a1e3b7868691770e3c25a48b9818a028245bc55b096906d61b181b48ee316743b848a3820606e244bc28b05b601fa3b5c74d0c8d1716044834b0b7617143b5489188fa1d2a445c035025500c6237803091031a043d441818bea060425547f58fea007c2fb8c1890eb169404786371ad91f160b1808f06961f12238c4711d71111e238863302c64a34223486b8b2e0d2435487471a3e1b720bec579064a05f22d1c3470b4606a212fc381071a097a42fc6711bad20ee1b08758906b187c64e86228f9336ac25847b788fa14b400e82cf01ba4df215dd2cb106e0aea174c2e900fd11de3b0863108ee4b6a3d8c5ff0dd91ea616886de8f4f1a4c377479d891a121c20544138752104a3c0c341034d) (q (ReplayFast.packedGroup 6 0x24c071c44b089a097203ac6b70056073495d8175066600bc2f686cf0d4a02bc00380050de204ec1c0831106720cb415b871b01da16a40bf809312b211ac7508109051a28dc506897514de0d04099857301c601d209dc6b702ea4aec01785ed0d9e1a9400386f10276068c3858351060a0adc03f812f02c203b413286f7150227cc4db834b112e0a240d28a87123a1f543ec808908fe21b43c580b90a8201442b38ced14dd068e09d92bb02ea00ac35b81bd005e1a9405785ed000e00140e686f10e3616a40bf809312b211ac2428487077a3a841f981a3085e17c43118283048e06240288019088e178446e88e1108a1e2c995846f0522279c3a5891088df294444789e0888f2a1c5248a5714de1d9c55f442fa57605d40178446851b1bdc1468a2902662592146c28d0e2e14745778a40851b15cc2b7895e83471adc0de89a3136e26b44ce89a5135626c44d383410a3e15bc23b413b80564aec01785ed0d9e02bc09d80ed056e0d4438d85a90bca00ac95d80af0bda1b3c017813b01da0adc1a8871b0b5205fc0fa846f02e904ee01592bb02ea10bc09d809f090e02140e68333005e17b436786a5015e1bc414681a3085231320d1c6b7037a0d44182807f025e0a1437b81a3141a27cc54389d70fb60b341a5876712d10a36243828d00fe024c1a885a9189910be3b584850cb602d2112ca6f0d26136a09dd2bb02ea00ac09d81f5005e02bc112840d085e11be30584478dde1e9c337437f800a0ef452b8a4914de0c9e1d48adc844b1adc0de802b039a4aec0ba83330bda1b3c35286f1080a1c6c1a88305025e1bdc50689f3150e0b341a58767034a1f6c4b481718c3a275a09dc485016a17fc1ea861715b100ae20781cd257605d419985ed0d9e1a9400380050de21c2c015833b070a0d6432680a502762e244c78999131625fc4bd859d0e8e18dc470932b02e225dc1348ab11b8a093c7424171805e073410885f10c02058c4c9413b8c9a00bc0e686b702764afc10880190be218143008857044a178446f88e1107a4cac19389e5147a297423d8170864f0c9c4f489df0a3e11bc04c42258d6e29e453189f314922a1c047844682771adc0de864d039a0ccc09d88ed146e298c50689b713e609a4047822525fa4d543c0812f02660de61f38974844b07346d48daf1b8e074411288a0827706f43b085e1255604ec19389d9133a135413b826f13da18644dc4327811e18dc80e413b944e27fc4d489e504d24bf2015c1750e16073495d8333005e17b436786a50de20adc0768327005606f435b813b08e61d841a785e111c64aac3ed81a9010a295412e8a0506fe0ce403f826509aa0de451392fd135113564ee92fd133911ce51b8a0d12ea26dc1a0831306720b3426a8619072a11ca26aca63037a2bb454386db26aa06a4042808f04ba27ca09dc02b02ea4aec01786f1027628dc4ba833900fe0a0c13e847393ae086c4f9413b8d6e17b4367802f056e03b435286f7069e178409788e30fb606a4042813b07ce2812015c1cd257605d4199802f0bda1b3c3528007000a1bc45c4898f1332251c4c5897f0686167419c874700fe4aac0158977050609f45708978805709943b0834325fa070c26a802b11ee0a344c94327800e17b436792bb005e0adc08880ed02ea1c2c35280050de20c9c27585230b3a13f423986a50de20d3c2f0813311c6289c3ed8379035227740428a5504b913f637886a501da148c2ce8327000e044495d85ed0d9e001437b847397120d0c3a388e10f16262c67d9279003200d44bb88f7014211cc13a8a5504ba02ec046897a89d705d44cc870b146e04cc1a086f1062e17b436792bb005e0adc0768a790b3e06944b987d4864f0c9c53c8999146e298c524859f068204cc1e2851f034a13f443287d6864f16ec2918327144a13ac4c34523931e28ac275c1330ded0c9e00380050a3e0c9c5c4898b06860f142918746864f147c37b85e10266237c5138865078a13f20bad2bb005e17b436786a5015e1bc4389871106a20adc076854d12b20f5c0ba8155064e16ec2df84eb148e29dc4cb8a610a3e0f1429185e08b7f251c4b385bb052a25742f0851f0a4505560aa93448b7716ec2df44eb82ea02bc2f6871125761b3c38983510a9a25641eb86a50de215e419384eb0b7f16fc2ce85a115f62902275d2bb0bda1c4c38886cf06a200bc15b854d015e25641eb83270af20c940df81750ec203b435286f10ab213ac2f04559931e262c40f8986864f00bc2f684890236156418291fb064e218c37783fb07621a82431c5ff0c4105d605785ed0e224aec00386cf005e1c4c1a882b7022215344ac83d701da1a9453c8999151e298c2cf81bd0ec6218c18291fb071a0c44193832b13ae28344ba8579103e292424485cb02ba26dc16681d102ea29bc1d884d71a620fea40fc51f078a11bc40f48638ec602bc4ac8a630ab2055408d809312ea292423585790a3e0f1440fc863103d1bde35b834f0ded215e42b8397872e18dc3198a8695f7296c4c58a630a3e1c5a2a6d2bb005e17b438986cf06a215343134af991fe022c4f24af7839a2dda578c3f919f52bbe292851f14c92ba622980928a9b0ca4101854c958b09bc5624ae3922e17cc48c4adf8ece1d945414add839a0f8456e820103f645c256ec1cd101a3d9256ccb4708d12b4e1b083530e25) (ReplayFast.packedGroup 6 0x21e01d802b026a1d4415b8a190e9a263c0438a2b0682073484b90a1216a09444f4825b0d1a09f413f8281139a26b44898a73046e0b1c0fe8542826b021c0a58a7500560c543828135145629dc18c8763023e0af450c803b131e0d040de81cd2172425c85090b1055206a4097813312ce0c5c16b93551032099411a81f7139a26b443e82110c02187a18bc085049e27a41b08ebb04b209fc52d808b12250b5e02782bd1432263c2d18bf8835315848494135857a06a2077c0ef0269052e15e8a19010e00ac18b814b0e0a0b5a0a5c6d1057a28642f68a770296280c34e867f085d052e4c782bd143203bc0a5893a862f00ec0438a2b131e00ac00383150e0a0c5c2ed815f0f26259a18bca770da217b422b8a02862b0af416b8a188077263c0438a2b068206f40158005039a0e0c1c9838b058600bc53a84471276119450182d905c20c844d6846f08860c5c18a831912ce273453b824700d6186401d8609083111be134827713d21f4c53944438a5e1d940e688250886230400c84190be20a8433d86de88cb111c49d802f14ea1d941c98383131e021c515834100560c4c23282bd05b61a943a689ad04b627a413487230be217d42fc8a731dde2902232c28f088e24ec0178a75010e00ac2f68a1906421b2c16b870514ee115e34e9260888f00bc53a8087005617b416e82e314321b2c50182d70e0a29dc34e867f216e10be8b382ad23990b5e515898f000e29c40b3813f21f6424c15690e083530c8409ac3711275021e015870f015e0e1a03ac9f30d4e27ba01bca370d4e28ca016c02f0dd500ae043802b000e073409a807509de06a408b811105ba2b2c01682d7119a00dc89291b920f60a4c50686a7141100de003802b010e04d403a81a9022e0b5c08882dd0bda2b2c38d815d0bda001c0028ab3006e0fd41f9c42d07790b5e0158087026a01d40d480070222045c16e8acb0bda4a1a016c5ed005a1c4a0d4c4ef09f2001c75090b280eb04d40438075005617b416b82bd03520de41a1802f023e434c37543798d4e1aac5114343951a1ab450f41a9857a42c40d48a9d14461a9c1b88a1e85af04d4043802b0bda001c2c3811702220b7456587130e36047c16b89f30d4e00b44f742d7a2be094412791ad0686405a0d4d0b1055a457a09ac07514f2021c01580af0bda001c0e681350b0e045c08889e905ba2b2c15c87130e3628ac1c083850aaa024c10d89cd0c32091c3238a730bfa18c4226850b22c904d653c82bd14321aa453a802f0dd604d453c86a914ea001c75088e90bda03bc859866f09721a4c38885310ac2126c4119092826b04a449d408780ea00ac00381a9022e42e409a80f505ae46c4043804f03220de48104395892619121bcc0af17f210ec207840b01421554112c48d0125021e0d4802b000e045c85c832100ea04d407a893b0d6e1bc453c85e111c61f6c043808522d2093c4f492d3025104d601580070352045c85c8a19026a43ec76491bb09e20b5c8d84135805601d40d48007022e42e411286f11446286409782ff12ae04d450d870b023e28848d8857909e2139c38b91bb08d6057217fc0af169d089650c85ed0e261c6c507811f236213c48dd8ec921f604cc1f38956835300ac8b480750bda001c37882bd01da161c08882dd15960ae4389833b05fe04bc11281330b0e03b48b486b706f2178447187db0352093c1f3895085ff001c15e811105ba0ae41c0833b159603b435b86f7034a28dc3ea8625102a283418982fe8687117c32642eb8cde4242112ca3713ba09441278a0082eb089408b40758056266403a898f057a2604356800721720b5c8d884f11d4205d216bc0af19b60f5c148c4550125047e057845680eb01d44c68999131e00ac2f68007000a161c08b811112f60b74565871317121d544ca86a722d2094410d91c912f2186432340759332263c01585ed000e12e4259811f00ea1c6c4c8849902ea0af4112cd11159505d64c789810d5a46ea08fc999131e00ac2f68713132e047c0178acb13021ab40ba867b0d062bdc4bf4175897217b40e691cd255e1a8208fc9970972263c2f6869b132a19f435391cc80eb001c2f684b90966263c28e899900560014378870b17120d0c03a89950d4e1dc446f92b50f7618f44bf81750222248c15e83210a720b5c86684c1023d05d625c849e80eb2664003898f005605d43568075130105d600385ed097212cc4c7802b02ea045c85c91bb064213c449191b105d6218435c4175800e00ac03ac2bd022200b639484a8805717b400380050de21a9436792bb005e05d4015802d131e26642ce876100ea263428e82250e162e241a1874711c616a405789590126262423584870ade119447b42258a3a26642ce85ed0de21c6c4c8832d06a20c142b38499056e04bc29f80ed24e621ba03ac02b02ea4aec05780070d2601d43c484da80eb1a4c05780050b5225640bf8093077a2bd2016c02b015e01d40d186a50bda1b3c95d802f02ea00ac03a800706b20adc016829101da02bc378871b0f120cb4182812f0dee0892016c359056e03b405785ed0de211ac04985a90e360cb4182802d072a04bc37b8a8708fe2472148c5ed0d9e4aec017807506b20adc07681bd02ea1a9437882910e360cb41828395025e1bdc53c8a81150e14742b387670e650a4603a802b051b02bc0d1c5a90277)))) (q (q (ReplayFast.packedGroup 6 0x6a6133892482c700bc0e6826a826b124c0178005039a03c42528204810f00ac06686bd0e9a1d44017811b069a336c01d81cd03361ae400c8087035204d401c803302c609ae300820482c7058c4bd898711ee264c135898b0c660f14046902e84d709ac2358007000a1bc4240898918721c143878997171215d418c872511a61e2c99580bb04a60fc20b1c46b037a167c07a89db143a284448287670a3e0224448879f0f16213443b8163142a12045098c390aea1c1451041638c6600c209ac1a9003211ac002847b01e204d407a89db143a080401f8a11090e147c2fb8a1501324c6c0b1426983fa400209ac98112f607b409a820189061b8a09ac993130e182c2fb8317201903c60028493091e00fa066c11b069a336c01d802b0bda11dc23280cd0ea21d34365825d056e0b6c16e82d702961e1c10080f112ee04d42428493091e262c05f88f7130e0f140468f0484031e1c16b8005124a04d4242848b0926123c49b83bd017e067c49883c510663da2066c46508ee046c223834d19b600ec01582bd03360334173812b003200e4019820101ea28444828269090a13ec50a42699422287c0e68607143a08442f9827d231e40dc12789da8403115c4c08995130e0b2c1008607132617cc8e1420188d607342428205131617c41e28cee819b0af416b847b040200640668981132a0b2c290846f12f607b41348181231e264c2fc848f130d11be12e863f13260d2e2fa91c2819b006416b80f5143e148423780cd13b60d8412e82591d7618a431f827f142a287448285f501160aea066c2d50032175c002824904d20d2c18880cd0eba0e149518a1d0bea06041279036819b00143a9807f0cc603343248483007d0d2e134834b05aa1d940de846b0f0620943c588c10e9612ac4828493143911be0de85d7039a0e0c1c9838b05c64b4c3ae89f508de276a100c2bd08f60b5c2eb81cd02560e0c1c9838b05c64b4c3ae8201037a03d44ed8a1f13ea11be1a5846f137e074488e824f200511be23585ed0bc610c432e861f143a1c1c3608313141d08060e6898112f61e940f6911d0402463a232c11b069a175c01581cd08c20d8423784530c7e0284246846488f7268407a897688ef046c223834d0bae00ac0e6847714fa11841b0846f09ca114c31f80a10c0e031486784190426092a23bc11b088e0d3401581cd08ee0d8412e825909ca190c13e827f213e42ac7f482d7219e07f44bb89a9011623e223bc11b088e42e408d834d005617b43a8874d0d960adc16d82dd05ae1e1c20c80ef133911ce855824f1fd111be2f6875d04b60a943654461813e121c052411b869a046c61c44578a42147c522411b8056001c08b835d02220b7415c86bd0e9a03b4223834d00761c1422b82b108e611bc2eb846b02361204245848d07c2118456f8477095206f424f847b14d6126c52f44a9931a23dc2b881c30ab111ee0de849f08f629a424d8a5c893f28fc4ef8a3d121215c41a5871c88f706f42f9847b13ce279424dc571103d11ee0de834b0f8a2964487857101120f9223bc9971516291c5308a8513e217cc3e24473889e102a237c5210a3a29aa230c59f0b36262a158c0af000a1364158841b0815115e0038ea0888f00ac00386a5088e045c2e48110888f001c7508446889f1204242861e888f1a9415e834d19b600ec01581cd02a6110c4c08447089e13bc22b8a1508c20284052848d09261196061883488c33f8c127808b13b624141b0933a88af0af475d848713b6027c1278fe2889f054c15e90c3089e28441e28a151d76121c4ed809f049e3f92227c98114fa1244241844f1fc9111e1a68cdb088e00ea227c90501162852223c87509f246a2222c3dd1349054e0a9844522fe13c48c4444589e613e48bd4443855a1c9a217c2511fcd0d361a6802a87c3096c12e827f01410aa600281cd1c39066e54e8321124504d60e681350dd2066c23081fb089d066e0a58251055203c44ca819b13250aa64a0893f033717d48b1414b92f603c44944135839a04d40cd80f1132a25ec0a58992833707344a0893f1252052e2fa914d04a2445a09ac1cd08c242540ff909a810717b434f8005077e0734041853d07c228fa041c1cd0bda1a7c00283bf0fe227ec2b683d0807700ac05780070076045c088835d05ba0ae43a780930056001c01d811706ba044416e82b90e9a04d44c7835d05721a9435e8a75029627a41a5846b0eca06f40e6808300fe083c18889ad05aa11bc3c188250f16230416b842f14e60aa40cd844314fa2902217d3011dde244c520801f0e950b5e306848f0c11020e4f4808305ae26b421784430cd21822221c1cd062a093c1298444862b073418a81ff04023fe2217c0c7013d0c5e127825323190c560e68fff03f6403216bc38d039a225c14182130872188a041c38d13d2336c153898f039a0b5c0fa88970512084c489809f0c0e02241ec8eff01063c1216bc9e90cce0aa64d68a7514e618242fa8f6d046b09447a5414b88d60a9c124825d0e6a096c13f8281010a29f405089ad04ca244c5398a4108760b5407b852b003e2e6c0c041358056001c01d811706ba044416e82b90e9a021c4f481a901df03bc933900481df093c1299164810f052c12d403b931e00ac2f6803b026a1d4415b8a190d9603bc04341a9818a027a0a5c0cd000a097413e8a7d007d) (q (ReplayFast.packedGroup 6 0x336058802b0bae388431480cd042a29ca066c0b100560d8c2eb8e21012e00cc1c583930c5217b429080cd01ee05dc2f18219042a29420bbc9d1138a4b2c24485f3138503de3148271042a00bc2358005039a294424084890872192452e8a4325a60f1404280f7136205661738139807a084a066c0b1006600bc56f802b0bae38841c583930c52033420882150237163c53d40cd8822070c23585930ad221dc4248e190ad211ac2f6821513a2178c0288416816300cc0178adf00560d8c2eb8e21012e0e2c1c9862908d617b448989171232148405888fb0bc6086430f890b0e0a24542c98569019a22941f8860f0ca20dec47f85f325a63aec2018085062d0336017891915be11ac18f88ef05ba0b9c16b834b11f102c648b862908d608cc13986230caa1204244889b0c92243c484884d25a6021401840978926025a047c729006600bc2eb802b06c617b4003869d0d360b6417181831d920ac201dc1530832046c0bb40338bae00ac710862906c6001c37882b90066198404b81410cf600ec9328183010a114c0d4807f011e1cb410285f108d60734244860b041e0064058887d0c4102c60668139122e23cc48d890f12121d9c0df85790162166c28f815882730aec4b78a8514ba290c2bc80b10ec6207201dc5d70056388401983630cc2025c09c8481091210e4324860b04fa09640d5803a8273175c0158e21006605041b186610272072c03f872d0c3d072e13d82830396120c3af420595e2125209cc5d70056388409c8032828319843758d150c12023c241827d0c9104e63308622812f121c16880970c91026619e868e806700ac1b182b9000e00140e6809906fa044c0198493091e0814064c03f025900ce003802b06c60ae404c837d02264994764812f0dda175c7108cdb08d61bc456f803305a204e450e8a83122e0b2c35585210386050475d82590326297413e89d10b3626c413f8a430912294406486c514f6053c4b7427f8a420f1400f85f919dd05063768a830c9227b42418a43028226c40f685f9231d05062408a51000a120c1de8a830bae02bc2f681cd0422152c141813102121cac4e88a0714d2017c3408fc082730b4437682b90c5207340a08a1f123204e432489ef0902120c3118a4504fe26cc141821084ff09e40f682c704fd04e648c80051d7609640c9827d1366188c2448a45027200fc2fb801f1ed10b46243933b0c91050637681cd028217d4168824b04220a0c13e83198c920bee240862285a3120c2448649053b064c31141418dda2b7c15c862908d600140e68141120a070c965889f26564ad414e86490902120c1de8a1314220bec16882d513ea2684098821085f7148405786df0dba19ec26b8a170ade0ea443b84f523a90a7629081cd04b224d40c9827d137e268416a84ab0dbe19ec14e89f503a24514277913e8283148416586ab206e463c36e824f117a4cac965865711fe099412c403395be001c015837d022618a40e68a1914ea29cc1658141135a084c1088283007200cc132827d139a04c4520891313d2280c2f981c325960d1418d928e82830b2c539862908d617d413b8657028219244f48483090e07b4520891304ff007c3b94141913a330c453802b24ca0d8c12c819304fe273448982fb14560cf40a042fb80561bc4383814d14ee13344b340998dda00ac1b182b90bae38843148cdb039a021422981a9042201fc1888257258a025c04c8a75135a29cc48985f506e102660e6809905f62a0c48c831906e304f415d434da656085218cc5f70dc6291217dc34b0632285417d8a5c8697241448b86ab06950c66235840b09120c645088a4305f71aac17d431984ea0f1407b42fb839a17d48c7914f03f60aea04ccadf08d61bc44d089b3135226c447c85210d56166c0e182fb0912269c04c89b5062e1c144d74317849a15a468d42fb934a092c1e291f484af114c05184930c9106a62298257018e028a0bbc1cd225a07f48e1411b81da073443a84f9088644f48f881fd13410336539891314ee4b2c4b3889d198602c2047c661039a182430383f9041d021e244861e807700140e6860b041e0dc401e402b805600ec1a68cdb088e046c066802f010e0af4376808f06e2066a07ac9db01ea25ea047d0c9011e11847f4847312f605dc242849315f105de85581cd213e05dc21d84810906121c71b857f0c161f8466841778c92279421f90d0811f175c1b08ebb0eba023c371875e811f073413e820f11720962043c0cd005e046c1a68cdb007600ac3a8874d0d7a021c13381a902ee023a164c27d04b505de240858f187102662ba876702b21c92047c3e108c2023c4c589e514ba1d9c1368099121e02242178fde813328544f28345037a073405382890806083c03f851f003200cc18889370e6e0b240bb408f87c2118423581cd05f6022c2488289041e084403f8019006617c41888317011e276c4ef89290a3e02642638736862f26044bd899312460d14136863303820b24948408b811625ec04688f685f73f8c7ef8fe7078a0944100c6e313bd022e047808b11fd06a608d80cd069a00ec66d802b0d7a021c13381a906e21e1a0d4c0050d7206a4248848d090e182c1de8419134a0bec4d441a9840206a2135c1cd215242740fd8f2683530014305866d124a23e44d281a9003a12047928f23077a2ae2133c4850765) (ReplayFast.packedGroup 6 0x2d8200dc5ed00621b1c2eb802b000e00140e6801b010e044c09c803d07f2120c322803b024206e41c18385042104e62eb81cd0426181c2418645007604840dc8383070a083a063c37914f21aa450c408786b6388a01dc35f059100ce6458742803700c437887870066120c043801b136e23e44d889ad13521674353862f0e860d34470401b80621e1c0198483010e18242f686c7039a00ec5438a73122e24fc353801b02ee3cfc0fe8f50807700c43c380330906021c32283d90c1217b436385f5027205dc4a2803b018e24da0bbc01b1eb504e648e891308061a9c063c62f2405021e3228609151a2a0c48c89411366297c00d862f030100ce3c380310066021c05dc097150617dc52240978bea17e4521408780621e1c01980bf0c123d6a01dc93b128a1a9c4a040338c1217b436389b7136623e44d6892504962694353801d1edd00c601580af06c600c4352874d0076021c35e8033043606d493285b901da025c09c80bb0876031c0bb4181839a3cf43458f4c8273073439a812109220a249a64121800a073405184830c0e04e205dc181010a11ac3048787018e048405180bb136623e44d886e704f24b02090c0af02d902ee042846b0146120c2b280bb1232245c4848ae304ee048460640c7839a030c063837714150486042846b0146120c2b280bb121223fc571823481770b4c13a80bb25821e8c53a87bb08ae04820c0c005039a24ec4a0893f126e14842418487013a181c01e88ef1252084c13c8925033e02fc16a86e904a2060212bc48100fa063210dc0330056053c61c40338062021c35e803b006610e416b860707f20b6c0c48622837f001c10d4033837e00ec018874d00560d8c00380050066095c346842d0c3e0ef4382870709060594051926484af00cc01d842d0c45086e382870702c908164a689bd01ba249a019c1bf0062021c01d874d00560d8c66d81cd040a120c24483ff00660adc0818787042b08441418622811f046c047894c840b00c404386bd007600ac2f68007039a08147648da7036a1c1404b82150d3a335c31042158bda001c5594205837e00c404386bd0056336c05781cd040a135c1508005039a14d401e8213010623e44d2899f124a00741e842058062021c35e85ed0e5600c404386bd039a0b6414d80af0bda1cb463041bf837e1c1401d87ec837f00ec246861f000e00c401583630e0e05940da9265012e031c398807e823706fc02d811a837f23cc02f895e810f021c3828c38830726c44d089a3133e1d9c0b74135800a0f044858909064e2442043c0310e9a00ac1b1808701ee499409a80af0306030c0c34183815e00140bd807d030d05ee057848102ef028c0b6d2fb04b504d601580f7015e36c207bc5ed029e03da08dc90b011f163403088fa810f00ec043844f011d045610d80b191f60074493408f80761fb4015836300621d3401d80b101464994097802b06c600c43a6803b0162028c9328ec90bda1b2c017846b015e00140e686f1011e006401f811b00fe084418885f10dc20a8426d811511e6258c4b78951011a18cc15d411581460454542891b14c227c43298ace822b1d8c266857911a62354661932b0fa205ec348888f14e6245c52e81151485046e002816d007d04562cd850e81631a34310408f8bda00c4365802f00560d8c2eb80a306fa04b408a403b80621d34015836319b6175c2f68485092600ec05192651d920df43338097011e1b2c08a81350259023e249848506c61d3401d80a324ca175c35e88a3011d025e2f688c4811f124c002848f007a04bc24583bd015e17b403f92bf05ae1cc4313832f066a1a7426b8083135626d44a58479133d00ee140825a80670d8c1c982b304b6028c1be40318056175c710865d00560d8c2eb8e21012e023c019802f0726336c0578005039a00c401d808524ca096476486490902120c30383bd02b2135c01f89b30542020a01dc033005e00c454180b107160e4c2eb802b1c4218a42f6803b13a6178c028823a807700cc0178031150602c401583630bae388404b8629019a294c01d848908724b2c5228159193e092a066c05f047500c601583630bae388404b8007006210440bb8453092a03342a98da6819b00cc05880cd114a1e3c0188177010a06fc2eb802b1c42095c2298411038600bc56f808f0c5211ac0c1820500a21b5c52e811b0b360c5a102c411039a20d20dfc38b0726073453986d700a2017c12389cc830702bc290852709b629920bbc0310822033444f92b500560d8c2eb8e21012e023c019802f0726336c0578005039a499412c8ec90c92120c30383bd02b2135c01f82a102ee020c29089ac82ef181c0e682a10106267c1258881135500c606688a50162070c019802f15be00ac1b185d71c42025c047846b015e17b4003803b00622934290861f0e0a12dc52785930f1a159c26d8a4a806322943c7889b109a00bc314846b0902122421c864925a602140bb8159006226b20acc005039a05620bbc38b0726073413a80b90176014400f8247138500ee452878f11362134058802b0bae3884019802f071618a466d846b015e17b400381cd046609c470c8481091210e432492d3010a02e405d805100b6006410986210e0a12dc0bb803b0356062c4a5801f12b905de520801f135900ee15e81cd042600ec018c9a90062269207bc14d0e31))) (q (ReplayFast.packedGroup 6 0xb7c0b680bf0b2901e600d80790cde1aec0be830f0ebe1bb206ec0210436001401e81b5021a006c2d985ed039a1bc4496893111de247c06e8927027224ac162831d02b6178c0ce838b0e6224bc1078943067a24943b184cd04ea44da0adc265050609ec1438925052e1fd449f4139839a0cbc098824681bb23bc48f8005007a037409c8925017e0ac209cc1cd05c204c410740dd91de247c02d8271046624c423e8005007a06d449582b3017e249406e92bf07060e2c01781b71dce2504042892f0eca02e43c5816e81bb0e3413e8ee70441008610d8005007a04340e68139005e0374010892d11de247c49582c5063a056c15980bf124a058c107821304fa24fc2f88929068a150a0adc005043604e406e803d02b50086002821b0272037401e802102b7056c6248729016300bc002803d0dde02c430c81890c1502c6002803d039a270c4de80b107a1056e00d85b3015e024c017821b0d760d8c0be81bf0dda1d7c33081890c41037600d802f0b660734150833305361a5c624838124be1aec0be85890a2500860178005007a03744fd89551206008415840dd800a00f40ad82b3003a0374479415b81ba257209cc12f0436001401e85ed0de209fc139829d04020a2c1c582e10bc6081409c893112ba03744fd413984361bc4097827f04e60a74002803d04020b842f6828b0716178c1028139128224644b88295141209c43db4139821a086c002803d0de204bc13f8273053a080416182e1039a084c2f885ed05160e2c2f18205056a06d43b2852b05660ae447781bb125609c404c892f02b624f44358945037e04e433f894285730074479890301bb03740e68f8d0472415215ac92d120a255c4fa80dd0c550ace0e68f3504723bd2102c005007a270c10280b11e1d0a76002803d134a249447c894b003a0ac414e899a8563016c77a429d8c32186c4da89a70aea0c94266805d26290a5648c897100ba016c529861b13a509ce10d8005007a07d4306827284ff086c13bc005007a0236303808d04e702fc3d2408d800a00f40e68607042602320c2c005007a073430382130bda187c5b586230e62178c45f80c70a5200cc1068184830302bc0c38181031909b607e840a846b09b413c88fe843702bc00d80fd0b661b8c0494071891e188a019c03300e225520bec6bb0eb904e64a1817d123d043600d85b3015e0434749835b054a0af409c80fd01260edc248825b014504e600d8389021a0af41ad82b705b216cc05786bf1d26024c09c851524be01e4106c00507e62bd209cc45107a500ae0418139133d006e057801b0056024a056d1af015a448a100c1cd257e084c145860680430064010801d133e240c14492be827307341098005077e04e41e841c18e9a0ae20ddc91f124e016c47741b583860704477419f8cde0a820c0c33901ed05ee142827b014501c601982b5125500ae038802a82ef05b40b9c0bf11f2118c492416d8c1a07341e887a5133d04e60e687c3027a2692090c0af0125046e0d78092818f18340028041011b24944d2824b11f200747ad40798bda1ca434e403b88be301a019c54702e624e2018cfc109963e8a00dc2670bda073400d802f0066124424680790062182c144820f0196188c39885e2806300c4015801b005e00ea03cc7ed006501663748181223207fc8a64033805600c400d802f006617c401dc6ef16d6046c82f4033805600c400d8059005e336c23585ed0de2031c2408489086201e408d86210e521cc437586ef0d4a1b3c305835b056e040c01d807f041a215c0518265011a048448e89170066243a090c121052a016c7df41219ed63f34054902e811b023447d411b8bda1874389871106aa056c8fd4079890200c42eb802b015e01e408d80a30375046e015803100f20164057835f02d9023642b89d7139a27444e489c31372167413c83ef011a11c2063c031003600bc2f680c70d9e2dac375408f8236023c4e240c7803600bc015800506b60adc08186230816120c01e81890c162dac37740338b4200ca03cc5ed029e053438d401b806200ac00d80598c8e1914229835f09020a7200dc031005617b4363801b0242021c3ce8059018e215c1af868d00f21224311409794be17d452e4079805600c42f686c700360484043879d00b2031c42b803b0c120d7c12d83930d1a09740028495007e04ac621817b00f204e40bb824b012e2a343178a8282ef07348c7914f1ede3f440fd8239072104e6002807912c6243c51e8a5f14ba272402d85f31fa1031e2f686c70242021c3ce805919b6120424180c7013a0972063c607000a0ef404385ed0d8e031c8c7917722fe0f6c5248a43019b18c44ef40c7800a0ef404385ed0d8e073406680c7227245041ed825113bd033630380870bda1b1c8e140c78c0e07340fe824b05ce085202cccdb000a07348a991f923260334063843b0902120c1de860723ce480c1ed805903fa18b2066d193039a454c1af825d0d1a00ec0428609240607f447c89b10496266c24480cd134d031e05180c682430d6c91a40c799b640f48fc9193049e27a44f283c50401021e063834314e9006e2f680310d8e336c01580050036124424684870c0e0ef432280870f0e04e442b8121136e26cc4d6824b0d4e480a09cc35f1ae104860e686e9039a10cc8a640878bae001c0e680870512084c0898211018a) (q (ReplayFast.packedGroup 6 0x164065801b015e024c2d7840a80b302c400f806b11a20164061801b015e17b4066868d06a60d8446c871a819b01ac00f88d100b202c406180af019a186409c8092819b02c400f80c3003602bc6ca85b10125016602c825c80d702c400f806b0042006c0578461014a16bc049406b80d60a1420f80d0817707341098189005e181a05cc2512011025e05d824a80b317b40c98ad30ea61864322401f8162008400d80af0bda04cc30c801f00b204d404b819306c232e41a985af073e1c6a04bc01b015e1924323876b01fa036c68a848116d5016600d81330c32007c057805901fa181c3948d83005e0b7c00280b10b5e024c240807b0406113401080af04ba0d941818b4e80b30084050825d011604cc30c805900ef215c80e4059815e006c0b18132803f02c400d80af039a007c141821102b203f42fe401f82660cdc30c80b1003602bc00281cd0172042c00f83830e521bbc02c80fd007e02ec09e8f5a80b3008400d8005039a02840ad825d007e016442b8185012d007e08580b902660cdc30c80b10466008400d85ed000e0014346801f02b600fc02c80cd00ee07240b08ebe819b042c34681330c3208cc05c801f0815016600d80af000a16c4086809309122d7200fc021013e006c057800501fa16bc01f809300b212040bd80cd062a094c47f801f13bd033600283bd013e07340be80bb005e1e9c0668993122e29445218a8714d2169440687610a4a0f0c0ef40cd8bee0334524417d82fa3d2c7b286130c9505ee057801b02c71c141b3410b82660cdc30c80b1004202bc002810b026a064c3248647021a036c2408b5c826b02842338ae8821718a405c81330c3202c40288021003602bc2f680050de20cec1c187530c8e1914394861d06a60d6407e85af0dde1c6c364803f0b1202ec049851308d6128c09a837f04ea042c470878b265602f4568801f1485042e63f8745132a1aa44c040b98266186405880510042073455a88f9136209e405c827b0e52187408589a70c520fc411d932b010a064c969813706a64a840c140b9936211fc13c802112ee1bc44ce808901721e7c955935502c61c1c38289a3135e166409f930882c70e7463f89b6821704cc30c89b111f200844bb80b100a2006c057823f0e52058c4ce868d04ba0e0c04280a10dde042c07e824a82c726c447c80af000a0224085823b0c6626a407e803f02da092a0adc0a104ba073402c8187062a05f477e81fd1dfd04ce09980af0272056a099c139026602c20aac5ed0e22055438940978c1202bc0bd80fd012d04ce10c861e816302c430e81330273006c2f685a7100d04ce09c80b181621864143819d0bda2b34057840b089e024a058c1cd0042006c27085ed000e001430f8b6b106a0cdc0b185e3013e0e141c98283016216bc2d385b10c921c6c42b8181060a0f640b08ced0b020f04099808b8116262c487808913c904ce81d902924b640ca058c0af012607345b585ed0c3e0cdc2f188bf050609941c28021106a058c04f8233003602bc2358cc523f6062c0cf81a9036e06ec09980b111ee23fc48b8903037a0d041298767039502c6010808b003602bc0e180b1068202244a889d913da279418e82cd01fa150c2fb89de8163008400d80af0de2264c4bf898b0ece03f405880991b462602099c133038606fc4c9897b12fe1d9c129833f03970b341898e62826723dc09988f2837f04cc2e841bb9306241c04489dc836f073441a8ffb05060e4c0578f01062a07ec16b860b0396403c16f80fd10ad06a64bb88f9133a269c4d8899f1346252c0448313026615dc02e8c26833f006c057800504da00fa0c3c08b04a627920c2c08b206a09a48074097839a025c103914c80b3073402c4181813e001401f860b0dde05ec1ce80bb02fa094c4ef88ff003e3d6a0bec3151e0d05ee3058005007e07340bd80bb0dd245320bdc60b013e25dc47c899d0496211a086c021000e1c1c3828166804305ec086802082f7008400d85b302ef02bc243809282df2adc26084c92339058e0e683371025043600d85b3015e03de3dc80928043006c10d8021020a08f405bc005007e049a03cc0b702161e845218a6914a2211420a4021804201e40868331015e073496e82a10d3203da086c079039a067a03cc02100f2334c0c040c78c0e056203cc02107ce008410d8005007a006c2d980af0bda073407b80790126031c34e802f05fe1c4c1b1926502fa1aec0d486ed041e1d7a063c0f7003602bc2f68005030e2d3c26f871907320ef203cc005007a006c05785ed039a1a8496e8b4f071a0e2c389820f05be05da010c005004201ec00d85b3015e10c40494021839a008403c82a08043086c086802102c605bc019866f000a00f40e6816d0c0e031c10982ec82db0734017816c82df001410d801b0b6602bc049807907e6137a0b6c3730ddd01e600d85b300f208cc05f4163803616cc057815b84ce024a010c021003616cc0578385036e056c14085e50145056e00d85b300f208cc3118139815e037620e8092818f001401e81cd0402183429480c680f3008410d801b0b66037409c8079070a0a1c0db817b016302bc0498481089e06145b580b081bb086c00d85b3017e07341508204817f02bc3948ae7155a188203cc0dd0436001401e801b0b6617b40e681390bc606741c0838b0e62083c389871900f2) (ReplayFast.packedGroup 6 0x8ee211823b0497077c206423b88460884251838e84430ee4241840a843710b41fa9270841b134c33742078cee006c2f74205874a488a0ffc6152515079e9459331043a1f7a0d8cbd1199606c20efc55111d5037621380dc8397469c0e4c2fd21dd07161568d2d1cda1aca0e0c04d009e3fba0dfc04d174d06f6026882a837701340278fea836f4054127915c836307fc2fd41a99e02093c7a141a7849e2f420cfc4231a720f046ee8a9509b5064e14182e8831700340f34187a50a4c8c22f857d174202940d8856281f7064412780fa830b012c7bd418398162a620c0c2ad09f21ac4683417d8c263eca0bdc1fd108505be20e840a82db185445a41638ede1f9200fc4ef0982007a0adc0d9048905662778bbc82ab006c95241438ec61d9434240438232010a0a0c239167904fe25f8ec2827b267400441398d42189c25c8e86826b10ac9424133809a093c3bb4125809248b2084cc3902121032088c43f079104369318791119e042e22e80928213109c04940f780060f4c41f81c50126377420440f185fa08c2070c04f00923e72069c4252509033622d809280ef031403b9006818b093c1299172817f006c96840b589460422046c48f0bfe02d2042c0490a9d020e06b80d280ff01346a640718cf605ba035c48505f50166269885e805b19dc45b402b8afa2562014c6131a79008606a8110803f0e943bd401b8042006c00f85a7155d007e010801f017d008600f801b015e01640158029004216c4016809305160c62010c02900560164010801b00d619342d780cc805300ac02c802104fa00a4016806b01060332016c02b00b2008400d80af0b621d4c3a6802c805300ac13e80590042006c057807f25ba038401485b10ea600b603880928053006c015827d015e01fc96e80e1005a04bc02c862900421bc403580cd1d3a050c06285910b5e04e404680850c2e00a2070c02b00b21d340358143005e0b6c09f407f8056016400f838b021603843a6807e81c30e0407b407f815e0014049807f0cc60e3413e828904ae1922066c0af012603340628124819b114c1ca8134818b0d4c2e04083803616bc08580e1019901ae03580af02aa024a038ce23015e001c03f82e7021e01c42c4851a80ff07340a0821080570734150802a80e303f403780930142123c12c8648805300a44c48a57101631fa015c0590c52007c010801b015e1bc401580fd00e2175c2c885a70b6204e4035810b011a19341a98281023a185c03f830504b202d4161812f010a00a404189fc805300a406281a70fb21f6c42888e30e9209345314029931626442b4824d0052213a062c1bd06da0d3c1a38a63151a2a04511846d062e0b742978944810726244e28a57134e06f418d834f158901c601580af003e024c244807080570164041865f0056016400d80af012602362d785b10c8900ae0418393070a00ac02c8021000e175c06292e10219020e02c80af011a020c1c0838b0216024c09680c5800a00fc07880c505a1020e00d8059015e020c03f8753027a024c2d78132827b01643a98154824b191c242864c810700ac046813d00b2006c2c48021015e1bc41c1802f024a04fc04180930a2608340038059003e17b425a81550e0a1974310415580b2007c32e82fb0c89020e30680ed0b1218a405785af0b62141432684db010609644d08977136626dc04283490d52280209ec0590036162409e8383005e04fc28d8519027203342c08ced19762c2a09fc5ed13090336010801b000e169c066413d80b2006c086807f0b5e16c4099c06b01c30d4c326408d805603840038021021e023403f810b021b016400d80af0bda1624049851b0ebe1d3476c410b82720cb403540f786720552070c02f05d9023602c801b015e17b4002875301c2023426f84db077a128c30b871081c30014020864502da182404b864711a205cc7ad408d80b21d4c1c1802b0bda023472d8ed8811b01643a983830702001c010802b021e18a400d80af0de21bac07b92dd0606497c0358516805701643148021003617b400286f11b0618342c4808d07021d4c1ac83510c8e193438d8485061e130c07b804119be497c015408d8036360c02c80af000e0014261804101c2137c26d83bd0946071c28182bd0a0a024c246848b01190386002801b0986010402c85891b06183415384e1039a0efc085899f136624944d583d101c21a0421a9071211a4924843410b8036130c2c480af039a14a4041803324be0f9c96e81550716070207bc005077e010430681cd006614a421a899f134a25dc4db92b71356252c1e381e907c62b040de85a518fe15cc65e40cd8bce01aa065c43100f9026e3b287228117026c12e40598116006c02c801f0b5e02bc2f286228163073413e820f0706096a045c01b015e01642d7894880b3007c01080af00b209741f080a106a601ac0498493141501de128902880b3301c01080a500b201dc04585fd25f101de01080a5003e07347fd80ef137208e42fe8f7c80b3016401080a5016201dc01080a5003e40740778fef019625ec09f89eb0e0a1882065ca3113ba18cc51340b1815e0164035802101ee022a037c491012501ae00d85ed0b4e4a6202cc0590036102c207870f10ae122c472405980360164207841d11c9016601080a5003e001431182ff01024be4045808f1efd007e058801f00de))))) (q (q (q (ReplayFast.packedGroup 6 0x9360b8801b054627741168a2b0476096c12690f321c213c4127825121263fbc0c390f682e3103406580af01c61bf437c825f070e05c4547425f803608e433c85de84b7103c057863a845b30e4065801b054602bc12d824d1062085c13a822c84b7016c20784e10876032c30a921c849b08ec065801b054643c414a91a90a7628b211dc5ed000e22ec25b422d8eae03bc12e89f313d61bf44ee419580360a8c51a8a47078a0a52084ca2714c61bd453040e380360afa065c01b02123f1406585fd0b5219e2065c01b019604247e280af0ac619e2065c01b02123f148b580050bfa19e421581952046032c0ef82b316d2120c24391cb046600fc0fa85c68197006c0848fc522d60654811824f0cf215440e6912f015e3d8c0fd80930bfa00140718487090a2674065848301750656057810b0816103c2a882188213006c87e822d234e065402d8005077a006c084804f22d607348978b3d1ec60fdc8e292291879065600d810921fa013c208819500b61de2116c01b21fa08b4208805b003604240279233032b1e5c0ca422d803643f4057840d081616a42b18e29003604248b588030d9a0acc8e54195a44a4212084c1cd047244ba067c3df10522f42037c61300bf016c916405d86a6096a02dc10907420e8c1d2819523a6017402d827b046608ec7e5806f050217a411687fd112a017c0678179048d017e08483a107460e940ca91d300be4934327806f050217a494291f319f233f2067c109074a0e8c0ca83a123a6017c926805d04be190467e405f832a04241d183a500be1ca4397805b00ba08ec1d091d30502327426d8cb680bf016c30c810907420e8c1d2819523a6017411d8281193a073465b882725a9016e084819507460e9411d8fcb00be016c67b82810c4d016e140805a80bf04241d283a3032a017411d9255074233f48e9405d821206541d183a504763f2c1d091d300de0a044f180cf098a01744dd805f12020dd4311405d82120e841d183a5032a474c14080cf098a01bc4f1823b1f960934480805d12a60cd496c8d38849b0b2c6a540cf850201bc4f18109032a0e8c1d2823b1f960e848e9824d249a188c2058cf712a601744808285090e352c0678269801e067a126c10907420e8c1d2819523a60a040bc8109032a0e8c1d2823b1f9644f411c819502120e941d183a123a6048c140806f13c608ec7e589bb0cd60a1c94292f9120201741bb8952847704241d083a3074a06540ee91d2832b06540328109047506561408195081508862248290832b112422a80668213042414d82b504d20422066c40708960332084c24d0502219c08482b90746370c1518295032a32dc15080ad13f1065615c82810212370c96a812303be34e2091c48519f903162698dc301fa0ee2037c281018a01bc09182b9032a01869268d3900c2188a0cac12305920312085c44d0215048e16682d280c30cdc0ca405b80b6243447a806111f902e6314812280df0314140829d0026003c1ba806f076a088405c82d3058a09fc07e85510f910b4e1d283a305a645ea13fc06f091e0a0416280928443031414e806f076a0192037c0c500de18a41d2822107a611641ea827f02450b4e128806e8443031414e800f00260dd403783a5074602e42428220817301bc12483a3014602e2168cc2519f9088669c81df04410a760628281077a0a74166c0c500de18a414083a502ba0154091429d850203141e0848f059a0a7205cc25301710b362e180c4853b031403783a50746024c267822184a245ea062c06f0c520e8403b806f05020e841d192a704a245b2037c22107420e941d1829d23ae476c15a85510a8a157403780c5205101be22c92f100dd0ad6140840c853b0a041d0821707464a14812824f22d9088614e822105020acc1409285074a0e8c15a42cb890e33f2161c5d509b50ad6816824f22f5088614e82c304420e941d191f309a60ae414092d5091e0ad2110c3a3074a47cc14081090f9208840ef42c9850204246e142c58a8a1032161c28107720e8c14083a523e60ae426784d319fa170c15dc5e525a90ae61408cbe856b0e8c14083a5049647ca159c40b081a112c0ef429d874a085c14e8109173a0ac693a9032853b0a040aeca97049504060ae8100853704241eb42978afa160c258428185020a5c20e81df081d0a5e1d08423074a0a0408483a307ae474a14ad0f105fa46ca140c2810b860372141c4d30ce212ba140c24d08aa037213fc27f0a02096422483cf15260ee213fcd670a0209640ef840682470944091406f8d2a01bc1e94213839a084a13ac50d0125099e00183be838b09440e2405986ae47ea02bc0590616015a07dc2ad01f509662108aa884770e841d2919c821308ec12c83a1074a042406e850123390426084825907420e9465f919c821308ec13882670a0203740848269081509c6136827084cf09641d083a523be08ec10b91db04ce1cf4352875722020bf41518a3884cf0e9412c83a10476085c8ed85e904ce477406e8511254e42fc813825304e2440417e819102921c84139c5311b1109c6184840a82930bf45e68801029109b6213841d11ca0d9a134c44903bd099e12c823b07420e94286850123b9096612b823a80b7096402d805d138d09664b0805f129d095e0328a97061e34e211dc23b07460e948d4423b847609361d083a32335) (ReplayFast.packedGroup 6 0x47c2db80e303e6263c44589e91226027c0f680892021031e53880250036001c0e681650b9a0c8c5018329065a273453b81d10de6456a045c06d0bda02bc00e80fd0e761b3c04580b7010e028c05cc0391b6902de0178d6e814729c42f6873b0d9e006c0518a2b0dfa4742051ca710b2e17b439d86cf14320d24012812f0036053405881f3131e42ac0d289e904a2180a045c483004a02bc003815102c101b6057801d090610a200ec01d047a01b203ac41307520fa2036c01d024e00740578005007e121c020c093023e038c094401d811607340208075003a0a241078025015e001c05185a90b6e0584195806d0b7a0632036c0a30b6e16a4012800702c200740208c2900da1032051c1770039022e00e8487015e04ea033c65b08d1007603a8041016e006c2f68005007a4afc1c2838d054a0c1c08f801d0d9e019c225875a803b01d40208005007a4afc1c2801b071a0c1c08f82a50516099410985f10312022c05b8759014604c400e40a3800a00f400380b9041204dc0518005007a08240da8313022a29245208a430c621d0205cc1b513b628444968a0f1446241450e847d059e0cfc189863125210076002803d13ea27ec4958903003a082203ac0af01c6047c0208093005e121424380c6808302e40204067815e17b406d86ce8083001402080b7003617b4068817300ea097468980670c821b3c305820902123d6a03ac005008203440b980b700ea12140a5816f01623c7a0b7c0af02a316dc049414b80ea121405780ef81de04ea03ac005008203440b980b707aa182c13b8f5b005e052c09084810dda0ef40a8816f056e0d6c0d4807482df17b4367837d016105460b98005008219b47918aa51e41052e01785ed0b6a047c37680ef0d9d034600d80af090e03441c2838d060e04ee049811f804a001c2d485b702cd02de05785af012602e400285af004a006c00381cd0902121c05b807b00d6113c19b8247070a2d2a05bc11f090e00141dd80b9090a120405b8173007e182c235813b00a22bac03e823302a2113c00d80af02961ce20a8c1cd1e063d947a2836b1e6d052e0b98005007e182c3d2867b02e6006c4d289251362269c47c852d04f20ea405e89ab0f4613dc34992b5133e025c3d489b2827702bc3fc806a823f08f405c80050b5e009400d80af000e073404984850902121c01e82130176181c03e802f041e0e141c681b9060e047a09bc9df1252007447f411fa5be059a084ca11134217dc50e40ef81c60d4415b408b839a084c13e808b005e083a071c01b07060e2c18340cb85ce172a05cc0af021502c6190819b1275028e0a88a25003a241a050c0b9056102362f680071d5501d60a589e880cf0a9409b4037839a14a478a8f13154a3c42012c0af02e20094124803701de019c205864910821932033c025006e03bc0b8801b015e16a420282b30ac500de057810b02e202bc01282491546102c11280a2804b00dc012826d0815009600d82a3004a05c401b80af0b4e04ec4ee403780360a8c01289dd02e202bc0d1801b054600940338a3702e200dc08f80cb0816289c03a848903be108c1fd85ff1462191431790f7236e18541024075804a006c1518a27081628ac0b8811f019617b40038a25078a43c430a8bcd100620b442c8075096608148d44075882212e412083af2352466c20d81de80cf05c400d82a3004a27742d58d1304b500de00d82a3004a28ac4ee8171015e17b40038a33006e16ac6898a890c7e158c20583d7144e28c425986d9144a181c1e285f3235500de00d82a3004a28ac4ee8171019602bc2f686c7006e43ec5e687fd1006483441681a322d207348968a2b08160f5c513841123620f140f78769144a0eac0fd91c3234a3d841d88d3a804b05c406585ed00ce0094058840b01ba16b403a808d0d8e161c15e808702dd023620580dd0bae0f5c065808d01c6185c1eb801b0546028408440e38bfe2012050c01b052a028437a819514ed028653c83c5149102360b8840b01ba16b42eb85ed039a191412e83e101420e041ac92ff0f9a1b3c310802f02e2032c0578007039a0ccc3aa882100660c3203ac05b0036009405883d7052a102c03380e30196073432689e513e608b403a86fb0dea27c430e808d066626e41cb89d903a24a2c8b240b1804a019c0b880cb003602bc2f680070b5210142b184b3016227cc37a89f100ea1a4c15d4075804a27a403380cb0bda1b1c03a816f85fa43ea058c28d02e100960b880cb003602bc2f68007000a169c2b184a3004a07240b7840501fa04ec11d408b800a181c30686410162022c01e416f82de02bc46c817080cf05c4065801b015e17b400380050b56158c03384a3004a0724126825b81ba102a126c0af003616ac2b184a3080a344c07e823b93c2279c1d489de80cf016c0b880af003616ac2b180cb0bda001c00284b30af60a5406e840b0876344c03383bd13be07241ed861505fa43d48708093090a38dc44240678906019a116c9e513d20f144ef417180360a8c0b88a2d01c6103406580af04be273c30e8a7f0dea0e1c540417180360a8c065822d04761034208840f039a05c430a8a2b049a09246898a370de628d430e89c104b643cc86b849904722d347cc843721dd096e02d861516b509360b8823b081e032c00d82a313ba093429d916104a2093c8db845f2031)) (q (ReplayFast.packedGroup 6 0x2620bdc43b07b200920bbc671007101ee0fa807a82eb4864045417380f21fba0b8c251025505be128813a80b7016c0f3416780b61b520b2c05b1105049602d812482c3016c0bd415780b62cf20a8c05b16e504ce02d8132829f016c915414d80b633320a5c05b1a19051602d87ea8283016c0a04005800a1ed209ec05b12f904ee02d8888826f016c1f5408580b60212098c05b07f904b600286e48257016c90b412980b60512093c00524d9048602d9306823f016c609411780b622aa08ac05b1949043e02d8b668213016c6bd410780b64822082c05b1a5d040e02d932c81ff016c67440fd80b6214a07ac05b180901fe02d807e81df016c64840e380b633ca06dc05b244d032e02d8c448193016c69540c7800a1c0a05ec05b1a7d02ee02d8b588173016c74140b7800a4bba05ac00519a902c602d8774815f016c91940a380b649ba050c05b1119027e02d923e812f016c998408f80b6221a046c05b0bd5022e02d88848003016c000408980b61e6a043c00524890026002800880fb1fec928407b9cb63494656407980b61dfa035c41100d501d6284853701ae272a036c1f500d900fe0fd803e80db0f6472d406b846632b2020c05b178d00fe02d8bc8807300142f7403789722dc201ac05b242900ce02d8686805f016c6fe402780b62282012cc1f023a1b443574021800a4c7200ec00515e5006e2408a66800f08e41b54005800e1074002840a803319ac30f4007815e024c0028557004900160578007010e024c0358027003200140038035039a00841998087005e007400d80af0c320cdc30e8739077a1a4c0198093090e00f405d860b02e61bb417a80368043113c00380870241001e00380af004216bc0498481090a00fa003c0270032001405780210b5e00d40498487007a1204242802f003a0094003818d00fa02ec30586ed0d7e043c0d682028043009c00c801d004a02bc01081af029e30e40494027815e03f401c817e80330074012801b015e001c00280270b5e041404984850902121c00c807b02be113c311832d00d9006605780270b5e024c2408485003200fe19a8622803302bc0c680af006a009c2d78093090a12043118041003a0414243846b000a00bc0e68051047e04b400c803f042217c403c89091222242c292807480f3006c0e180791a26022413c8659106e02f2044ca69150e290c4c98a510ec2169455f407980f2023c4c9808913d9009e0578027012600e608f80390656021a013c08d000a022c243803f09020ef424285d708d6007400c803501da0094097801b015e17b400381cd089e188c020833919ee0ccc2598739032601442a58d5b067606b42f88587022e0d74013808f14e62a1c521899313da245c28f87610b3a02242e283e4811f08d432c88a50f1e212c05e890912221054485408d800a022c243803f090212140e6807b089e188c19b80fe811733ec01a4087803a009400381af0b520582020c481090a00d400d844f0d264b5201cc01d004a006c00381af023e045c1a88306806b00d400e8025003602bc2f68005007206b40d78093090a120424383bd04ee041408183d502ae1b2c043804105ce007401a80af004a00e40d78093090a181c2438277000a12041de810507aa17b408186cb035a006c0ab80870082073410a40418c0e00140e68097007e453c8c791e123ea3dbc0fd8444807300d400e8025003602bc2f68007000a00e41c580e3023e057c0b3809304c21214243827705ba0b8c08b80b50d3e1ce42274039806a00940578007000a00e408f815f012612142438607008200fc0968276808300d405781cd04020844154838d0a96063201cc035003a006c0578007039a00e42d78093090a120424386070082043c0458211070a0e34183408b800a0322036c19d070a0c1a020c607003600140838351007a0c1c109832b065215ac04b8173011e3bda01cc01d003602bc2f68007022e0d4456583070d8e0cb422780da806b007401280af0bda001c07e848301b6024c36381af02ea047a00ec0af003a120c07780af003a03f42f680350d9e16d40bf4035808201b400e8483015e03f400d80db0126021c2d485b7011a047c01787b103e6191c01c84f3033603d40958035013e028201cc0af003a120c06d80fd0082021c01787b10126047c2db801b0b5207cc32386ed011a00e4036808b143a288c4ed863104d6432c43084ef218d022e08f85b7003616a40f9808d0d5a27cc0f6845502a5010600e8483015e03f404985b7008202c485c4041815e007424180408073007424180af01fa028c4d080b70172021c04580930b6e047c05880e3007204aa05cc483015e036a051c01d090602bc0a880a28117022c08440a380da02bc00e80fd0036028c0638d130196042405880b908f5042600d90ab21aa1854068c05b2515031e02d801b000e001409e80f5016e27bc35590ab03fe4352051c06d015e007407e80250036001c05185a90b6a047c0b0832b060e0e14063808b0197021c35680b7136d031e05880cb08f5028e00e84830241022e855847304a2117c868406d803a120c05780fd00da036c53c406d815e007407e8a19003617b439d86cf00da022c4d680a3010e00bc0bf87b10b6e047c53981f313d2191c0f6863122c9028e057801d01fa022c4d6806d0bda1cec3678a190906006c06380a30126) (q (ReplayFast.packedGroup 6 0x2bc09c91d6815f018c66284110196301c22c803b0472012465a80af097e1ffc366908a80c7032c00c81011f36046c7ce8f8700c605547d0411b88b22e4c7c341018032040408d8049209601e43f28c35017e441a08dc0490b9e2ef476184ef097e055482841018196006441890ff1062012411c904d1726009c22f910a8197063c6628423031e301c21d80cb02363df47db804d00022fe43e784ef0201063e00c8f990197032c66284230196046c603843b0ac208e40248bf909de13c40f68fe1215e1ef40c741ed8472301c21d856101aa063c0aa9020819700647f78099809201e440187ef04721bc412781331a3a08ac0fb8099019507a606a81268237046c0f481b78846331208dc11b03d206dc603843b0ac21ef40f68217180e158421d81f31f223df47df804d02aa00bc1568fc283e7012411c818f004e40720f6d0171f7208e40c7c049022e093c04a8803031e484c11541e9803207a204ac04d049e0254057407d80fa3fd20f4cfef21e23e6410b8239022e43dc40186cc8237046c0dbd19b1f6e06dc10b808503cf184c8d0411b8f7a00640f38cc50ac2239c213841d0235079e0f387cf1d8612e425f866f209d079e05c800100923dda0ebc4bf1731075639784da81cf216c41c80e6839b055489c80bf0f9e455a0dcca990337216494084ef115d058e60a912d02b300748954019809e00640038155034644b200cc0070032085c8914019809e001c03c80bb2251001e00380e3003104361ee8b65192a0f22071c0e30816103c2aa821881c7117408582190601006600381590032038c0ee81d081c7043405f8207025e41ec80c81c12372038c64a82ee821b058c08690b282c7058c0fd83dd0ede1f943f781d703de02fc1278a2e83271994234416382c619e42ad8f5882c704bc005802101ae4064027824f01621e6433c842b0bfa2a4421d80a715a9056600381dd003205540b18159234a05ae064813e82c705640aa908282b303240ac40e7884634e467e853108762b0a011c4230b860c045368092800f001c0738023157a3eea073c0230032013c064885b084634e467e853108760f241ec8d770771031e69c8cfd0a6210ec93540078046001c07380c7157a066a063c2390046039c55e811f1006031c36691b6827309440dc40e7800e00640239305100608e436685cf02b202bc3cb81552106489420892852391008e01180e7040e3eea073c02301ce3eda080cfc3003a3f02073c0c91d8612e43378c2080c712fc74440238046018a06dc3dd02c63562031c2070325010e33b8cbf0272103a011c0190086008c023823902ae3d52011c043008e173c0ac80230f9e055408040438086011c2e78159260a1f9483b815501b5010e02385cf02b220bc3e7804701461eb40578797260a1f9411c8e0d03ea07340b584bf00c60eb407380a707b2010a0e6c0bf02aa42420cdc239008e01e405787e510061e5c61e86cd211e47f41b79224804702c43ca81fb07ba055c0118b64820302fc7ba40db986a02fc8f5400781b6001c7be804f00f21f9461e901a800f036c08081d5039a066c00380cb236a08340f441d581b6013c0808019039a07540cdc19b1f790756127855f000e173c41c885b1eb6003c0c68155238507367db8007233d06a6139925c831b3f746878e4a81b706a47be8101035240540278239031a40642ad8057145e036a0c6c1010352405402780c7031906a60e6824f009e00642af81d503523bd20eac019049e013c2af81cd010a184c0d480c71eb9073600c8101009e07340e8c207233907360d181c382aa4692063c423018d068e2e781588273104421d8cb51da22fe2086c677009e0fb40164101821a04041039018805b3a8401684e1097204e2080c04f0032068c33b83ed0201068e08683a7032702fc0c9413997f204e465a41019d4200b427084b917f2040409cc43b08221fca086c04f00324c142e787e5105e04e40d181c30ce6406c0fe8c3d182a04347c041c3809e173c41c93050fca406c61e8a3b1f05068e0aa81390032013c2e7885b260a1fbc22081fd238613bc7ee8cc1097219bc8e04139827202fc027818d018e10443df8cb4831b069480e4139809e00642e7885b260a1fbc01c8673088206940fa8139018e1f0472d4139827212f47ee91c880330064131818d0032013c0d18217034a3efc0a08f5c8347006417b818d0032013c98280c9105e216c10b81a3017646820dcc6130109068e10b8d27027302fc05d91c6821b013c9828001029e1f94417828f03aa08cc394813881c31094536810c8033068c0e180e10cf210ac09a8a6d00721c2400c862681c302fc0d1818d235e038424b8fb90472055c01381cd0371068e0d181c3838600e433c842b0e12187c32d81952359073625e880f08be46b20e4c65b08be1c320e1c0bf0385031e32d8835018d070e0708fb9047202b406d41b9a33609a47ab41b584a2184c06841af897212f43378fce81df08e407740e1825e03820d6c00f01c906a621184c4821f02e408741a5a60a02ea0d1d1ab0336405a0cec0170011052e30982510295066e0fe81328203012c65a405780ae0a0a00dc01b0a3604020c6c18d032b184c027805e83273eec8dc80710fc641ea0b9c1fb02e6176203ec613047201f40ec418d840e46a410b91b68313133c066417f82ea2e9204cce351c62) (ReplayFast.packedGroup 6 0x4dc0aa82a3042e097401390051fc2408c4b682fd04a21ff45f88c8f241a2aaa016c027204240146f68027042e00d480e4027805a012c017810f007e0f0c09d850901ae01d402690fd21c202741278615028a034401382a703ea08cc089818b1aaa079203ac55d0105012e10b825d005e043c24b83c3025e0a8c02586a50a0e19d403a8137214242d485d824f1cd625b417e8c8f17e212843fe8199032e483427f85d910d20b1c40882ae8097012c087821700ee45a48e491d1049e039a03bc10f0292012c10b80f1049e03ec087814900ee00fc06b90431f8a085c8e581171a1503c68b280f122d50526087804b042e00bc85090bb049e39ac0d74077809604bc017810f042e01dc0e581490cea01d4735812a829304bc8d081bb234d04ee0989092805f00140174137a4ca06cc1ad86ce805f04c401790fb021e00bc10b91c922d203d48e8402f878604c409b90e1005e027209bc10f042e012c03c87ef1a6a45940de916a8263219c06c827118960a5c110410f8cee078401f40e785fa04ea017c04d005d022630a805e807f085c01f8003021e022407f8fe08113091481180ed01123fbc02780e6821f043c09880ff216904c601f8003026203fc0444131821e00fc09b861101fe04c484941378006091407f90ba821f00fc0878136828b18540a64137800609148e580ed0786022404e861505fa049408a88c31f7d04c6025818e8113157443382c11872115404440ff8a12336c0ef808281131c542c58092807f125c01f912922ca02245d7800881f718540d74089a03a0f0c00480d9013a022400291c88113012c03c87ef055a03ec771924709c207ec8df88611eb900fe103808920463fec802803f038e3f8201fc03f000a408207ac2fd020d00fe3088145007d0226103849701ea44bc887808919360022044c25501fe036482a90d7011210ec73f840f0a6204c207fc0ff21ae1574992813681ff095407f8137826e44b207fd3250a62052207ac207092e03fc3088173039a002407a8c40839b04dc00480d9037a001487d417382e603fa0c7c253035d05ce00480d9037a438207fd16b01fe071c85d40ff81fe02dc87e40ff84aa012c044817301fe10ec7b192d7238903c60c780f0837742bc0e581bb2349071e06b8008837706ec9784137855a04da0dfc615008106f630880f4837710ec11841af85fa04aa0c7c43b25e1057603c81338fde200c01441098206340c099403f855a042401f924709c23c04430901a805f0ab40174157801a0022038c3a700e1050621192d480c3108c030408381064bc209ec4230c4d04b621082c48237073c003410189821a22073c0e7203903be06c854909a1039e03c813c81c70f041ec84b906d103867db80211ea903367dc80211ead032e0fe805b044608a438040b39f7a00847ad40af809203ba04cc1fd02c901c655b8071097e46e2042d269236d01f6042807c812b01240a0408583f6016c11482231b9101f602f8157043e157a012c3691fba13bc1ec8855073622b421d802480af0f6497b4023905a21641d783ad093a49742c985690a3e11d40594007840e001a00cc67707d9001e00380192249006e3098124800f008c00c80070ac2301c6628095007646dc07182510c2602147dd40078046001c2ad8245197e103c61c87dd01ae11740aa801a800f001c00c90f28047008c4048019000e008c66990f28047006401180570ac2301c66280950846467202bc023000e0064057855b0cee026467a8ff11eee12d402b84cf084601247e98ff7019a0a4c03e4099813230fc122402d88460572011c019005a0e9c6628561180e02542088022812b03640e3402d800e006404a80af019633d47bb80490059032e0268099187e00b2057cf9f01323fca04ac20722123e7c0de82170472009c88640239f7602fc11c91b920f601c41498b6c8033008c669801880e702d4039812c8033008c00c8095015e032c07090d88197006404a90470032025406590db00461ef40108f2b01b70f740eb40cb80461b0c057c02303ba025400c90d9037602bc86d80230f7a00840868f2a815f098c01140958046077401180e30032008c05780cb037e3fc4058824f026602540fe9105220617f432d843b1c6d032e00c8023015e1ef406580211cce3bec3b781fb01b604343f7821d03dd032e3de804d017204343e78021017e3cc204ac43f012902be04e86790a6217f421d8613012a3fc491b80bf1fed02563098251009a040c04a80b9026602c407f802f046e0d1c44c81f90f3237ac2a18ad4813b43c410b90f680c7173c0734023804606dc04e402380463e8c0248063013a301c21d8bf909de000401181cc813b006401190d680c7008c03188312245018e04e81b700c502760118fa30046018c6038561009210ec7fd91232242085c3de9129049e04ec905809480c7008c00c90db0376085c0d290dc8047018c01180ca80c7032c03180af180e10ec2b0803b198a027408d80d50201046e21d88e7035604067db8239009201e45fc880309e21b34860409d815e018c6628411180e10ec2b080cb00761ef447381ab013a040405f8c2100622db424b8c2100620a8426e8cb5043a31ea080c239009232d403c8bf9097e200c27886cd208902be0318cc50822032c6038459007602bc7e68fc70c2606bc5a640af8196018c60384590076)))) (q (q (ReplayFast.packedGroup 6 0x1fbc6fb406d9ff601b405e911301f6085c88c40bd800e01b489182170179031e10b806504ae050468c82d1027a0e34967406d81ea449403680bf018e06fc88f40c7800e01b41e180c7006a006401c912f225a185432d817b24f61e142208d0903ea08cc82482f0818f0074036c0f500da043c0d8806d018e0134888911b097a05545d6911c818f01b406380f5021d031e0d881d5018e44720eac15500d906c6003806c825749043f7812b0876047465886b5049204c675782f0825702c432d83c907b238dc60f82490d6a4c9a036c0f500da1a940d89125221e448472b8e53225644bc127804d0c2a023405080d10256040c42c927b05e60be41378c331a3a0b1c979409f80c200d2036c3c3006a00640d880f5013e447489c915b049e1854036409f803207540bd927b013e076c0f0813109de006468083d91cb607d422041e18c2a45620edc615227501b604680d100da1dba0d8c3c3006a018400c4121804e003c0c440618cb6018207ac0270222048410381b101ea196c047808b0ffe443c127927f1c6e44bc56381e28363009c01a40bd817a0102091c40102464b5204fc08d0362027a09ed24d024604f20eac1bf229505ee41c88b302f5062610d818883a704947db41cd8c2a4212044c089234d071637082f0831306240e241a980020f2442d81a8838f28bc0ec418991e2108c0f881df0311071655e80c511e2108c09e81f10b0a1ce40a0838d05a1066610d800f11e2108c09e819903aa07c20dec1251ef906ee30a8fc4836718548e241b1a50222c40bd41af8c2a3dca0bdc4ef243605ec72541938c4632b40c941ab817e469a0d2c3c703b1067621288668337079c02f419984361ca409e419781721f3a0bac217004e05d20c7d0190f7a40520c5c0fb20b90566309815882e313c4046877d250205c20c1c049003d04f609e866b249905fe25c866f00e105d607d914682e703ec89a41718972407c13341678c2a04920afc04902bd028e27c88c91a46028a0afc23900e9056630a91ca8293012425d41458ac6175c22e922e80bb01cc02e40fb8c5203ea09dc8731739020e279808281f7006407d8121804e448a07dc121003204ec891912520aa448407d8ffa8277006489182571a7215ec03241219062044600c9122815304ec5d0403799fa170c030812308d1006e02280a88033005c01b80190035043e0039114806f005c05e801b01b2052406c819521ad006e00b81450f7a449200bc017040e00dc05e801b0306400200dc121006e005c05e9135021e19d445a804f0092006c86e8fa91e7a15741ee8789053212d427082190972102421d86d2821f44d48a9805f009e006c86e8f3d00e60f740e9909c820f022c90c83cb1daa2dc2039c07302b100de00b8037048a44bc86b81e3020e443a01bc613006e00840928fa280bb157425b851b0b5e312a01bc0170aba01740a286131e6a425c1ee81d3006e44b2060c3dd021d00de33a80370969017602e80c10042044403740c180ba008400b80c102b315740d588e710cd01760a280170242056402e816302be3cd486b8ffb221e0f7446b896c82c7157433c415fa25e001c887405d80ba05663098245033a01cc89790d7221e078c0278170829b0a6410c414582424482039c55d00e6219a00dc04900423ea200bc01b002e00847d480492232001c2e780bd014102960928fa88037029400b802100363e9a088c04d00923de2060c06f009e0532052c0a5002e00847d19055009212fc000885b1fba44b43e78158814b048400b80210181005e8948017224a069402790d6802f048400b80a48183184c0928fa4814b44848928f350c260f740528145208102961ee81751719005e09080170149017602e9120814b448430980411ffa3bf47ea806987ba051202ecf351f463fec1ee80490221005e090801700ba10ec8908f350c2605fa02ec0b50356029464c8069018201740af4017802e02d2015c48d00563262054c0a915ca02c2090c121003a031489680c7224904868948121221d05360248f9482430944003861319fa01840ee843b0c9e3e8c31c88950241052663890dc818b108c09680c4826f001c30a9142806b00d488741318c2a447a01ac035022f001c07ac615225d037606e82b281e7108c10d824a817b18543099154806b448c01a80bd224e03d489083db154203cc918816281eb449c8879055000e44bc08b8131019e00745db80f52255045e050927b154221e408b8ffb08be049c79a83df0361045e0468117010e3e8a098c08d033644b207ac53b03b5033e046885909e222a454d40bda24a02f409b9126817b023405080bd1ff64c8c069855d1f46047c86b40bd957602f486b40c5818a33f201ac035221e001c89490d7026244ba01ad10f01ea448c893912904a2033c8908d1710ba059c01a84e1212e10fc1538c431ff5033e06781ad1e69051625f8b708277488464c40f581ea449489191270aba34e409bc2432241033e98180ce81eb443c003912f21ae03d48944131811e1ffc4b6411382161022087c76f011903fe020901481f702e44ad40f1897e41d2073c04f00f1028e6c080a281071cf40e240778c26185410b91e880eb08bc050404b996220ec08e403fa2ce3eb48328c35221d00be41a8e010c4100b639f9076804f20c407f802702623fbc0138217203a00b433a85070262) (q (ReplayFast.packedGroup 6 0x468202cc12f00b214c4991819a803f005c00f89212339016625d8c808057005c00089212241005e00b802b233601f409280e0805700ac0938f5703f602540da8fb901a646b2015c127010e049403e8ef4802f007c00091252242448c00b8007024e034c991802b1f4614c40a49096805b016c04581f52432407c3b64029952a33f435183b8803f125c002801f01b200b48d2919b192643bc0278028805b036400180c318ce00b40019323094e1544054402d80de059a00fc177003d00a61569241017a028a00fc001003e44848d180a10fce00a407081fb005900a60008c3b2241007e0938029003e004c06140298002001c04f8110803f02843f3801f047235640d2401f80023bd40188a9e803705947db40018022000200ac0ef0aba044c2ae80d90299000600d80bf003e005410b800102b2009c00682170212014c4188028803f005410b800105ee003400f91a0802b006c05f8015176a006a029c069236d007e0ae8fb68037007c00d80270022000400682f720f601a483b401f80360044000800d003e014c3de815680a7009c0388217236e184c5a68d21021d007e008801b00020bdc006821703ce042400f402982ba3df200fc027233a468c091901480370044000800d00b2005400d8f8d0092022483c907b001a18a40aa8131210613bc4fb80e320ed006e0088001001a016400a801b003e03540aa80530c2600a2029cfbf238e46dc0c191c8803f00440008059002a006c029801f2335014e0298198803f006c0088059002a000400f805300cd007e008800100b200540cc813a80370044000800d00b2005400d8155016a01c406a80b7009206c441783ad07b6470c8e0801f236902de7e08fbd037e3eea05ac00d016a03948cd40b580220214033d19d23463edc0c181c280b30044000800d00b241e47c680670113057483f40678022000405d90772102125c0068629000a04c4841818118fa002202cc011000202d433b815b0ab6019c02c8cbe80cf004405a815b18ce02240338001001a01e409991ad09da46fa05ac067002200040ac800d016d022603380110002003405a80888177003402980f4816b2af40ad91a101fa43ba044c067002200040ac80b500a63edc0248088816b048405d40678022000400d8121019e18d400880010036003403391af236618540f2836f0281019e05a8615037606cc03391ce819f00447db80490c6a022205bc05f016e319a05ac0a10362090c7de4029811e1ffc045920d001a30b40148fbb18ce033c05a8f9081870674096842502162d5c0ef80c3152100a661680291f7d04c683e801b20fd048e5c787dc81c723c421180e2805700ac9919285030e15f44ea8144823b01346df40db8c2a07940a88c6b246e2dc43d5887b09d2138c29984751d96050c38f40158002003400a8fbb03763ee400487bd1f6e047463381e902e23e4200ac049002a036c08ec8b50c2a018c8de40158002047400085cf10b6048c45a861502b207348d381d7097e0f6c7ee81b3002a4742091c16d23790476006919b01ab01a48d440a984b20f0202cc8170c3a1c6402c8710802b005400d40698f7a0022033c1b1105e2a9a00dc00d0416357476e829f05ca0bc200ac20b0389000600d80691eaa005400082171eba184c08488311e01006e000806700aa006c02680491ef9006e10b801500f21fbc0998fbf203a093c00d81a70876357c8df40678002085c034813a8003000405480d5002a2af40cf806681ab02a40008069233641dc7db91a3009205548d2801f03a1019e21188f10782136c16185dd1bba1cbc200840700ce4932054c069015201240428fb6815301a404280888057117c9429323005602a2041c42300c223c409183c080ef00e422f93231f1e047412485ab10761ad4098400195ae01a4000802700ee00540bc804d0092319c7e28fbb1efa02d410b80d51f223efc0418fc282f3000410b815900bd01de03b81d281ab116406a80088177466c6168fb6800302fc05d8015000206ec0848f7d018a00540cf40018176031400080ba82cf22d48d640018092000442d8839002a00740bc8167031a46f430a8109033e40620b3c16723a105e600a91b30c2a04240cf9016817702ec3788069035504ee0f381d2817701a48d380690c2a074a042c42302f101a609d806902fe085c0428fbf0c2606540208f9924a63df2042c2170092009c03c80010176216c41791b7010a2e020bfcfb90092000410391a902fe3b0a09dc06903da06ec7c68fb9004e3eec25f813b00823df209dc02702763eea0f6c06901b6085c0ac812481b7059c8d9406981b6081c03441e582a2132440d40db81b63bd406d8c2d021b18547b140db821a06ec060406981b63d6406d806903ca3bd425f81b11d850796778804902aa068c78b40db81b604347dd40db80d20f740eb8f8d07ba075c02481b1126620bc2778adb075a12e40aa82ea80d301a48de861503c901a6034861501b501a60f68069185a3bd20f7c45f0095036e0e680db1ec507b66168f8c821b012408641e5985a3eea0f1c55d264507860fa81b483b700748f741d580922fda0dfc4bd07b6224c21d880e836301242e7415d809205720c4ccb10b6a4c9a017c935191200ba0b2c1fb02c905060849016821f042480c40f7a35a25b487840f5804e062206aca9701ed01ce06a8072817b) (ReplayFast.packedGroup 6 0x408c8d9824f1c6d00ae012865b0aa2062433c802e804b0014991855103dd007e30a87e92389002633d800f0c2a000c000801f00123d047b38f1900c201141498f710196053a00fc61501e6469a007c61500060004086801f001e44ec134806c801f007c30a8613001e36e48f48025003601340318e7c801f185400f8217005600e421181dd001e1314938811d07820f6425c802d207202bc7c2402d80f21fbc30a824f0ed247fc0d4802c8073185401582172056477c8ec80390bfa10ac33c843b0a6249ac0ed91ed0202422201cc04d0c2a3f2405c80af23c600e40bd812b23dd00ae09a82691f9202bc02491e300f21fbc03b4025a3d209a481f401f82b2000430a802b003e46f401c8217039a12fc75386152366408c012804d02564742015d14b00da3a9c831401f8c2a46f40d987bd015e00840dd40098c2606ba001c6150012000c00f802b0066081c872403382b64582015d18b21da00cc06e401f80061854004801f00563d4c0d6917880570024001801f00563d140db8f2c80570024001801f005606dc8ae402b835a438a00fc61500561ef4010861500863ed402482172302007c0d1801d2331007e30a9197007a007c8094043817e010c00f803b21d5010e802803d874e125c05c906b1d8500ae7a98f2d017e00ec7a781971dfd000e001802b001218540b59075017e00f424b8e7320e23b0c00f8bc31fad00f610b906880574574004802b0012108c942800303ba06b477980351dfd00ae10b915e8007002410b8615000645840bb803d00563d1c079916c807b465c55e9174805719ec0158f5322f20184090402b957a156c404906726463ebc80384ad0fca30d431a806c8007000c8b08245001b18548b540038012085c30a80032302081c8bd40038c2a00240018f53040e3d22001c61500064a142089323009e00348c583ed03922fdc8c1400d8ab645aa001c6150006404c103900a80071854001916101ae081c8564003809e085c30a80ed001a000c27c802b000a41ca001c1910006013c0588bf912661e643d9843b07b203e420781190a6200f408a80a7044e0242006c191159202c441c87b3001a0f3407c843b0816103c2088531196a037c094400d81da085c27c800d0057462c0aa8152801b001410391988013011c3098615232a010c8c2805122e61ef4015802100123ecc006906f223208e476187e7186a076492c919080a3184c0218615232a0bdc21184c5033100ae25c84bd0055010e3098615232a2af48b9855b02b643a40278027008645f2023c6131e9901160fe81fb1ee1010630a91b2806b0114031403388b6155a018c001026d00b6000913f023647da015c66f2321006e54b80c70b8607ac0324017802e3fb40228f96802f011c0c240158016005c01587bd002a10f4092801b1f1a0084787402b802a002c0138217236e04e47dd80410d86406200dc1fb10fd005e00b80ff00161b0c00b80151f6e08e400d81032029006e00b800b002a3edc04c919f003634a47aa401b802a006c00bc1dd0062015400540158016000400a8017042e10f40c540178002085c00b81dd02e5005e10b800101f6029200ac00102e9002e00b802b0f7a0054005802d235a04e40a580cc805b005c00a808d105a002c0928033202e093c081816101a208cc03d91aa8057002c8d48015023646cc050878500563ee4016816301ed00b600591a9002e005405087e702ee00b2019c1351f7100b68d7811b236600040569079178a07640f2806b235500ae00a80a10f0a002c08d91b3047204e408181a1235a02740f19016803f12f492540158002448c005c017005a002c00a801f00620e9c020807d190a063c80c80cb00563f6200fcc8500b607d400f808d00661db41ec876e806701f47ac8d9d1e1d007e0928c851f76032c02d8fbd03ea3e3425f8b7111b60f6497b8fc2802b005c0058015003e0704642401f8ce2023494080d90aba4bd425b84b909c22d3401983cc802b005c016800b00fa00d400a807d0142023464280c90196016c0fa90f51e5e1db41ec83f903be007a00ac01501b201cc09a80211eba3c7c0828f60806b005c016807d001619c424b80a1024a321406480cb00b6319c61f80b303ea017402b8106806710446c4401fa502325c5af400b802e00b400f8051011a20b43d7811b006a00cc119805300e22d344b5841100b2002c040804102d23f6451780ea80a700b400b8035006608cc00f80a10bfa10ac33c82430b52219c0c980c921e900d600f8051011a20b408d803500e22d345b8896b08220f64942805900161db40f0805280b301c47ac8f0f1ec6036c7af4035803e025c91e808d0f5e028408d816300fa01640108035019243f487c84c90f96079202cc0c91e5d00d63de80c918e5007e00f80308067025c91e8103038d00c602081bc803f046c018801f024a01c47e28fc11f1a036c7dd403198ce321200fc08b241a025c91e808d105a1ebc000855d00e64c8c0928fc11f1a00c47c88fbf0e7e2a9c26492ed006603a408280ab03ee08dc00f402d80020064036808b241a001c03b80348057023442c805f097e016c5b88fdd03ea0f6401592f700423c22015c0211e0d007e155809a802f005c07f8041002e07740de4017802e00ac00f8921233601640278c8100923edc03e802d1ea9016608d80590396057c7db813502de))) (q (ReplayFast.packedGroup 5 0x142005c015001212fc008800100563e2a004c00f2222000c88a802d20a5001600e802f000a00cc00d915d001240145ca906480130014017801d00123eb411c821700fe4592004c033003645743619065200a02e409f400580064584004800521c2009c02781dd00163eb2004c00522ba4384013853b009e00dc00b8043007a00e43e388c7047212fc0a385d3002500160048031000a438c7178e2b003e008c25c84bd0cde459a002c1dd1f5a007411c8217000a003400e8831004100760128045009a00740174025809a00bc83281dd08463eb40248239006a0094802802922cd00be0019160804f0bf4870402180fe4012006c00f22c9000e01d8021001a009c001910f22ba00dc0088fad005e30c48704021801e05dc006915d006e1f9c0e780411e86008401f400d801e0032023c001002200ac7d74045801e457201dc027009900be01792191896219c2ae843b08220f3401d84e109720112012c02525d9011602584b0803b011c8b38045003a45a2018c03100563ed2018c053230200c40ee917880a707748bc802100823d4a010c04b004100c6013918b0062009c078918a807f003c01f404b80a6125c007804a80a7003c029801f01b2039c8704053801e4582028c00122c1012e4908050806700cc00281b722ba3314208804b017e459a019c005006501468b087bd22b90136007915e809712f401d400b8472010a001c0030015011e0018c1c808b000c0dc4043800601d2020c003018100f600192368077000c5a6403980062cca00bc003011d004e00186fe801b2af40968423018a00342f88013027a1ce41c6833705a2188a009c0030846219c0ee9285002d003600980c5001a108c0968a6d0b86024a009c0030846219c07980c5004e18a4030808321ce004c046811f1f6201847d9403780060282003d005009a001a018c00310e100be001808a805b12fc00a402b8092001a00bc01700bd009691e8003012d007e001808c802b000c3fb400f80060052006c0c7006d0026027800780be000e001800d000e000c1039160800f001c004800322be05540d191688013000c10b8008800f001c001804d009e01240078f7b1f2e00ec0be400f8006334c2fe800f08be3fb2003c003000e1854026801f026a404a00fc0030c2a01247da40038006000408b40038006046c0ac821700fa0102007c61321d100263099164800f184c30a9194800b0004003400380060004003800f000a18540bb91ce800b003c01386150c26000c0008009000a45540368031026a4a140128fab082207548a8400582b219ec01386150002007c00280250056012c21d802d009a408a016c65b0162) (q (ReplayFast.packedGroup 1 0x400791188003000410b804c80070214001400180020024005806c8003002400080070017232c00140098006021400c40038012011c004800b0006) (ReplayFast.packedGroup 0 0x3c002800301f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39085 : (runProg 6 (evenMask 217) (s39085,get4 s39085 0) p39085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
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
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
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
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h108 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s39085 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3522,Z7091,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1005,Z4442,Z7829,Z1005⟩,⟨(R Z1869 u108 108),Z5240,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2672,(R Z6228 u74 74),Z2672,Z2672⟩⟩,⟨⟨(R Z298 u69 69),Z3764,(R (R (R Z7245 u25 25) u74 74) u89 89),(R Z298 u69 69)⟩,⟨(R u96 Z1236 96),Z4706,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5521,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z6426 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z542,Z3995,Z7446,Z542⟩,⟨Z1502,Z4910,Z1502,Z1502⟩,⟨Z2226,Z5767,Z2226,Z2226⟩,⟨(R Z3131 u57 57),(R (R Z6737 u25 25) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z705,Z4206,(R Z7604 u83 83),Z705⟩,⟨(R u96 Z1643 96),Z5077,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6062,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3618,(R (R Z7126 u25 25) u89 89),Z161⟩,⟨(R u21 Z1050 21),Z4506,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u101 Z1955 101),Z5265,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6284,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3829,(R (R (R Z7321 u25 25) u83 83) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4742,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5550,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2997 u114 114),(R (R Z6520 u25 25) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z590,Z4051,(R (R Z7512 u25 25) u89 89),Z590⟩,⟨(R u32 Z1533 32),Z4930,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),Z5870,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3180 u54 54),Z6769,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z745,Z4266,(R (R Z7693 u25 25) u89 89),Z745⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2409 48),(R Z6104 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,Z6944,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3658,(R Z7174 u74 74),(R Z191 u67 67)⟩,⟨(R u118 Z1139 118),Z4566,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1997,Z5306,Z1997,Z1997⟩,⟨Z2823,Z6324,Z2823,Z2823⟩⟩,⟨⟨Z382,Z3864,Z7358,Z382⟩,⟨(R (R Z1412 u83 83) u89 89),Z4775,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2146,Z5586,Z2146,Z2146⟩,⟨Z3037,Z6565,Z3037,Z3037⟩⟩,⟨⟨Z638,Z4110,Z7537,Z638⟩,⟨(R u32 Z1575 32),Z5001,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2319 u37 37),Z5973,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3228,Z6805,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4326,(R (R Z7720 u25 25) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5182,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2460 48),Z6146,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,(R (R Z6989 u25 25) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z267,Z3715,(R Z7213 u74 74),Z267⟩,⟨(R Z1199 u83 83),Z4642,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2020,Z5393,Z2020,Z2020⟩,⟨Z2872,Z6373,Z2872,Z2872⟩⟩,⟨⟨Z475,Z3884,(R (R (R Z7412 u25 25) u83 83) u89 89),Z475⟩,⟨(R u96 Z1450 96),Z4858,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5706,Z2189,Z2189⟩,⟨Z3080,Z6660,Z3080,Z3080⟩⟩,⟨⟨(R Z666 u69 69),Z4155,(R (R (R Z7581 u25 25) u83 83) u89 89),(R Z666 u69 69)⟩,⟨(R u96 Z1607 96),Z5057,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u101 Z2341 101),Z6022,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6837 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z926,Z4386,Z7757,Z926⟩,⟨Z1834,Z5212,Z1834,Z1834⟩,⟨(R u112 Z2480 112),(R (R Z6183 u74 74) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,(R (R Z7057 u25 25) u89 89),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3533,(R Z7098 u83 83),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1015,Z4458,Z1015,Z1015⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5250,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6234,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z308,Z3771,(R Z7256 u74 74),Z308⟩,⟨(R u96 Z1244 96),Z4719,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5532,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6440 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z550,Z4010,Z7454,Z550⟩,⟨(R Z1515 u89 89),Z4915,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2230,Z5816,Z2230,Z2230⟩,⟨Z3137,Z6746,Z3137,Z3137⟩⟩,⟨⟨(R Z720 u74 74),Z4218,(R Z7616 u83 83),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),Z5091,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6068,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R Z6903 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z179,Z3633,Z7133,Z179⟩,⟨(R u21 Z1058 21),Z4526,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1959 101),Z5272,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2787,Z6294,Z2787,Z2787⟩⟩,⟨⟨Z354,Z3842,(R Z7328 u83 83),Z354⟩,⟨Z1369,Z4749,Z1369,Z1369⟩,⟨Z2119,Z5567,Z2119,Z2119⟩,⟨Z3006,(R (R Z6526 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4066,(R (R Z7518 u25 25) u89 89),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1547 96),Z4936,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z5879,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3189 118),Z6777,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z749,Z4282,(R (R Z7698 u25 25) u89 89),Z749⟩,⟨Z1723,Z5141,Z1723,Z1723⟩,⟨(R u112 Z2429 112),Z6115,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,Z6955,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3675,(R (R (R Z7191 u25 25) u74 74) u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1148,Z4586,Z1148,Z1148⟩,⟨(R u101 Z2004 101),Z5336,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6342,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z391,Z3872,Z7368,Z391⟩,⟨(R u32 Z1419 32),Z4782,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,Z5642,Z2156,Z2156⟩,⟨(R Z3047 u115 115),Z6580,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z644 u9 9),Z4123,Z7549,(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5014,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2328,(R (R Z5986 u25 25) u89 89),Z2328,Z2328⟩,⟨Z3235,(R Z6811 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4338,(R (R Z7728 u25 25) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5186,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2465 48),Z6156,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3451,Z7000,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z284,Z3724,(R (R Z7218 u74 74) u83 83),Z284⟩,⟨(R u32 Z1206 32),Z4658,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2028,Z5414,Z2028,Z2028⟩,⟨Z2885,Z6385,Z2885,Z2885⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3951,(R Z7419 u83 83),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z4862,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z5720,Z2200,Z2200⟩,⟨(R Z3099 u108 108),Z6694,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z671,Z4167,(R (R (R Z7586 u25 25) u83 83) u89 89),Z671⟩,⟨(R u32 Z1629 32),Z5061,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6034 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6850,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z933 u114 114),Z4398,Z7765,(R Z933 u114 114)⟩,⟨Z1844,Z5217,Z1844,Z1844⟩,⟨(R u49 Z2500 49),(R Z6193 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3498,Z7066,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3579,(R Z7105 u83 83),(R u65 Z67 65)⟩,⟨(R Z1037 u83 83),Z4474,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1924,Z5257,Z1924,Z1924⟩,⟨(R u49 Z2692 49),(R Z6244 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z321 u3 3),Z3794,(R Z7290 u74 74),(R Z321 u3 3)⟩,⟨Z1324,Z4733,Z1324,Z1324⟩,⟨(R u112 Z2074 112),Z5537,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,(R (R Z6494 u25 25) u89 89),Z2982,Z2982⟩⟩,⟨⟨(R Z560 u67 67),Z4022,(R Z7491 u83 83),(R Z560 u67 67)⟩,⟨Z1519,Z4921,Z1519,Z1519⟩,⟨Z2235,Z5837,Z2235,Z2235⟩,⟨(R Z3152 u117 117),(R Z6754 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z735,Z4234,(R Z7627 u83 83),Z735⟩,⟨(R u96 Z1651 96),Z5108,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3341,(R (R Z6921 u25 25) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z183,Z3642,Z7143,Z183⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4538,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u118 Z1966 118),Z5287,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2796,(R (R Z6305 u25 25) u89 89),Z2796,Z2796⟩⟩,⟨⟨Z360,Z3855,(R (R Z7344 u25 25) u89 89),Z360⟩,⟨Z1385,Z4762,Z1385,Z1385⟩,⟨(R Z2131 u97 97),Z5571,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6534,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z620,Z4082,Z7524,Z620⟩,⟨(R u96 Z1557 96),Z4946,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z5951,Z2295,Z2295⟩,⟨(R u118 Z3193 118),Z6790,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z768,Z4298,(R (R Z7703 u25 25) u89 89),Z768⟩,⟨Z1749,Z5146,Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R Z6120 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3420,(R Z6965 u83 83),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z247,Z3684,(R Z7200 u74 74),Z247⟩,⟨(R u21 Z1161 21),Z4606,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2010,Z5362,Z2010,Z2010⟩,⟨(R Z2861 u54 54),(R Z6351 u83 83),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z404,Z3876,Z7393,Z404⟩,⟨(R u32 Z1426 32),Z4814,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z5661,Z2168,Z2168⟩,⟨Z3052,Z6632,Z3052,Z3052⟩⟩,⟨⟨Z650,Z4134,Z7556,Z650⟩,⟨(R u96 Z1599 96),Z5019,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u101 Z2332 101),Z6002,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3250,(R Z6816 u83 83),Z3250,Z3250⟩⟩,⟨⟨Z894,Z4354,(R (R Z7732 u25 25) u89 89),Z894⟩,⟨(R (R Z1812 u97 97) u115 115),Z5196,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2469 48),(R Z6170 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3456,Z7025,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z290,Z3739,(R (R Z7224 u74 74) u83 83),Z290⟩,⟨(R u32 Z1215 32),Z4674,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5453,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),(R (R (R Z6406 u25 25) u83 83) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,Z3975,(R (R Z7435 u25 25) u89 89),Z519⟩,⟨(R u21 Z1474 21),Z4870,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2204,Z5743,Z2204,Z2204⟩,⟨Z3105,(R Z6714 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z679,Z4178,(R Z7591 u83 83),Z679⟩,⟨(R u32 Z1633 32),Z5065,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z6040,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,Z6873,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4414,Z7776,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z5224,Z1850,Z1850⟩,⟨Z2628,(R Z6200 u74 74),Z2628,Z2628⟩,⟨Z3506,Z7072,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3614,(R (R Z7121 u25 25) u89 89),Z141⟩,⟨Z1041,Z4490,Z1041,Z1041⟩,⟨(R Z1950 u54 54),Z5261,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2775 118),Z6260,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z335,Z3825,Z7311,Z335⟩,⟨Z1333,Z4737,Z1333,Z1333⟩,⟨Z2084,Z5541,Z2084,Z2084⟩,⟨Z2991,(R (R Z6508 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z565,Z4038,(R Z7497 u83 83),Z565⟩,⟨(R u32 Z1523 32),Z4926,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2239 u108 108),Z5861,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3156 u117 117),(R Z6763 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z739,Z4250,(R Z7632 u83 83),Z739⟩,⟨(R u96 Z1655 96),Z5122,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6092,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R (R Z6935 u25 25) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3651,Z7162,Z187⟩,⟨(R u21 Z1101 21),Z4551,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u118 Z1970 118),Z5302,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2810 u51 51),Z6310,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z377,Z3860,(R (R Z7351 u25 25) u89 89),Z377⟩,⟨(R (R Z1408 u83 83) u89 89),Z4770,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2136,Z5581,Z2136,Z2136⟩,⟨Z3029,Z6548,Z3029,Z3029⟩⟩,⟨⟨Z628,Z4094,Z7529,Z628⟩,⟨(R u96 Z1561 96),Z4981,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,(R Z5962 u74 74),Z2311,Z2311⟩,⟨Z3207,Z6797,Z3207,Z3207⟩⟩,⟨⟨Z775,Z4314,(R (R Z7715 u25 25) u89 89),Z775⟩,⟨(R (R Z1759 u97 97) u114 114),Z5160,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z6132,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R (R Z6983 u25 25) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z257,Z3704,(R Z7208 u74 74),Z257⟩,⟨(R (R Z1195 u83 83) u85 85),Z4622,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u101 Z2016 101),Z5378,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2866 u54 54),Z6361,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,Z7401,(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),Z4828,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5695,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3074,Z6648,Z3074,Z3074⟩⟩,⟨⟨Z657,Z4146,Z7565,Z657⟩,⟨(R u96 Z1603 96),Z5046,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2337,Z6008,Z2337,Z2337⟩,⟨Z3260,(R (R Z6832 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4370,Z7740,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5203,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z6177 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3464,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3760,(R (R (R Z7239 u25 25) u74 74) u89 89),(R Z294 u69 69)⟩,⟨(R u32 Z1221 32),Z4690,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5510,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2942 u89 89),(R Z6414 u83 83),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3986,(R (R Z7441 u25 25) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1481 21),Z4905,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2209,Z5749,Z2209,Z2209⟩,⟨Z3115,Z6732,Z3115,Z3115⟩⟩,⟨⟨Z693,Z4194,(R Z7596 u83 83),Z693⟩,⟨(R u32 Z1638 32),Z5069,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),(R Z6050 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨Z991,Z4427,Z7792,Z991⟩,⟨Z1863,Z5231,Z1863,Z1863⟩,⟨Z2648,(R Z6212 u74 74),Z2648,Z2648⟩,⟨Z3515,(R Z7082 u83 83),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7093,(R u65 Z21 65)⟩,⟨Z1008,Z4446,Z7838,Z1008⟩,⟨(R Z1870 u108 108),Z5241,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2673,(R Z6229 u74 74),Z2673,Z2673⟩⟩,⟨⟨Z299,Z3765,(R (R (R Z7246 u25 25) u74 74) u89 89),Z299⟩,⟨(R u96 Z1238 96),Z4710,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5526,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z6428 u83 83),Z2965,Z2965⟩⟩,⟨⟨Z544,Z3998,Z7447,Z544⟩,⟨Z1508,Z4911,Z1508,Z1508⟩,⟨Z2227,Z5785,Z2227,Z2227⟩,⟨Z3132,Z6738,Z3132,Z3132⟩⟩,⟨⟨Z707,Z4210,(R Z7612 u83 83),Z707⟩,⟨(R u96 Z1644 96),Z5078,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6064,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3327,Z6899,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3619,(R (R Z7127 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1052 21),Z4510,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5266,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6288,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3830,(R Z7323 u83 83),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4744,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2110,Z5559,Z2110,Z2110⟩,⟨(R Z2998 u114 114),(R (R Z6521 u25 25) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z591,Z4054,(R (R Z7513 u25 25) u89 89),Z591⟩,⟨(R u32 Z1534 32),Z4931,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),Z5871,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,Z6770,Z3181,Z3181⟩⟩,⟨⟨Z746,Z4270,(R (R Z7694 u25 25) u89 89),Z746⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),Z6108,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,(R (R Z6948 u25 25) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3660,(R (R (R Z7177 u25 25) u74 74) u89 89),(R Z192 u67 67)⟩,⟨(R u118 Z1140 118),Z4574,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1999 u37 37),Z5309,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2833,Z6328,Z2833,Z2833⟩⟩,⟨⟨Z383,Z3866,Z7363,Z383⟩,⟨Z1413,Z4777,Z1413,Z1413⟩,⟨Z2153,Z5597,Z2153,Z2153⟩,⟨Z3041,Z6566,Z3041,Z3041⟩⟩,⟨⟨(R Z639 u9 9),Z4114,Z7538,(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z5002,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2320 u37 37),Z5974,(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3232,(R (R (R Z6807 u25 25) u83 83) u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4330,(R (R Z7721 u25 25) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨(R u48 Z2461 48),Z6148,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3445,(R (R Z6990 u25 25) u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3716,(R Z7214 u74 74),(R Z268 u2 2)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4646,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2021,Z5394,Z2021,Z2021⟩,⟨Z2876,Z6374,Z2876,Z2876⟩⟩,⟨⟨Z478,Z3885,(R Z7413 u83 83),Z478⟩,⟨(R u96 Z1451 96),Z4859,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z5707,Z2191,Z2191⟩,⟨Z3082,Z6664,Z3082,Z3082⟩⟩,⟨⟨(R Z668 u69 69),Z4158,(R (R (R Z7582 u25 25) u83 83) u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z5058,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,Z6026,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6838 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z930,Z4387,Z7758,Z930⟩,⟨Z1837,Z5213,Z1837,Z1837⟩,⟨(R u112 Z2484 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3493,Z7059,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7100 u83 83),(R u65 Z62 65)⟩,⟨Z1031,Z4462,Z1031,Z1031⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5253,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6237,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z309,Z3773,(R Z7261 u74 74),Z309⟩,⟨(R u96 Z1245 96),Z4722,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5534,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2973,(R Z6444 u83 83),Z2973,Z2973⟩⟩,⟨⟨Z551,Z4014,Z7457,Z551⟩,⟨(R Z1516 u85 85),Z4916,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2231,Z5820,Z2231,Z2231⟩,⟨Z3141,(R Z6750 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z721,Z4222,(R Z7617 u83 83),Z721⟩,⟨(R u96 Z1648 96),Z5097,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6074,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R (R Z6904 u74 74) u83 83),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z180,Z3635,Z7136,Z180⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4530,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5279,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2789,(R Z6297 u83 83),Z2789,Z2789⟩⟩,⟨⟨Z356,Z3848,(R Z7330 u83 83),Z356⟩,⟨Z1377,Z4751,Z1377,Z1377⟩,⟨Z2121,Z5568,Z2121,Z2121⟩,⟨Z3009,(R (R Z6528 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z616 u108 108),Z4070,(R (R Z7519 u25 25) u89 89),(R Z616 u108 108)⟩,⟨(R u96 Z1548 96),Z4940,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),(R Z5887 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3190,Z6779,Z3190,Z3190⟩⟩,⟨⟨Z761,Z4286,(R (R Z7699 u25 25) u89 89),Z761⟩,⟨(R (R Z1735 u2 2) u50 50),Z5143,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2430 112),Z6116,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3412,Z6958,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3677,(R Z7192 u74 74),(R u1 Z205 1)⟩,⟨(R u21 Z1149 21),Z4594,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z2006 101),Z5337,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2838 u115 115),Z6348,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z392,Z3873,Z7379,Z392⟩,⟨(R u32 Z1420 32),Z4789,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2159,Z5649,Z2159,Z2159⟩,⟨(R Z3049 u115 115),Z6588,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z645,Z4126,Z7551,Z645⟩,⟨(R u32 Z1580 32),Z5015,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u101 Z2329 101),Z5990,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3236,(R Z6812 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4342,(R (R Z7729 u25 25) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5189,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z6160,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,Z7002,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z287,Z3733,(R (R Z7220 u74 74) u83 83),Z287⟩,⟨(R u32 Z1209 32),Z4662,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,Z5416,Z2030,Z2030⟩,⟨Z2891,Z6390,Z2891,Z2891⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3967,(R Z7420 u83 83),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z4863,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z5727,Z2201,Z2201⟩,⟨(R Z3101 u108 108),Z6696,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z676,Z4170,(R (R (R Z7587 u25 25) u83 83) u89 89),Z676⟩,⟨(R u32 Z1630 32),Z5062,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),(R Z6035 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6852,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z934 u114 114),Z4402,Z7766,(R Z934 u114 114)⟩,⟨Z1845,Z5220,Z1845,Z1845⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6194 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3500,Z7068,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7106 u83 83),(R u65 Z68 65)⟩,⟨(R Z1038 u83 83),Z4478,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5258,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z6250 u25 25) u89 89),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨(R Z323 u3 3),Z3799,(R (R Z7296 u25 25) u89 89),(R Z323 u3 3)⟩,⟨Z1327,Z4734,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z5538,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,(R (R Z6496 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z562 u67 67),Z4026,(R Z7492 u83 83),(R Z562 u67 67)⟩,⟨(R u32 Z1520 32),Z4922,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2236 u108 108),Z5849,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3153 u117 117),(R Z6755 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z736,Z4238,(R Z7628 u83 83),Z736⟩,⟨(R u96 Z1652 96),Z5110,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6085,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3351,Z6930,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3644,Z7154,Z184⟩,⟨Z1095,Z4542,Z1095,Z1095⟩,⟨(R u118 Z1967 118),Z5293,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2797,(R (R Z6306 u25 25) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z366,Z3857,(R (R Z7346 u25 25) u89 89),Z366⟩,⟨Z1396,Z4763,Z1396,Z1396⟩,⟨(R Z2133 u97 97),Z5574,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6536,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4083,Z7525,Z621⟩,⟨(R u96 Z1558 96),Z4956,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2301,Z5954,Z2301,Z2301⟩,⟨(R u118 Z3201 118),(R Z6793 u83 83),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z771,Z4302,(R (R Z7704 u25 25) u89 89),Z771⟩,⟨Z1751,Z5147,Z1751,Z1751⟩,⟨(R u112 Z2434 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,(R Z6967 u83 83),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z249,Z3697,(R (R Z7202 u74 74) u83 83),Z249⟩,⟨(R u21 Z1164 21),Z4610,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2013,Z5368,Z2013,Z2013⟩,⟨(R Z2862 u54 54),(R (R Z6357 u25 25) u89 89),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z405,Z3877,Z7394,Z405⟩,⟨(R u32 Z1430 32),Z4816,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z5671,Z2170,Z2170⟩,⟨Z3054,Z6641,Z3054,Z3054⟩⟩,⟨⟨Z651,Z4135,Z7562,Z651⟩,⟨(R u96 Z1600 96),Z5020,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2333,Z6004,Z2333,Z2333⟩,⟨Z3252,(R Z6817 u83 83),Z3252,Z3252⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4358,Z7734,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5197,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6172 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,(R Z7038 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z291,Z3756,(R (R Z7225 u74 74) u83 83),Z291⟩,⟨(R u32 Z1216 32),Z4678,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5459,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),(R (R (R Z6408 u25 25) u83 83) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z522,Z3978,(R (R Z7437 u25 25) u89 89),Z522⟩,⟨(R u21 Z1475 21),Z4900,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2205,Z5744,Z2205,Z2205⟩,⟨Z3108,(R Z6718 u83 83),Z3108,Z3108⟩⟩,⟨⟨Z680,Z4182,(R Z7593 u83 83),Z680⟩,⟨(R u32 Z1634 32),Z5066,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z6042,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,Z6880,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4418,Z7778,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5225,Z1854,Z1854⟩,⟨Z2645,(R Z6205 u74 74),Z2645,Z2645⟩,⟨Z3510,Z7075,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3615,(R (R Z7122 u25 25) u89 89),Z158⟩,⟨(R u21 Z1044 21),Z4494,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1951 101),Z5262,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u118 Z2776 118),Z6270,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z336,Z3826,Z7314,Z336⟩,⟨(R (R Z1354 u74 74) u89 89),Z4738,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2105 u9 9),Z5543,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2993 u114 114),(R (R Z6510 u25 25) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z567,Z4042,(R Z7498 u83 83),Z567⟩,⟨(R u32 Z1530 32),Z4927,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2240 u108 108),Z5862,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3157 u117 117),Z6765,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z740,Z4254,(R (R Z7688 u25 25) u89 89),Z740⟩,⟨(R u96 Z1656 96),Z5126,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6094,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,Z6936,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3652,Z7167,(R Z188 u67 67)⟩,⟨(R Z1121 u54 54),Z4554,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨(R Z2813 u51 51),Z6313,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z378,Z3861,(R (R Z7352 u25 25) u89 89),Z378⟩,⟨(R Z1409 u89 89),Z4771,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2138,Z5582,Z2138,Z2138⟩,⟨Z3031,Z6556,Z3031,Z3031⟩⟩,⟨⟨Z632,Z4098,Z7530,Z632⟩,⟨Z1572,Z4996,Z1572,Z1572⟩,⟨Z2314,(R Z5964 u74 74),Z2314,Z2314⟩,⟨Z3211,Z6800,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4315,(R (R Z7716 u25 25) u89 89),Z777⟩,⟨(R Z1760 u97 97),Z5167,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2456 48),Z6134,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,(R (R Z6985 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3706,(R Z7209 u74 74),Z261⟩,⟨(R (R Z1196 u83 83) u85 85),Z4626,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u101 Z2017 101),Z5379,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u118 Z2867 118),Z6362,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3881,Z7402,(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1444 96),Z4848,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5697,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3075,Z6649,Z3075,Z3075⟩⟩,⟨⟨Z660,Z4147,Z7566,Z660⟩,⟨(R u96 Z1604 96),Z5053,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2338 101),Z6014,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3261,(R (R Z6833 u25 25) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z920,Z4374,Z7750,Z920⟩,⟨Z1821,Z5206,Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R Z6178 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,(R Z7049 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3761,(R (R (R Z7241 u25 25) u74 74) u89 89),(R Z295 u69 69)⟩,⟨(R u96 Z1229 96),Z4694,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5514,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R Z6416 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3990,(R (R Z7442 u25 25) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨Z1482,Z4906,Z1482,Z1482⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨Z3120,Z6733,Z3120,Z3120⟩⟩,⟨⟨Z694,Z4198,(R Z7598 u83 83),Z694⟩,⟨(R u32 Z1639 32),Z5070,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),(R Z6052 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3323,(R Z6888 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z992,Z4430,Z7793,Z992⟩,⟨(R Z1865 u108 108),Z5236,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6221 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3517,(R (R Z7084 u25 25) u89 89),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R (R (R Z7096 u25 25) u83 83) u89 89),(R u65 Z22 65)⟩,⟨Z1010,Z4450,Z1010,Z1010⟩,⟨(R u101 Z1899 101),Z5242,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2674,(R Z6230 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z300,Z3767,(R (R (R Z7247 u25 25) u74 74) u89 89),Z300⟩,⟨(R u96 Z1241 96),Z4714,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5529,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6433 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4002,Z7449,Z545⟩,⟨(R (R Z1513 u85 85) u89 89),Z4912,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2228,Z5787,Z2228,Z2228⟩,⟨Z3134,Z6739,Z3134,Z3134⟩⟩,⟨⟨(R Z718 u74 74),Z4211,(R Z7614 u83 83),(R Z718 u74 74)⟩,⟨(R u96 Z1645 96),Z5083,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6065,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3620,Z7128,(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1056 21),Z4514,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 Z1957 101),Z5267,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6289,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3831,(R Z7325 u83 83),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1359 u74 74),Z4745,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2113,Z5564,Z2113,Z2113⟩,⟨Z2999,(R (R Z6522 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4058,(R (R Z7515 u25 25) u89 89),Z599⟩,⟨(R u32 Z1535 32),Z4932,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),Z5872,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3182 u54 54),Z6773,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z747,Z4274,(R (R Z7695 u25 25) u89 89),Z747⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5139,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2411 48),Z6110,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,Z6949,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3672,(R Z7184 u74 74),(R u1 Z195 1)⟩,⟨(R u118 Z1141 118),Z4578,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z2001 u37 37),Z5312,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6334,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z386,Z3868,Z7364,Z386⟩,⟨(R u32 Z1414 32),Z4778,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2154,Z5601,Z2154,Z2154⟩,⟨Z3044,Z6574,Z3044,Z3044⟩⟩,⟨⟨(R Z640 u9 9),Z4118,Z7546,(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5007,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u101 Z2326 101),(R Z5977 u83 83),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3233,(R Z6808 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4334,(R (R Z7722 u25 25) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5184,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6153,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3446,(R (R Z6991 u25 25) u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3719,(R (R (R (R Z7216 u25 25) u74 74) u83 83) u89 89),(R Z270 u2 2)⟩,⟨Z1201,Z4650,Z1201,Z1201⟩,⟨Z2022,Z5407,Z2022,Z2022⟩,⟨(R u118 Z2878 118),Z6378,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3886,(R Z7416 u83 83),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z4860,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z5712,Z2193,Z2193⟩,⟨Z3087,Z6666,Z3087,Z3087⟩⟩,⟨⟨(R Z669 u69 69),Z4162,(R (R (R Z7584 u25 25) u83 83) u89 89),(R Z669 u69 69)⟩,⟨Z1624,Z5059,Z1624,Z1624⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6842,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z931 u114 114),Z4390,Z7763,(R Z931 u114 114)⟩,⟨Z1840,Z5215,Z1840,Z1840⟩,⟨(R u112 Z2485 112),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,Z7061,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3566,(R Z7101 u83 83),(R u65 Z64 65)⟩,⟨Z1034,Z4466,Z1034,Z1034⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5254,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6238,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z310,Z3774,(R Z7262 u74 74),Z310⟩,⟨(R u96 Z1247 96),Z4726,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z5535,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,(R Z6445 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z557,Z4015,Z7470,Z557⟩,⟨(R (R Z1517 u85 85) u89 89),Z4917,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2232,Z5832,Z2232,Z2232⟩,⟨Z3143,(R (R Z6751 u74 74) u83 83),Z3143,Z3143⟩⟩,⟨⟨(R Z723 u74 74),Z4226,(R Z7619 u83 83),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z5100,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6076,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R (R (R Z6906 u25 25) u74 74) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z181,Z3639,Z7138,Z181⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4534,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u118 Z1962 118),Z5280,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2790,(R Z6298 u83 83),Z2790,Z2790⟩⟩,⟨⟨Z357,Z3852,(R Z7331 u83 83),Z357⟩,⟨Z1380,Z4757,Z1380,Z1380⟩,⟨Z2125,Z5569,Z2125,Z2125⟩,⟨Z3018,(R (R Z6530 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4074,(R (R Z7520 u25 25) u89 89),(R (R Z617 u74 74) u108 108)⟩,⟨(R u96 Z1549 96),Z4942,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),Z5930,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3191,(R Z6780 u83 83),Z3191,Z3191⟩⟩,⟨⟨Z762,Z4290,(R (R Z7701 u25 25) u89 89),Z762⟩,⟨(R (R Z1736 u2 2) u50 50),Z5144,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6118 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3417,(R (R (R Z6960 u25 25) u83 83) u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3680,(R Z7193 u74 74),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1159 21),Z4598,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 Z2007 101),Z5342,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6349 u83 83),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z398,Z3874,Z7381,Z398⟩,⟨(R u32 Z1424 32),Z4799,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z5652,Z2162,Z2162⟩,⟨(R Z3050 u115 115),Z6594,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z647,Z4130,Z7553,Z647⟩,⟨(R u32 Z1581 32),Z5016,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u101 Z2330 101),Z5992,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3248,(R Z6814 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4346,(R (R Z7730 u25 25) u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5192,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),Z6162,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,Z7005,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z288,Z3735,(R (R Z7221 u74 74) u83 83),Z288⟩,⟨(R u32 Z1210 32),Z4666,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z5417,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),Z6392,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z3971,(R Z7422 u83 83),Z512⟩,⟨Z1463,Z4865,Z1463,Z1463⟩,⟨Z2202,Z5731,Z2202,Z2202⟩,⟨(R Z3103 u108 108),Z6710,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z677,Z4171,(R Z7588 u83 83),Z677⟩,⟨(R u32 Z1631 32),Z5063,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),(R Z6036 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6870,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z941,Z4406,Z7767,Z941⟩,⟨Z1847,Z5222,Z1847,Z1847⟩,⟨(R u113 Z2519 113),(R Z6196 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,(R Z7069 u83 83),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3591,(R (R Z7118 u25 25) u89 89),(R u65 Z71 65)⟩,⟨(R Z1039 u83 83),Z4482,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R Z1946 u37 37),Z5259,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z6252 u25 25) u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨(R Z326 u3 3),Z3820,(R Z7307 u83 83),(R Z326 u3 3)⟩,⟨(R Z1328 u25 25),Z4735,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2079,Z5539,Z2079,Z2079⟩,⟨Z2985,(R (R Z6498 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R Z563 u67 67),Z4030,(R Z7494 u83 83),(R Z563 u67 67)⟩,⟨(R u32 Z1521 32),Z4923,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2237 u108 108),Z5852,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3154,(R Z6758 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z737,Z4242,(R Z7629 u83 83),Z737⟩,⟨(R u96 Z1653 96),Z5114,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z6088,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z185,Z3647,Z7159,Z185⟩,⟨(R u21 Z1096 21),Z4546,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1968,Z5298,Z1968,Z1968⟩,⟨Z2801,(R (R Z6307 u25 25) u89 89),Z2801,Z2801⟩⟩,⟨⟨Z374,Z3858,(R (R Z7349 u25 25) u89 89),Z374⟩,⟨Z1405,Z4768,Z1405,Z1405⟩,⟨(R Z2134 u97 97),Z5576,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3026,Z6541,Z3026,Z3026⟩⟩,⟨⟨Z622,Z4086,Z7527,Z622⟩,⟨(R u96 Z1559 96),Z4957,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2302,Z5956,Z2302,Z2302⟩,⟨(R u118 Z3202 118),(R (R Z6795 u25 25) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z773,Z4306,(R (R Z7712 u25 25) u89 89),Z773⟩,⟨Z1753,Z5148,Z1753,Z1753⟩,⟨(R u112 Z2435 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,(R Z6970 u83 83),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z251,Z3699,(R (R (R Z7204 u25 25) u74 74) u89 89),Z251⟩,⟨Z1167,Z4614,Z1167,Z1167⟩,⟨(R u101 Z2014 101),Z5374,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2864 u54 54),(R (R Z6358 u25 25) u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3878,Z7397,(R u65 Z443 65)⟩,⟨(R u32 Z1431 32),Z4819,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z5692,Z2179,Z2179⟩,⟨Z3067,Z6644,Z3067,Z3067⟩⟩,⟨⟨Z654,Z4138,Z7563,Z654⟩,⟨(R u96 Z1601 96),Z5023,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u101 Z2335 101),Z6005,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3254,(R (R Z6829 u25 25) u89 89),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4362,Z7735,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5198,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6174 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3462,(R Z7039 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z292,Z3758,(R (R Z7226 u74 74) u83 83),Z292⟩,⟨(R u32 Z1218 32),Z4682,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5505,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),(R Z6410 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z3979,(R (R Z7438 u25 25) u89 89),Z531⟩,⟨Z1476,Z4903,Z1476,Z1476⟩,⟨Z2206,Z5745,Z2206,Z2206⟩,⟨Z3109,(R (R Z6720 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z690,Z4186,(R Z7594 u83 83),Z690⟩,⟨(R u32 Z1636 32),Z5067,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6046,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,Z6881,Z3319,Z3319⟩⟩,⟨⟨Z989,Z4422,Z7785,Z989⟩,⟨Z1857,Z5229,Z1857,Z1857⟩,⟨Z2646,(R Z6206 u74 74),Z2646,Z2646⟩,⟨Z3512,Z7078,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3616,(R (R Z7124 u25 25) u89 89),Z159⟩,⟨(R u21 Z1045 21),Z4498,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5263,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u118 Z2780 118),Z6272,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z346,Z3827,Z7316,Z346⟩,⟨(R Z1355 u89 89),Z4740,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5547,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2994 u114 114),(R (R Z6512 u25 25) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z586,Z4046,(R Z7499 u83 83),Z586⟩,⟨(R u32 Z1531 32),Z4928,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),Z5865,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z6766 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z741,Z4258,(R (R Z7690 u25 25) u89 89),Z741⟩,⟨(R u96 Z1657 96),Z5127,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6098,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,Z6937,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3654,Z7168,(R Z189 u67 67)⟩,⟨(R u118 Z1134 118),Z4558,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1995,Z5304,Z1995,Z1995⟩,⟨Z2821,Z6314,Z2821,Z2821⟩⟩,⟨⟨Z379,Z3862,Z7353,Z379⟩,⟨(R (R Z1410 u83 83) u89 89),Z4773,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2144,Z5583,Z2144,Z2144⟩,⟨Z3032,Z6557,Z3032,Z3032⟩⟩,⟨⟨Z633,Z4102,Z7532,Z633⟩,⟨(R u32 Z1573 32),Z4998,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2316 u37 37),Z5966,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3222,Z6802,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4318,(R (R Z7717 u25 25) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5173,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z6142,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,(R (R Z6986 u25 25) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3708,(R Z7211 u74 74),Z262⟩,⟨(R (R Z1197 u83 83) u85 85),Z4634,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u101 Z2018 101),Z5380,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u118 Z2869 118),Z6365,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z471,Z3882,Z7407,Z471⟩,⟨(R u96 Z1445 96),Z4852,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5700,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3077,Z6652,Z3077,Z3077⟩⟩,⟨⟨Z663,Z4150,(R (R (R Z7578 u25 25) u83 83) u89 89),Z663⟩,⟨(R u96 Z1605 96),Z5055,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u101 Z2339 101),Z6018,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3262,(R (R Z6835 u25 25) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z921,Z4378,Z7752,Z921⟩,⟨Z1822,Z5208,Z1822,Z1822⟩,⟨(R u112 Z2478 112),(R Z6180 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R Z7050 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3762,(R (R (R Z7242 u25 25) u74 74) u89 89),(R Z296 u69 69)⟩,⟨(R u96 Z1232 96),Z4698,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5517,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z6424 u83 83),Z2958,Z2958⟩⟩,⟨⟨Z539,Z3991,(R (R Z7443 u25 25) u89 89),Z539⟩,⟨(R u21 Z1486 21),Z4907,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2214,Z5764,Z2214,Z2214⟩,⟨Z3121,Z6734,Z3121,Z3121⟩⟩,⟨⟨Z695,Z4199,(R Z7601 u83 83),Z695⟩,⟨(R u32 Z1640 32),Z5071,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3324,(R (R Z6890 u25 25) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z993,Z4434,Z7819,Z993⟩,⟨(R Z1866 u108 108),Z5237,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6224 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3519,Z7088,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7097 u83 83),(R u65 Z31 65)⟩,⟨Z1014,Z4454,Z1014,Z1014⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5247,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6232 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z302,Z3769,(R Z7254 u74 74),Z302⟩,⟨(R u96 Z1242 96),Z4718,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5531,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6436 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4006,Z7450,Z548⟩,⟨(R (R Z1514 u85 85) u89 89),Z4913,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2229,Z5788,Z2229,Z2229⟩,⟨Z3135,Z6742,Z3135,Z3135⟩⟩,⟨⟨(R Z719 u74 74),Z4214,(R Z7615 u83 83),(R Z719 u74 74)⟩,⟨(R u96 Z1646 96),Z5089,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6066,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z6902 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z178,Z3632,Z7130,Z178⟩,⟨(R u21 Z1057 21),Z4522,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5269,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6290,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z353,Z3832,(R Z7326 u83 83),Z353⟩,⟨Z1360,Z4746,Z1360,Z1360⟩,⟨Z2116,Z5565,Z2116,Z2116⟩,⟨Z3005,(R (R Z6524 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4062,(R (R Z7516 u25 25) u89 89),(R (R Z613 u74 74) u108 108)⟩,⟨(R u96 Z1546 96),Z4933,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),Z5875,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3184 u54 54),Z6775,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z748,Z4278,(R (R Z7696 u25 25) u89 89),Z748⟩,⟨Z1712,Z5140,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z6112,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,Z6952,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3674,(R Z7188 u74 74),(R u1 Z199 1)⟩,⟨(R Z1142 u85 85),Z4582,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2002,Z5330,Z2002,Z2002⟩,⟨(R (R Z2835 u115 115) u117 117),Z6340,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z389,Z3869,Z7366,Z389⟩,⟨(R u32 Z1418 32),Z4779,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2155,Z5603,Z2155,Z2155⟩,⟨(R Z3046 u115 115),Z6578,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z643 u9 9),Z4122,Z7548,(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5012,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,(R Z5978 u83 83),Z2327,Z2327⟩,⟨Z3234,(R Z6809 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4335,(R (R Z7727 u25 25) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u3 3),Z5185,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2464 48),Z6155,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3449,Z6992,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3722,(R (R Z7217 u74 74) u83 83),(R Z272 u2 2)⟩,⟨(R u32 Z1203 32),Z4654,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2023,Z5409,Z2023,Z2023⟩,⟨(R u118 Z2882 118),Z6380,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3947,(R Z7417 u83 83),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z4861,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨Z3093,Z6668,Z3093,Z3093⟩⟩,⟨⟨(R Z670 u69 69),Z4166,(R (R (R Z7585 u25 25) u83 83) u89 89),(R Z670 u69 69)⟩,⟨(R u32 Z1628 32),Z5060,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z6032,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6847,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z932 u114 114),Z4394,Z7764,(R Z932 u114 114)⟩,⟨Z1843,Z5216,Z1843,Z1843⟩,⟨(R u112 (R Z2487 u108 108) 112),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,⟨Z3496,Z7064,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7103 u83 83),(R u65 Z65 65)⟩,⟨(R Z1036 u83 83),Z4470,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5255,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2679 u115 115),Z6240,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z320,Z3793,(R Z7272 u74 74),Z320⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5536,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,(R Z6446 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u67 67),Z4018,(R (R (R Z7490 u25 25) u83 83) u89 89),(R Z559 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4920,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2234,Z5834,Z2234,Z2234⟩,⟨Z3147,(R (R (R Z6753 u25 25) u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z724,Z4230,(R Z7621 u83 83),Z724⟩,⟨(R u96 Z1650 96),Z5104,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2399,Z6077,Z2399,Z2399⟩,⟨Z3339,(R Z6914 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z182,Z3641,Z7141,Z182⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4535,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1963,Z5286,Z1963,Z1963⟩,⟨Z2795,(R Z6299 u83 83),Z2795,Z2795⟩⟩,⟨⟨Z359,Z3854,(R (R Z7343 u25 25) u89 89),Z359⟩,⟨(R Z1383 u25 25),Z4758,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2130 u97 97),Z5570,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6532 u25 25) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4078,(R (R Z7521 u25 25) u89 89),Z618⟩,⟨(R u96 Z1556 96),Z4945,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),Z5943,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3192 118),(R (R Z6782 u25 25) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z763,Z4294,(R (R Z7702 u25 25) u89 89),Z763⟩,⟨(R (R Z1737 u2 2) u50 50),Z5145,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6119 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3418,(R Z6961 u83 83),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3682,(R Z7199 u74 74),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1160 21),Z4602,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2009,Z5357,Z2009,Z2009⟩,⟨Z2840,(R Z6350 u83 83),Z2840,Z2840⟩⟩,⟨⟨Z403,Z3875,Z7386,Z403⟩,⟨(R u32 Z1425 32),Z4807,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z5658,Z2167,Z2167⟩,⟨(R Z3051 u115 115),Z6598,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z648,Z4131,Z7555,Z648⟩,⟨(R u32 Z1582 32),Z5017,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2331,Z5994,Z2331,Z2331⟩,⟨Z3249,(R Z6815 u83 83),Z3249,Z3249⟩⟩,⟨⟨Z883,Z4350,(R (R Z7731 u25 25) u89 89),Z883⟩,⟨Z1796,Z5194,Z1796,Z1796⟩,⟨(R u48 Z2468 48),Z6166,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3455,Z7006,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z289,Z3737,(R (R Z7223 u74 74) u83 83),Z289⟩,⟨(R u32 Z1212 32),Z4670,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5432,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),Z6394,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z518,Z3974,(R (R Z7434 u25 25) u89 89),Z518⟩,⟨Z1466,Z4866,Z1466,Z1466⟩,⟨Z2203,Z5733,Z2203,Z2203⟩,⟨(R Z3104 u108 108),Z6712,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z678,Z4174,(R Z7590 u83 83),Z678⟩,⟨(R u32 Z1632 32),Z5064,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z6038,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6872,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4410,Z7768,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z5223,Z1848,Z1848⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z6198 u74 74),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3505,(R (R Z7071 u25 25) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3613,(R (R Z7119 u25 25) u89 89),(R Z87 u74 74)⟩,⟨(R Z1040 u83 83),Z4486,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5260,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2774 118),Z6254,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z334,Z3823,(R (R Z7309 u25 25) u89 89),Z334⟩,⟨(R Z1330 u25 25),Z4736,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨Z2988,(R (R Z6506 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z564 u67 67),Z4034,(R Z7495 u83 83),(R Z564 u67 67)⟩,⟨(R u32 Z1522 32),Z4924,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2238 u108 108),Z5859,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3155 u117 117),(R Z6762 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z738,Z4246,(R Z7631 u83 83),Z738⟩,⟨(R u96 Z1654 96),Z5116,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z6090,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z6933 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z186,Z3649,Z7161,Z186⟩,⟨(R u21 Z1100 21),Z4550,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1969 118),Z5299,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2807,(R (R Z6308 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z375,Z3859,(R (R Z7350 u25 25) u89 89),Z375⟩,⟨(R (R Z1407 u83 83) u89 89),Z4769,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2135 u97 97),Z5580,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3028,Z6542,Z3028,Z3028⟩⟩,⟨⟨Z627,Z4090,Z7528,Z627⟩,⟨(R u96 Z1560 96),Z4973,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2305,Z5958,Z2305,Z2305⟩,⟨(R u118 Z3204 118),Z6796,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z774,Z4310,(R (R Z7714 u25 25) u89 89),Z774⟩,⟨Z1756,Z5152,Z1756,Z1756⟩,⟨(R u112 Z2436 112),Z6130,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3432,(R (R Z6982 u25 25) u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z256,Z3703,(R Z7205 u74 74),Z256⟩,⟨Z1184,Z4618,Z1184,Z1184⟩,⟨(R u101 Z2015 101),Z5377,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2865,(R (R Z6359 u25 25) u89 89),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R (R Z7400 u25 25) u89 89),(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),Z4822,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2183 u108 108),Z5694,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3073,Z6646,Z3073,Z3073⟩⟩,⟨⟨Z656,Z4142,Z7564,Z656⟩,⟨(R u96 Z1602 96),Z5043,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2336 101),Z6006,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3258,(R (R Z6830 u25 25) u89 89),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4366,Z7737,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5202,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6176 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3463,(R (R Z7040 u74 74) u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z293,Z3759,(R (R (R Z7238 u25 25) u74 74) u89 89),Z293⟩,⟨(R u32 Z1219 32),Z4686,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5508,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),(R Z6412 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3982,(R (R Z7440 u25 25) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1480 21),Z4904,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2208,Z5746,Z2208,Z2208⟩,⟨Z3114,Z6725,Z3114,Z3114⟩⟩,⟨⟨Z692,Z4190,(R Z7595 u83 83),Z692⟩,⟨(R u32 Z1637 32),Z5068,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z6048,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,Z6886,Z3320,Z3320⟩⟩,⟨⟨Z990,Z4426,Z7786,Z990⟩,⟨Z1860,Z5230,Z1860,Z1860⟩,⟨Z2647,(R Z6208 u74 74),Z2647,Z2647⟩,⟨Z3514,Z7079,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3617,(R (R Z7125 u25 25) u89 89),Z160⟩,⟨(R u21 Z1046 21),Z4502,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1954 101),Z5264,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6280,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3828,Z7318,(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4741,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5548,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2996 u114 114),(R (R Z6518 u25 25) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z588,Z4050,(R Z7500 u83 83),Z588⟩,⟨(R u32 Z1532 32),Z4929,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),Z5868,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3179 u54 54),(R (R Z6768 u25 25) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z742,Z4262,(R (R Z7691 u25 25) u89 89),Z742⟩,⟨(R u96 Z1658 96),Z5133,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6102 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,Z6939,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3656,Z7169,(R Z190 u67 67)⟩,⟨(R u118 Z1137 118),Z4562,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1996,Z5305,Z1996,Z1996⟩,⟨Z2822,Z6322,Z2822,Z2822⟩⟩,⟨⟨Z380,Z3863,Z7355,Z380⟩,⟨(R Z1411 u83 83),Z4774,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2145,Z5585,Z2145,Z2145⟩,⟨Z3035,Z6560,Z3035,Z3035⟩⟩,⟨⟨Z634,Z4106,Z7533,Z634⟩,⟨(R u32 Z1574 32),Z4999,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,Z5970,Z2318,Z2318⟩,⟨Z3226,Z6804,Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4322,(R (R Z7719 u25 25) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5178,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6144,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R (R Z6988 u25 25) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3710,(R Z7212 u74 74),Z263⟩,⟨(R Z1198 u85 85),Z4638,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2019 101),Z5381,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u118 Z2870 118),Z6366,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z472,Z3883,Z7410,Z472⟩,⟨(R u96 Z1446 96),Z4854,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5704,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3078,Z6658,Z3078,Z3078⟩⟩,⟨⟨(R Z665 u69 69),Z4154,(R (R (R Z7579 u25 25) u83 83) u89 89),(R Z665 u69 69)⟩,⟨(R u96 Z1606 96),Z5056,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z6020,Z2340,Z2340⟩,⟨Z3264,(R (R Z6836 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z923,Z4382,Z7753,Z923⟩,⟨Z1828,Z5211,Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,(R Z7055 u83 83),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3763,(R (R (R Z7244 u25 25) u74 74) u89 89),(R Z297 u69 69)⟩,⟨(R u96 Z1235 96),Z4702,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5520,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z6425 u83 83),Z2959,Z2959⟩⟩,⟨⟨Z541,Z3994,Z7444,Z541⟩,⟨(R Z1489 u25 25),Z4908,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2215,Z5765,Z2215,Z2215⟩,⟨(R Z3130 u57 57),(R Z6735 u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z697,Z4202,(R Z7603 u83 83),Z697⟩,⟨(R u32 Z1642 32),Z5072,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6061,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨Z999,Z4438,Z7822,Z999⟩,⟨(R Z1868 u108 108),Z5239,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2671,(R Z6226 u74 74),Z2671,Z2671⟩,⟨Z3521,Z7089,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39085 ok39085)
