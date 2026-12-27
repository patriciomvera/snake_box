import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17389 : Store4 := (node (node (node (node (node (node (lf 141841429446660) (lf 294924) (lf 141841429446660) (lf 141841429446660)) (lf 1056817) (lf 66528440393833) (lf 9372080980121890029592)) (node (node (lf 10256777044239291973655) (lf 16375513124) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 130855844044998) (lf 3260675) (lf 7600896314765679738910)) (node (node (lf 1324083581899038754) (lf 8707809066472044118084) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 6241869909) (lf 3277107) (lf 9372026973210245202010)) (node (lf 104465954168982) (lf 138554573168844) (lf 3178869) (lf 1318962))) (node (node (node (lf 92919001391241) (lf 294926) (lf 92919001391241) (lf 92919001391241)) (lf 565315) (lf 13946297033705294348346) (lf 9371657643955939688476)) (node (node (lf 10268893321) (lf 14093533234) (lf 10268893321) (lf 10268893321)) (lf 119861130461395) (lf 3244303) (lf 9372026940224896368670)) (node (lf 33538124849165) (lf 6376087583) (lf 3293509) (lf 1098966828892192776)) (node (lf 16711622837) (lf 139654084812974) (lf 3391869) (lf 15972810785))) (node (node (node (lf 43433863667727) (lf 10066739222) (lf 43433863667727) (lf 43433863667727)) (lf 1468216364308684866) (lf 139105067245805) (lf 7822257242551085383708)) (node (node (lf 17044242358287) (lf 127556637229126) (lf 17044242358287) (lf 17044242358287)) (lf 65426780905495) (lf 3522841) (lf 8043618184630142189620)) (node (lf 130854635831471) (lf 1810593) (lf 3293523) (lf 129753177489422)) (node (lf 8389107771) (lf 2007251) (lf 837756396606275614) (lf 1108000967859552338))) (node (node (node (lf 12147990681) (lf 15838576666) (lf 12147990681) (lf 12147990681)) (lf 1679437) (lf 1153061708850118846) (lf 9372026939125384740892)) (node (node (lf 270365) (lf 130857722298476) (lf 270365) (lf 270365)) (lf 5973385241) (lf 3162407) (lf 9150566947541339553850)) (node (lf 1378133375302656034) (lf 16644907176) (lf 3195235) (lf 270362)) (node (lf 4228243487) (lf 69827109511223) (lf 8043492064049366286352) (lf 882780298319003656)))) (node (node (node (node (lf 2483134469) (lf 409612) (lf 2483134469) (lf 2483134469)) (lf 1564833) (lf 113643749955258445145505848) (lf 6641539521041959993372)) (node (node (lf 118208171548823) (lf 13153894438) (lf 118208171548823) (lf 118208171548823)) (lf 7583965257) (lf 3350935) (lf 8855274911780210950174)) (node (lf 26940786663461) (lf 6241820749) (lf 3424565) (lf 10805583884)) (node (lf 3825655833) (lf 1957999) (lf 3342711) (lf 13154394180))) (node (node (node (lf 11275534473) (lf 13288128526) (lf 11275534473) (lf 11275534473)) (lf 46734412161093) (lf 68727732084845) (lf 8043555121041219354652)) (node (node (lf 50031738724379) (lf 16375513138) (lf 50031738724379) (lf 50031738724379)) (lf 119311307530437) (lf 3457297) (lf 9372080988917983051816)) (node (lf 129754989985965) (lf 6375989279) (lf 3260743) (lf 10804822028)) (node (lf 34638576115739) (lf 1974385) (lf 3506557) (lf 16375881844))) (node (node (node (lf 1216014783430770703) (lf 129752439291926) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1753287) (lf 9445872510601273245884) (lf 9150422815860589019164)) (node (node (lf 52228882915343) (lf 135253218738246) (lf 52228882915343) (lf 52228882915343)) (lf 135804250415303) (lf 3375389) (lf 1144014369366540342)) (node (lf 3288719377) (lf 1712289) (lf 3359063) (lf 135250735710222)) (node (lf 4094009373) (lf 2007157) (lf 981886979388497978) (lf 1126027460996972648))) (node (node (node (lf 12080873624) (lf 16778215450) (lf 12080873624) (lf 12080873624)) (lf 12249124504285802504204) (lf 1056889) (lf 6862963501421172195358)) (node (node (lf 1319069) (lf 134156391448686) (lf 1319069) (lf 1319069)) (lf 14564384981) (lf 3309863) (lf 9372026955618059157562)) (node (lf 64324987412517) (lf 8255299691) (lf 3211625) (lf 141303619682330)) (node (lf 12819292319) (lf 1684415537855774774) (lf 9372026932528314974224) (lf 107761266884616)))) (node (node (node (node (lf 13745036271621) (lf 15570108428) (lf 13745036271621) (lf 13745036271621)) (lf 1548449) (lf 9445854497302006923448) (lf 7526983236581629083676)) (node (node (lf 117659959230615) (lf 15972810790) (lf 117659959230615) (lf 117659959230615)) (lf 16174948559) (lf 3514795) (lf 981871586225750046)) (node (lf 57727112224777) (lf 6241755165) (lf 3408193) (lf 137449759055994)) (node (lf 8120639541) (lf 69826438324303) (lf 3449251) (lf 17248600134))) (node (node (node (lf 42333143965709) (lf 16375513102) (lf 42333143965709) (lf 42333143965709)) (lf 11953868503918561476612) (lf 68727732019261) (lf 8043564128240474112028)) (node (node (lf 1270064576834289691) (lf 115461874925636) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 14564368581) (lf 3227927) (lf 9298140892434703007788)) (node (lf 34637770711055) (lf 761945) (lf 3457353) (lf 17247191054)) (node (lf 137451705696443) (lf 111225898279994892218925104) (lf 3408255) (lf 16509837430))) (node (node (node (lf 44531361898505) (lf 137449020801046) (lf 44531361898505) (lf 44531361898505)) (lf 40136939708425) (lf 115457138711704186634747966) (lf 8043699236229295472668)) (node (node (lf 52231030431767) (lf 130855977467986) (lf 52231030431767) (lf 52231030431767)) (lf 135804116066455) (lf 3490077) (lf 9372062982216054931510)) (node (lf 7583703057) (lf 66528037642313) (lf 3318163) (lf 10067386390)) (node (lf 12685058205) (lf 16980549845) (lf 1144052852273938499) (lf 1126035157578367094))) (node (node (node (lf 14228553884) (lf 135247849373732) (lf 14228553884) (lf 14228553884)) (lf 15906480325) (lf 2105593) (lf 8043564129339985739806)) (node (node (lf 319523) (lf 137455329034356) (lf 319523) (lf 319523)) (lf 51133398278171) (lf 3506473) (lf 9372026965513663807564)) (node (lf 134153036562613) (lf 68727060930637) (lf 3285391) (lf 134151224066084)) (node (lf 516157) (lf 140204444672215) (lf 8043483061248158040088) (lf 130851011411976)))) (node (node (node (node (lf 40134926082057) (lf 16778215436) (lf 40134926082057) (lf 40134926082057)) (lf 1450145) (lf 69827377979451) (lf 8043492070646436053020)) (node (node (lf 10330428900450345598984) (lf 107756703334438) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1522263958689046594) (lf 3211529) (lf 8855419026968287068190)) (node (lf 127555698294953) (lf 14832738461) (lf 3522881) (lf 9127075848)) (node (lf 12416639157) (lf 140203907735727) (lf 3187075) (lf 15570108449))) (node (node (node (lf 9887797121271134789636) (lf 10066542614) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1736901) (lf 114852675792889672658419772) (lf 9371765730346996776988)) (node (node (lf 10478164998020239958042) (lf 134153572876356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1761367) (lf 3408153) (lf 9297996778346138517550)) (node (lf 12752126127) (lf 1056849) (lf 3162451) (lf 107762944606222)) (node (lf 16778772667) (lf 9445818464106941382832) (lf 3539327) (lf 17249026170))) (node (node (node (lf 82209907429036952849055752) (lf 13153894426) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14698537165) (lf 140204578889967) (lf 8855419025868775440412)) (node (node (lf 12751995039) (lf 130857453863016) (lf 12751995039) (lf 12751995039)) (lf 5973401685) (lf 3178789) (lf 8043708259921224646714)) (node (lf 16174686381) (lf 1621361843598065704) (lf 3473761) (lf 1071945232067444758)) (node (lf 4228341791) (lf 136905641074869) (lf 6346391609265000529936) (lf 882780298318807048))) (node (node (node (lf 47832447000599) (lf 14093533220) (lf 47832447000599) (lf 47832447000599)) (lf 52232104501263) (lf 3195139) (lf 8043600158137004769310)) (node (node (lf 10773096719422698307588) (lf 9002902928456405270596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 67626072694811) (lf 3359023) (lf 9372026969911710318676)) (node (lf 65424633258023) (lf 139104396091597) (lf 3457393) (lf 2105382)) (node (lf 499769) (lf 17114783927) (lf 8043492068447412797464) (lf 114700))))) (node (node (node (node (node (lf 872488965) (lf 107756703219724) (lf 872488965) (lf 872488965)) (lf 96718788214909369626001440) (lf 66528440393817) (lf 6198817663272125448220)) (node (node (lf 1252047979033067543) (lf 16509747236) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 5436465225) (lf 3293443) (lf 7822257243650597011486)) (node (node (lf 1324087979945549858) (lf 8781596042767016542276) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 6241869901) (lf 3309875) (lf 9372063014101892137072)) (node (lf 135252682408119) (lf 138554573168812) (lf 3211639) (lf 2105394))) (node (node (node (lf 92369178460297) (lf 311310) (lf 92369178460297) (lf 92369178460297)) (lf 581699) (lf 17114833147) (lf 6862945485923151052828)) (node (node (lf 119307280507017) (lf 15570108466) (lf 119307280507017) (lf 119307280507017)) (lf 1744981) (lf 3375377) (lf 9372080983420424912926)) (node (lf 59926403915789) (lf 8523604055) (lf 3342661) (lf 1107974028146950152)) (node (lf 12416524441) (lf 131957436039342) (lf 3416479) (lf 15973228654))) (node (node (node (lf 1215997190170869775) (lf 107762206408726) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 1468220762355195970) (lf 9445872513900345131228) (lf 7896044218846057807900)) (node (node (lf 34636696870935) (lf 129755660517446) (lf 34636696870935) (lf 34636696870935)) (lf 103367511432038939215151126) (lf 3244315) (lf 9372026952319524274228)) (node (lf 15973466287) (lf 2105561) (lf 3342675) (lf 141303216979982)) (node (lf 4094074925) (lf 2056439) (lf 837765192699297838) (lf 1126015366369067090))) (node (node (node (lf 14295474329) (lf 15972810778) (lf 14295474329) (lf 14295474329)) (lf 44535388872717) (lf 2105473) (lf 9372080982320913285148)) (node (node (lf 270361) (lf 134156257230956) (lf 270361) (lf 270361)) (lf 8120901705) (lf 3211559) (lf 9298140900131284402234)) (node (lf 1378133375436873762) (lf 136355549880488) (lf 3228003) (lf 1318938)) (node (lf 8523341871) (lf 66528440148023) (lf 9371765723749927010320) (lf 9127116808)))) (node (node (node (node (lf 4630618117) (lf 13153894412) (lf 4630618117) (lf 4630618117)) (lf 2105535) (lf 113643749955257345633878072) (lf 6715326497336932417564)) (node (node (lf 118209782161559) (lf 13288128550) (lf 118209782161559) (lf 118209782161559)) (lf 5436416017) (lf 3416479) (lf 9150422816960100646942)) (node (lf 22542605918217) (lf 8389369941) (lf 3359031) (lf 10805583886)) (node (lf 8120639543) (lf 69826572574827) (lf 3375481) (lf 17248583748))) (node (node (node (lf 92369178460297) (lf 14093533198) (lf 92369178460297) (lf 92369178460297)) (lf 46734143692805) (lf 68727732084829) (lf 9297933718055750565916)) (node (node (lf 50031738740763) (lf 16509747250) (lf 50031738740763) (lf 50031738740763)) (lf 14564368595) (lf 3490065) (lf 9371765739143089799212)) (node (lf 129754989985965) (lf 8523603999) (lf 3293511) (lf 270348)) (node (lf 67624193450011) (lf 62129856946281) (lf 3539325) (lf 17248977012))) (node (node (node (lf 1187857) (lf 130851950936086) (lf 1187857) (lf 1187857)) (lf 14362984647) (lf 2089087) (lf 9297996768450533867548)) (node (node (lf 52231030431771) (lf 137452242026566) (lf 52231030431771) (lf 52231030431771)) (lf 135804116164807) (lf 3391773) (lf 9371864823832450269238)) (node (lf 3288702993) (lf 1153042465383121056) (lf 3424599) (lf 137449758998542)) (node (lf 8389107757) (lf 68727597867093) (lf 1135024762163740739) (lf 1157559260491448428))) (node (node (node (lf 14228357272) (lf 1071964470836232218) (lf 14228357272) (lf 14228357272)) (lf 14027432133) (lf 1056881) (lf 7527046288075924013086)) (node (node (lf 1319065) (lf 135255903092846) (lf 1319065) (lf 1319065)) (lf 16711885015) (lf 3326247) (lf 9372080998813587701818)) (node (lf 64325524299813) (lf 1630370142700273771) (lf 3342697) (lf 294945)) (node (lf 17114325175) (lf 17114800375) (lf 9372080975723843518480) (lf 108860778528776)))) (node (node (node (node (lf 22541666230281) (lf 15838576652) (lf 22541666230281) (lf 22541666230281)) (lf 2105533) (lf 9445854496202495295672) (lf 7600770212876601507868)) (node (node (lf 963870386419859607) (lf 16375513126) (lf 963870386419859607) (lf 963870386419859607)) (lf 14027448465) (lf 3547567) (lf 8043699237328807100446)) (node (lf 89464347826477860678582280) (lf 8389369885) (lf 3440961) (lf 141296371073032)) (node (lf 3825541145) (lf 69826438324271) (lf 3473785) (lf 14093533217))) (node (node (node (lf 42334217707533) (lf 16509747214) (lf 42334217707533) (lf 42334217707533)) (lf 14228750533) (lf 68727329366109) (lf 8043591149838238384156)) (node (node (lf 1286173) (lf 127556503011396) (lf 1286173) (lf 1286173)) (lf 14832804037) (lf 3277079) (lf 9372026947921477763116)) (node (lf 61026049777679) (lf 761937) (lf 3490121) (lf 270350)) (node (lf 137451705696443) (lf 132507192107241) (lf 3441023) (lf 17248993398))) (node (node (node (lf 44533509398537) (lf 294938) (lf 44533509398537) (lf 44533509398537)) (lf 57729259986953) (lf 115457138711704186634616894) (lf 8043708243428550230044)) (node (node (lf 86441664369572614550765582) (lf 134154512400466) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1108004270019068102) (lf 3359007) (lf 9372080996614564446262)) (node (lf 11879702701) (lf 66528037642281) (lf 3375457) (lf 1044923634303172630)) (node (lf 16980091053) (lf 16980549813) (lf 5829873768000938803216) (lf 74769206706184))) (node (node (node (lf 1237015) (lf 409636) (lf 1237015) (lf 1237015)) (lf 15906611405) (lf 2105585) (lf 6862999530218191224862)) (node (node (lf 417827) (lf 137455463252086) (lf 417827) (lf 417827)) (lf 67626206978075) (lf 3391789) (lf 9372081008709192351820)) (node (lf 1499191) (lf 68727060930605) (lf 3375473) (lf 311329)) (node (lf 516153) (lf 140204444672183) (lf 6346391613663047041048) (lf 134149546344456)))) (node (node (node (node (lf 9740061028098951421956) (lf 945863679390810124) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 2105521) (lf 68727731871803) (lf 8855148809891132719132)) (node (node (lf 10330573028833030774806) (lf 1098987168514752550) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1522266157712302146) (lf 3178765) (lf 9150566932148176764958)) (node (lf 1044936280432255112) (lf 6376087639) (lf 3547567) (lf 88519813251080)) (node (lf 12416639145) (lf 132507191861423) (lf 3219847) (lf 15570575464))) (node (node (node (lf 25840603766799) (lf 10066624534) (lf 25840603766799) (lf 25840603766799)) (lf 14228750533) (lf 114852675792889672658288700) (lf 837755297430192156)) (node (node (lf 10478164998020239958028) (lf 135253084520516) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 65426781003847) (lf 3424537) (lf 9371783754641110941742)) (node (lf 130854635831471) (lf 106390194915959185433296928) (lf 3195219) (lf 108862456250382)) (node (lf 4094124085) (lf 9445818463007429755056) (lf 711654507528044572) (lf 141303082745906))) (node (node (node (lf 114361021759633) (lf 13288128538) (lf 114361021759633) (lf 114361021759633)) (lf 1695949) (lf 1153061709118619886) (lf 9150566931048665137180)) (node (node (lf 104464343359638) (lf 134155988795496) (lf 104464343359638) (lf 104464343359638)) (lf 8120901719) (lf 3195173) (lf 8043735281518988918842)) (node (lf 11879653521) (lf 136905372803241) (lf 3490145) (lf 1098966829831716886)) (node (lf 8523341883) (lf 139104664330421) (lf 6862900443329807499280) (lf 9126920200))) (node (node (node (lf 47832447049751) (lf 15570108452) (lf 47832447049751) (lf 47832447049751)) (lf 61028197523471) (lf 3219847) (lf 9371765731446508404766)) (node (node (lf 10773132748219717271556) (lf 9076689904751377694788) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12765696389844770185242) (lf 3457327) (lf 9372081013107238862932)) (node (lf 65424633258007) (lf 139104396091565) (lf 3482023) (lf 141303082745894)) (node (lf 499761) (lf 16577650871) (lf 9371765728147973521432) (lf 10066509836))))) (node (node (node (node (node (lf 2483101701) (lf 311308) (lf 2483101701) (lf 2483101701)) (lf 1564861) (lf 66528440393785) (lf 6346391615862070296604)) (node (node (lf 1252047979033116695) (lf 16778215460) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 5436465169) (lf 3318163) (lf 7896044219945569435678)) (node (node (lf 1324087980348203042) (lf 9002956971651933814852) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 8389369947) (lf 3326259) (lf 9372081028500401651824)) (node (lf 1107989974287310998) (lf 131957301805228) (lf 3252619) (lf 13153894433))) (node (node (node (lf 10201727113) (lf 409614) (lf 10201727113) (lf 10201727113)) (lf 680003) (lf 1144052860663316666) (lf 8043537106642709839900)) (node (node (lf 32437673631771) (lf 15838576690) (lf 32437673631771) (lf 32437673631771)) (lf 64327135158341) (lf 3408145) (lf 8043618178033072422952)) (node (lf 11068532865974057410572) (lf 6376054815) (lf 3162439) (lf 1125988426656464904)) (node (lf 33539064487963) (lf 1144046262788145326) (lf 3441021) (lf 17248927854))) (node (node (node (lf 1216014782356914191) (lf 108861718052886) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 1468220762757849154) (lf 9445872513900345000124) (lf 8043618171436002656284)) (node (node (lf 52228882915351) (lf 130855172161606) (lf 52228882915351) (lf 52228882915351)) (lf 119311441748167) (lf 3277083) (lf 9372080995515052818484)) (node (lf 3288719405) (lf 1777825) (lf 3391829) (lf 134151224066062)) (node (lf 4094074909) (lf 2023635) (lf 1144009971319988270) (lf 1157554862176436328))) (node (node (node (lf 14295670937) (lf 16375513114) (lf 14295670937) (lf 14295670937)) (lf 51132458639373) (lf 1056895) (lf 6862945487022662680606)) (node (node (lf 270353) (lf 135255768875116) (lf 270353) (lf 270353)) (lf 5973286937) (lf 3227943) (lf 9371927876426256826426)) (node (lf 1482805) (lf 7449976939) (lf 3260771) (lf 2105370)) (node (lf 8523341855) (lf 1684415537923154006) (lf 8043618164838932889616) (lf 882780298319020040)))) (node (node (node (node (lf 4630814725) (lf 13288128524) (lf 4630814725) (lf 4630814725)) (lf 1548473) (lf 136905775554793) (lf 6862900449926877265948)) (node (node (lf 100066162573463) (lf 14093533222) (lf 100066162573463) (lf 100066162573463)) (lf 7583965201) (lf 3449251) (lf 9297996769550045495326)) (node (lf 57727112241189) (lf 6241820701) (lf 3350935) (lf 141302814277665)) (node (lf 3825639465) (lf 69826572574767) (lf 3408249) (lf 13288128545))) (node (node (node (lf 24740152582149) (lf 15570108430) (lf 24740152582149) (lf 24740152582149)) (lf 11953832472922519257092) (lf 68727732084797) (lf 6715398554930970476572)) (node (node (lf 1270046982769180699) (lf 16778215474) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 121510330785989) (lf 3522833) (lf 8043618180232095678508)) (node (lf 1433647) (lf 778333) (lf 3342663) (lf 1318924)) (node (lf 67623924949019) (lf 111225898279995991998988336) (lf 3359103) (lf 16509747233))) (node (node (node (lf 9346855575561) (lf 134150485868566) (lf 9346855575561) (lf 9346855575561)) (lf 48933166964805) (lf 69827243729007) (lf 9371783744745506291740)) (node (node (lf 34636696838159) (lf 127557442535506) (lf 34636696838159) (lf 34636696838159)) (lf 118211661586583) (lf 3440925) (lf 9371900852629469298742)) (node (lf 7583703085) (lf 194620672196642) (lf 3539287) (lf 10066599958)) (node (lf 8389107741) (lf 68727597867061) (lf 1117024657037197379) (lf 1157560360003092588))) (node (node (node (lf 116560313417880) (lf 311332) (lf 116560313417880) (lf 116560313417880)) (lf 15906513101) (lf 2105599) (lf 8043555122140730982430)) (node (node (lf 1319057) (lf 137454926381166) (lf 1319057) (lf 1319057)) (lf 16711885013) (lf 3408169) (lf 1144046255204073544)) (node (lf 11363716799950966136882) (lf 1941613) (lf 3457387) (lf 1318948)) (node (lf 17114325167) (lf 16712130775) (lf 5829873772398985314328) (lf 127552476479496)))) (node (node (node (node (lf 40133852274697) (lf 16375513100) (lf 40133852274697) (lf 40133852274697)) (lf 1515681) (lf 2056315) (lf 7822131141761518780444)) (node (node (lf 117659959279767) (lf 16509747238) (lf 117659959279767) (lf 117659959279767)) (lf 1728595) (lf 3383707) (lf 8043708244528061857822)) (node (lf 89464347826477860678565896) (lf 14832804045) (lf 3473729) (lf 88519812956168)) (node (lf 8120639529) (lf 13503521126143666798638) (lf 3506553) (lf 14094180434))) (node (node (node (lf 42334217805837) (lf 16778215438) (lf 42334217805837) (lf 42334217805837)) (lf 14228750533) (lf 68727329366077) (lf 6863008536317934354460)) (node (node (lf 33537051025421) (lf 129755526299716) (lf 33537051025421) (lf 33537051025421)) (lf 16443416773) (lf 3326231) (lf 9372080991117006307372)) (node (lf 11142328850567662002190) (lf 1056857) (lf 3457357) (lf 1318926)) (node (lf 137451705696443) (lf 9445818464107210014928) (lf 3473791) (lf 16778215457))) (node (node (node (lf 82209907429036952849072140) (lf 311322) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 99135754527527676485877768) (lf 115457138711704186097745982) (lf 8043735265026314502172)) (node (node (lf 10738720918) (lf 135254024044626) (lf 10738720918) (lf 10738720918)) (lf 1108004270019068054) (lf 3408159) (lf 981886979388538938)) (node (lf 11879702697) (lf 66527500509225) (lf 3408225) (lf 1157552657650221078)) (node (lf 4228341815) (lf 139104933028053) (lf 6862891436130552741904) (lf 74769340923912))) (node (node (node (lf 30238650343447) (lf 13153894436) (lf 30238650343447) (lf 30238650343447)) (lf 1062970472298815684) (lf 3162371) (lf 8043591150937750011934)) (node (node (lf 29140078370853) (lf 7748524331441874059332) (lf 29140078370853) (lf 29140078370853)) (lf 52232909905947) (lf 3506477) (lf 9372026966613175435342)) (node (lf 31339772796967) (lf 62129722466349) (lf 3408241) (lf 1318950)) (node (lf 516145) (lf 136905775308983) (lf 6862900447727854010392) (lf 135249057988616)))) (node (node (node (node (lf 9740205143287027277828) (lf 10066509838) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 2105505) (lf 69827243630651) (lf 9150296715071022415900)) (node (node (lf 84628054252200188107210760) (lf 13153894450) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1522266157846519874) (lf 3244301) (lf 9298140884738121613342)) (node (lf 1044936280432255112) (lf 6376087631) (lf 3178821) (lf 1157552656710696968)) (node (lf 16711622839) (lf 140203773255855) (lf 3244411) (lf 15839010924))) (node (node (node (lf 43432789811215) (lf 891795194289356822) (lf 43432789811215) (lf 43432789811215)) (lf 1630279) (lf 114852675792889672121417788) (lf 7527109337371195686940)) (node (node (lf 120958896832669) (lf 137452107808836) (lf 120958896832669) (lf 120958896832669)) (lf 47834326425623) (lf 3473689) (lf 9372080992216517935150)) (node (lf 15973351599) (lf 1810641) (lf 3227987) (lf 115459526115342)) (node (lf 4094124077) (lf 2023669) (lf 837755297094647836) (lf 1157554859760517188))) (node (node (node (lf 936845490254913672) (lf 14093533210) (lf 936845490254913672) (lf 936845490254913672)) (lf 1794253) (lf 1153061709118619838) (lf 9298140883638609985564)) (node (node (lf 1318945) (lf 135255500439656) (lf 1318945) (lf 1318945)) (lf 5973401625) (lf 3260709) (lf 8043744288718243676218)) (node (lf 16174686377) (lf 16644964585) (lf 3514795) (lf 1157559254720086038)) (node (lf 4228309039) (lf 2023543) (lf 7526983229984559317008) (lf 9127018504))) (node (node (node (lf 1252030385236410391) (lf 15838576676) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 14027448519) (lf 3227907) (lf 837756396941819934)) (node (node (lf 10773132750418740527108) (lf 9224263857341322543172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16846119123) (lf 3506479) (lf 9372026971011221946454)) (node (lf 65424633159703) (lf 132507057627309) (lf 3506545) (lf 137449758998566)) (node (lf 466993) (lf 140204310192311) (lf 8043618169236979400728) (lf 2416132108))))) (node (node (node (node (node (lf 4630585349) (lf 107756703236108) (lf 4630585349) (lf 4630585349)) (lf 1564849) (lf 113643749955258445950812216) (lf 6420178592157042720796)) (node (node (lf 100615985504407) (lf 409638) (lf 100615985504407) (lf 100615985504407)) (lf 5436448785) (lf 3326211) (lf 8043618172535514284062)) (node (node (lf 1384489) (lf 9076743947946906239044) (lf 1384489) (lf 1384489)) (lf 6241869853) (lf 3391797) (lf 9372081032898448162936)) (node (lf 3825655861) (lf 138554371571884) (lf 3309943) (lf 13154656324))) (node (node (node (lf 11275468937) (lf 13153894414) (lf 11275468937) (lf 11275468937)) (lf 1613893) (lf 2072701) (lf 6862963500321660567580)) (node (node (lf 50029859676187) (lf 15972810802) (lf 50029859676187) (lf 50029859676187)) (lf 12544308438262711230532) (lf 3440913) (lf 9372026945722454507560)) (node (lf 12617908397) (lf 8523604047) (lf 3211591) (lf 141297310679052)) (node (lf 67624059232283) (lf 139654017433774) (lf 3473789) (lf 16375513121))) (node (node (node (lf 9961593105864873607183) (lf 127553416003606) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 1687751) (lf 9445872513899808129212) (lf 8855274910680699322396)) (node (node (lf 34636696870927) (lf 134153707094086) (lf 34636696870927) (lf 34636696870927)) (lf 119311441748119) (lf 3293467) (lf 8043618185729653817398)) (node (lf 3288719401) (lf 2105553) (lf 3424597) (lf 141303619682318)) (node (lf 8389107765) (lf 2056403) (lf 1135007169977540662) (lf 1157559260223012968))) (node (node (node (lf 14295670941) (lf 16509747226) (lf 14295670941) (lf 14295670941)) (lf 59928551661581) (lf 1056893) (lf 8043537107742221467678)) (node (node (lf 1319071) (lf 137454792163436) (lf 1319071) (lf 1319071)) (lf 8120901657) (lf 3260711) (lf 9298239979323086733370)) (node (lf 31339638579237) (lf 8255283307) (lf 3309923) (lf 141302814277658)) (node (lf 12819292335) (lf 1684412239320891446) (lf 981863889644355600) (lf 9127215112)))) (node (node (node (node (lf 1122313) (lf 14093533196) (lf 1122313) (lf 1122313)) (lf 1548465) (lf 9445854497302812229816) (lf 711654507863588892)) (node (node (lf 117658348617879) (lf 15838576678) (lf 117658348617879) (lf 117658348617879)) (lf 14027448525) (lf 3482023) (lf 9371783745845017919518)) (node (lf 57727112241161) (lf 8389369933) (lf 3375425) (lf 134151224172660)) (node (lf 3825639449) (lf 62129856700463) (lf 3424633) (lf 13288611910))) (node (node (node (lf 24740957921293) (lf 15972810766) (lf 24740957921293) (lf 24740957921293)) (lf 11953868501719538221060) (lf 68727732019293) (lf 6862972507520915324956)) (node (node (lf 1270064576834273307) (lf 108864805060676) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 14295916741) (lf 3211543) (lf 9371864818334892130348)) (node (lf 26941189316623) (lf 778321) (lf 3424585) (lf 134151224066060)) (node (lf 12752224443) (lf 111225898279995991730552880) (lf 3383707) (lf 16510099574))) (node (node (node (lf 44531361898509) (lf 135249997512726) (lf 44531361898509) (lf 44531361898509)) (lf 57729259987013) (lf 69826975227999) (lf 981870486714122268)) (node (node (lf 52228882882575) (lf 129756465823826) (lf 52228882882575) (lf 52228882882575)) (lf 135804116164759) (lf 3473693) (lf 9372026953419035902006)) (node (lf 3288670225) (lf 1908841) (lf 3359067) (lf 10805755926)) (node (lf 12685058221) (lf 1675405039931916340) (lf 1135043453861691459) (lf 1126029660020228204))) (node (node (node (lf 14228553880) (lf 108856349081636) (lf 14228553880) (lf 14228553880)) (lf 14832738501) (lf 2105597) (lf 6862972508620426952734)) (node (node (lf 303139) (lf 135256305746036) (lf 303139) (lf 303139)) (lf 1794139) (lf 3424553) (lf 1144052852273938504)) (node (lf 11363716799950966136868) (lf 68727060930667) (lf 3211631) (lf 141302814277668)) (node (lf 17114325151) (lf 16712130743) (lf 6862891440528599253016) (lf 129751499767816)))) (node (node (node (node (lf 40134926016521) (lf 16509747212) (lf 40134926016521) (lf 40134926016521)) (lf 2105529) (lf 69827377979483) (lf 7895918118056491204636)) (node (node (lf 1253401) (lf 16778215462) (lf 1253401) (lf 1253401)) (lf 50033618231379) (lf 3178761) (lf 8043744273325080887326)) (node (lf 128105521160329) (lf 14832803997) (lf 3506497) (lf 725162012505718792)) (node (lf 8120639513) (lf 140203907735759) (lf 3539321) (lf 17248698450))) (node (node (node (lf 9887797121270329483268) (lf 1071964470836232206) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1671365) (lf 114852675792889672658419804) (lf 8043600157037493141532)) (node (node (lf 51129237069837) (lf 130855037943876) (lf 51129237069837) (lf 51129237069837)) (lf 9003002018649834406084) (lf 3375385) (lf 8043618181331607306286)) (node (lf 91277957943850287122137102) (lf 729121) (lf 3490125) (lf 2105358)) (node (lf 16778756283) (lf 9445818464107209818288) (lf 3506559) (lf 16778535034))) (node (node (node (lf 82209907429036952849072136) (lf 409626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 99135754527527676485861384) (lf 115457138711701987074490430) (lf 8043744272225569259548)) (node (node (lf 104464343359638) (lf 137453047332946) (lf 104464343359638) (lf 104464343359638)) (lf 1108004270018969750) (lf 3490079) (lf 8043699252721969889338)) (node (lf 16174686383) (lf 1621357445551554600) (lf 3440993) (lf 1062938032812687382)) (node (lf 4228341807) (lf 139104933028021) (lf 8043483056850111528976) (lf 9126903816))) (node (node (node (lf 47830836387863) (lf 13288128548) (lf 47830836387863) (lf 47830836387863)) (lf 1695823) (lf 3187075) (lf 6863008537417445982238)) (node (node (lf 10773132750418941878306) (lf 8707755023276515573828) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 67626341195803) (lf 3522861) (lf 9372081009808703979598)) (node (lf 30239992635415) (lf 68726792233005) (lf 3441009) (lf 1056806)) (node (lf 1056831) (lf 17114783959) (lf 7895918115857467949080) (lf 137448081276936)))) (node (node (node (node (lf 9740205152083120300036) (lf 213006) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 9445588753034933305504) (lf 69827243499579) (lf 9297870667660967264284)) (node (node (lf 10330573028833030774792) (lf 13288128562) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 120410953392339) (lf 3211535) (lf 9371927861033094037534)) (node (lf 1417261) (lf 8523604059) (lf 3195205) (lf 1071945231127920648)) (node (lf 12416622761) (lf 139654084813006) (lf 3375485) (lf 17248911468))) (node (node (node (lf 43433863553039) (lf 10066640918) (lf 43433863553039) (lf 43433863553039)) (lf 47834058006599) (lf 114852675792886373586534460) (lf 7600896313666168111132)) (node (node (lf 1302559) (lf 115462009143366) (lf 1302559) (lf 1302559)) (lf 65426781003799) (lf 3490073) (lf 9371765743541136310324)) (node (lf 130854635831471) (lf 2105565) (lf 3277139) (lf 141302814277646)) (node (lf 4094124061) (lf 2056437) (lf 981870486714081308) (lf 945864784204152902))) (node (node (node (lf 936845490254913672) (lf 15570108442) (lf 936845490254913672) (lf 936845490254913672)) (lf 14631420108) (lf 1153061709118554302) (lf 9371927859933582409756)) (node (node (lf 270367) (lf 137454523727976) (lf 270367) (lf 270367)) (lf 8120901717) (lf 3309861) (lf 8855419042361449857082)) (node (lf 1378131176279400482) (lf 16108036264) (lf 3539297) (lf 1125988427595989014)) (node (lf 4228309023) (lf 69827109511255) (lf 7895918111459421437968) (lf 9127100424))) (node (node (node (lf 1252047977422454807) (lf 15972810788) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 16040714439) (lf 3252619) (lf 7527109338470707314718)) (node (node (lf 10846928735012546469922) (lf 8560235113882099269700) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 137453719216338) (lf 3195187) (lf 9372081014206750490710)) (node (lf 93696104730989123407855638) (lf 139104127393965) (lf 3539313) (lf 409633)) (node (lf 1056825) (lf 2039929) (lf 9372026936926361485336) (lf 213004))))))
set_option maxRecDepth 524288 in
private def p17389 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ec1a3821d043600bc02d85e880a3038405d404f88da11cc07084710e0612e402785ff05ce065c04d404f809e1ad4355404f88da11cc1a3821d0436013c2f480a100bd013e236847108e61c0c04486fd05b6155426a846f0e0a0c4c0708463011607cc0c58063010e028435083250676034c028804f0e25022e2c6846d08e611c438180890dfa0b6c045851108de1c140e680e108c6084c10582030d6a101c1f18063010e1a840ec81af0dd1022e239846d03fa053c353846d08e211cc38184630d6a0284284840a811311b423981110d861634288846f0e0a073407084710e06118c1a3821d0436022404586a100c6062c0ef82030d6a0284032805f0df217a416f814f08161a9c284c34f0aed0446236847308e21c0c08882e30dd90446236847108e61c0c0c8846f0e0a0f34231858d081612e436785ff022211bc23684730e0a11c438183cd0a121aae3ae86ab04e914262368473068e087410d80a100be17a401886ab00cd04461a7846d08e211cc381819108de1c141e681cd0626086c10b87270a120284389811d02221a9a367c19101c20b9c04d414d81c60532366c203013a144c25dc59109751b2e28982028d9311cc236834712960e922f1c0e30bc51afe25d8591094d1ad6237846d08e61c14238870307960f3437c80650d85142e2d7850a8d5f0bfc20a843a8d5711cc2368347067e087410d821304ba096c380805b017a254437a85e90cc21a8401e80a70e6118e604f8595097f157425f45fb839a02ea2d1c49101c612fc04f45838902154a2bcc33b09a712ec2c8855689530a8c035448f891e12a2240c5af09a50e0e0938382829b027c0a680ba86e3166c2c1427588de11cc1de838104ea11cc237838106e2019a1bbc48100010dd6050809084eb1eec3e68217041609d21b8c46f08da0ddc1b883750d9a1ad21bbc47308de11b438286cd06ed15de10d821702390dde239846d06e20ddc35944ad856a08ea249c4930959019e2bb80670d9915de033846d08de1bcc23986f10d5e0dcc3cf450981c2142213ac77b0453060c0bc8062829b132c2d184b881a3123c2bc406788de11cc1c0406388da11cc36786c9051211c4368835108de1b4c3de86ab06e6118c0a683b10af2123c2ac85150aee123425d827500c61f2c1e686bf0d9617ec0cb80e304520b8c033809b01a218e23dec0630d9b086c10981288d97018c10d8213025609d4114846d08e61b3c23886d100c611bc36986ab06e61f2c1e687bc84eb11cc238835d08da11cc36784710da21b241a8806308de1b4c1a3833f0f8a0dc436586cd04e91ef603286be8d9b0ad4114c23908da1b3419f834700c611b423786d308e61b3c364822904ea1b2a33dc47308e20d72114c37104521ef22f1c0590b1f129c24684bb013d0346039846f08da1b4c231821d04160c4c0e6833b0406034406b867a8617244c29242b7882a06d2031c46d08e21b4403182e30d91018e4a9847308de0e0423684710da21b4c1a1833f00c60f241e586cd04e20ada031c95506da11b423886d108e61b3c23786d308c6018c31c8313039a256c21f81fd0b42122c2ba83b105121b22031c47312aa0db423684710da21b3c231895d081616342c785950916123424885a10aee12fc03185fb01c6027c00789570bc6071e0a8828d0761018e237846d0da6118c03180610d9a1afc18581c7087d25760cb81910bf6018435f495b839a0c4c205843f0b1a25662d185a092af0d1c10e821b00bd148626f85510a41254e239846f070611b423886d10da6085c1e081cf12a61afa260c4930981255623684710da211cc36783510d91254e1e687aa8a7f0a74293c0010a7e15c424044e1803e138424bc599092d13ae2758527048518ae1ad84128397072c0e081bd0c55072e31381cb0c9525164a280ba929711b44a54951841603624a7c33b08a616b42a941e783ce055409c43bb88e60eea4a6c5110405250e4a1820292970e8414049498926157a4a3c48d0b1d251619d84cb0b461552279c5a309e515162d185448ab712442ad833a8a6f157429b49438a1e16b62d785ac895f166c25745078b46141a29ec0b10a7a130e2c284c2928306b444e4509817605bc26685910a11073e0e781708ef31e0c3c0821e8eeb1dd43bc821e923f247c25744e58092139449fc585094124f615788be88af119422b493b8b46132a49cc46b075e24de10185790af614522a4c5af0a9115862b0834c896715c4259452b8aa214aa23ec47d000124ce48b84c2890b0004241c4850905122624484ea8a4f1224296447b88f6088c293824489c70894499449f8b36127a082c0f109c6041249ac47308da0e7a499c245053a24c6293891f8b3614ea28ec23108ef147423b847588ea0002488c0f1123d1e2e3d582a50f150a6e112829a81fb000448880fc924f03c449345418aa215022b2c565069924be1a6829b0acb1594496c5710a7d24ae112829d02c624a62a085510a05249e0998104924b0434081492381e205e448cc34d1232058a271c4e308f613fc0b14921921e13fa48fc17902c524762b2834c89b3166426c491b82d2058224dc599093524662b285018ae2140248bc58508f92456157823a9227166428e491189b2166423a45638b36149a23fc47f0ac60d32487c59b09c52436078877892170d943cf490981e204120afc0f302bd) (q (ReplayFast.packedGroup 6 0x12122a7c17d1211134e26982028a9705a40af4547854608e21aac3e706aa040a29ac0a10051112e225834c8a6724c414c4531810614be25983768a370a8c14c451982ca058228bc2510485145615d82bf1079144e00280f88a230a64494815e8a1f09dc123450d801203e2284c2a505311416050806a89f7156c2db444b8a820a621f2c44b07c913e61d684f781a21242277c0e112890656145819480c3038c030408b81c2022a275c46712b5033e23380ce88e311c4315418183360602118c2210461102e234840a881311a4204445388ca114a22ac46508a911462328450845f0884117422d844208b2203c469080d10e6233843881f303bc07c42438446090a07dc0ef01f503de07780f680b3039402c405581ca01521d8c46b0761027e071809e8137038c04d409981c6026204ec0e3013910ee233843a887f119c21f443788ce10da21ec46708790eb623583ac89af146c27b44d58aba14ca269c55d09ad0006286800089a3143428244b58a1a12d2263c551098d0dae2bd836a899715ec29a44c98af613ea262c5910a9512ae2b884c4893b161424e44a18b3615a224cc59b093112562cc858086d715b41b5434d8ace0d3219dc55f067512462ac833a891b155c19d448b8aaa0cea243c5530675080e28b8202890714541014001890e000223cc47900010a661128298853b089414e405781ca015a23fc0f3123505860798160820703c408140ff81e203fa080c0f102010916111824481a7037c069414386d2050a088c0e50221071e23581c6839f067c0e7405b81da016a05ec0e901790ee623983b8876f11cc1db43b588e60ed2224c46f0891104e238841288c311b4230441188e21042207c471081d035607380d481b3039c06c445f88da117a22ec46d08b9116e236845a888f11bc223444588de1112221c46f0885118e10185130b2213ba1fdc2030676252428c43cb8a1e080a1d7c2030a3614621d2c0f11249050e1b288e6827b04f4103814286c7088c1b1438f8b5e13e21b1c0f1009d0d1e079892a8687158c27f433f8582091217dc7b30f2e0aec3c8416381e6058a120c22304810b8e487851e85bf11fc2ce42db81e6246215bc001090613a215ac34d0002120c2b342298aca0a7210bc7b30436082c10b82130eea08a43bc42898b3615ba141c6ad08321ac213ac03d007e19c210ec0c10092000448b84a0832b00540a5802f0bc505ae23583ae81b711bc0d083d7081d033e0e6843c819b0cec2c180d28177039401883110175019e07081c9005e02ea032c001126602b2030c19705ce017619d84d30135013e2758102804303940cb82e70b1e015a00bc737004208f4237846d08e21c1c02786ef05120d44171801704aa14c42bd84bd0cf61c3402e8601032e027a02ec46d08de0174362804f08e21c1c3778351002e19ec386871d05120b8c010823d04aa14bc2c8855708c6087410580a100ca018406d87550df6198c35180cf061a0cea02ec017009e11bc23684710e0e1bbc1a8867b0e3a1c3403387c70ede0a241718021047a0954298857b097a14cc2ae851708c608741a3821b041606440b5809f0c02028406d87550d46033402d820302a217aa00bc46f08da1bbc2388473043a0d1c10d8217001e01742f580170d520d7408e40d7832a0452010c46d08de0d1c10d821d004201742f5820b04ea04e4364402188de11b42388707009e00841a886ee804311bc23680210506035a13ac3470436082c13a4283812e08741a3821b00b60092010c46f08da1bbc007821d0416036c35180210c0219ec1418754804311bc236820b043a036c351847308e20ad41b180210bd61cdc237846d0436082c01d81390d790ad6237846d0416087406d86a30e7e1d5406087668507037c237846d08e21c1c171804f06a2118c1a1819700ee1bfc16b83dd0c72102213ac281028211bc23686f7009e1af41c7846f08da1bdc23986bd074a00fc3a1418b8aba12aa088c151051a015206bc0a10c0102e615a823880cf09d4237846d043a0cfc109820b04ba06bc06c80bd0dd6019c331408b862617ec21f85a901131574268405f80be197c32680ab0c41017e02f868f014e1b92043c7650f7206b43c1406788da017c3b24063926e0ec202fc0a9014a1a7a027c213067e08742368473009e02f4330404f88e611b402f870108da11cc105804f00e6087406b86a10642029c2378705039a0c4c07082130172132424a854f05f6105420d81b30dd1017e237846d08e61c140e6831301c2019c03185ff0d6a02e43b484d1092216a402f406380ce11b4239820b009e01cc10e80d70d4211bc38284710e060d0c03b80750dfa018c04380890df1021e0cb82e7039a0c4c0708463042e082c1e580b90996021c0c2406788da11cc105804f00e6087406b86a10426031405286e901161be415b8066811711b4239820b009e01cc10e80d70d42022c2ff80c10d6a097413a8746811711b4239820b009e01cc10e80d70d420d0c03b80750dfa018c044c29f07f60b52043c48b07ba1634203406788de11b42398705039a0c4c07084710e06118c1e582df087616842d285a90916123424885550a8e134419d82a70bf6098c03382590dea0a0c376405f839a0c4c231833f07920f04357404f88da11cc10d8213009e049c359404f88de11b4239870506260384027848b0996) (ReplayFast.packedGroup 6 0xd041088415088e18b423382f705e603b406e80e90692086422b855b069e16541dd8407085a0fec2f780a70baa054432345ef81da039c2ed81510d1107de1a08211082a111c316838d0412117c1c4845d07ba17bc0fb46b581ce03a434580a70c9118b607380e90d7517be07680e9085e029c0f085d50c5e0a341cc8646885f03b407385db051a0a1434483970d010e3607380e901d617bc05385f483ef07d40f981f705ee0bcc07380dd01d20d2410c82e708ae156c1a785950afa0eec2038429075a1a24053864682ff1054104828308be0e2422e83dd0682084422380ed01ce03741a4821901d605fc1dd8593085e1a1c2f286e30bfa1b8436f8467039a065c1738151051a0e3426083af0186026a217c0ed01ce03740d381ab0b32029434d869d0bc210bc34c459381da037407480eb0c8a197432d85d70be219640d381ab085f119c0cb82e702a20a341d7838d8b2e15fc2038429075905fe20a8209050611741ee845f0682084422380e701d20d3c1c681ad034e06ac217817f0a17196c052869a82ff16641ee80ed01ba03a4234819705ce10242c585930b2e142c06883af0d6a115c37580a506520c9406285d70ca6195c0bf8149073a0ff431646eb871203b407385e10bfe052434c83990ce11ad61c480ed01ce1aa405285e10bfe0a1434c83970d291aa61c480ed01d2175c2ff82850cb20e5c329442f8682084420a844701ce03a42fc865d085e1e722fcc0a506261a722ccc0e701d203ac2fc80a50be1115e234819705ce1aa4204438d871203b407380dd01d203ac34385e50dc619142fe86e108ce0c4c0cb82e70812164c2ca80d10bfe1b7c1cb86d906520a142ad42838682084420a844701da039c0748349043203ac02f84650dca105c34385e50dc619142fe832b06260e3422b814b02a2053c0a482830dbe1a9435a815907760d6c1cd86e10daa1b641738015051600f42cc445781d219141a08211082a111c3718313039a039c343832b03ca03ac2fe80ed0bca119406e84570daa0a2c17283fa88af039c343832b03ca03ac2fe80ed0bca11941a2821501ba064c0c48197031e1a9436386e10d821ba436f828d0dd610440d083dd07ea1b6c22b86dd05b213ea375c34f02d61b542be82e50ab51ba61a4821906b60eea1c6c3410422105422380e701d2017c3728417069208641c483b70dbe0e3435a86e78432082409d44d380ae123c24140d380ea062426980d28dcb039c074841f08321af220bc0e701d2105c35dc6bb0d191b4e364852d04811b4607180df057a01fa367c3bf08b906860d083d908251b26078800082a7074c0a981268943128426d46c5854601c2361c225125d11ee23d853a8d7f048c28646b981da03ac01246ab813612ec36546a1839a10ea2b2c56502c5013e1108251009d197e17c829c8bff0544146816a8b1b065c173809d0d7e015a0aac03b03c2034a08dc19b02aa046a271c2f90535086e10d8237062a08e225ac45f07861182239c497003d0ed615e829885230a441da41ef83de0362237c2a300dd11b607980f1110d0f360db842483d707ac22e421b843608e21c1c639087506761f7819c869703cc3c0433781d203ac035402381da03ac011415785220e6c0ab83b885f7021412284b50a59086e1748016842f03c40bb85e884270fbc2ae420b86620cd419b841903b616320c8c191079a101a0dcc447036f0efc22441b187660e8a09cc3b30709005e00b834a810f06dc10281b8802f005c04382ef0426082c237846d035e1092043c3830f3e005c1e38797121a021c112813905f61e4414e892d123a0d943d2893504ee138a09cc383002e0efc1e38797121a089432f87a512160d342a0829d05360ae4151878b0c4208ea043c3c3002f11cc236801702720e8200bc7a5002e0ef410b87b8802f1eac3dc8087002e0e0c355408787061e7c04385ff077a1a843dc4087810e1e94109820b036211cc237821b0dce0e3409d86b88d7b1abc34e46bb814e192a35ac6b90d76105c35b4521801a08bc29080fa8d670cac0f2894e8d63079422a466d8ca21a4c05286d68cd3181433680a90cd1013e07882c102fa013a2e6c17702bd100620083ab0b991abe37180a50cb91aae214879e8d53251c24646a7854a08ba351c50102bd1a8621487aa8d1f1a1433b80790be919ee20b868e886b10d41fd466387ba114a330c00d046117ee086810082c317ec0b045ff8bfe1e922d7c5af075904e610d820b0271197e239846d04fe0e7a326c133020118e64ac848a8c5703cc1a6462184b6092a1c1c46f08e60e0a300c17705b517fe3dc844d0f65085e3d9844d042d17ee494829a8bd7136c48781028bd30adc08145af81a216d21c1c21b04260e0a2d2c4a70b4712ec04f45a18b46080a2cec30b0481166e1ce8460833b0674208459981ca1244246848f0976015c0fe809e8b2302f40e8806e8b1f0aec1224097812e00a210fc7550ea6087a2c6c43b12b225322c2c1790205160e0bd816286b310041ac458182f2057a0acc159076d0d5e1d483568af7041c0b981028aef10d418283fa8aab0afc2aa45718576090a2b7c94308a915b615c824a8ad30a642b3c2b90491159628083768abf0c04118455d833a103a2acc0ab0091155e1578238822f045c207447788ee08b22aac17d0109154e0cb83fa8a27042c2894551800a))) (q (q (ReplayFast.packedGroup 6 0x3741c4839d0c7e00f40db80ff0d6a0fcc1dd86350c8601d416e80cc81ff0b9c07f41b781d208441a083050602192c320811187a2112207fc0ed01d21754146815108d603742ad857d02d60d4431d40c781da03a403c80a70baa16f41c680530696039c0fa81e5018e030c0f081df00be18bc31a842d07e6191c35a828d0b1a004c008848509d203fc373877d08b2114203cc0e701d201e434381110dbe06dc0f281e100be10b435b41b781d201e432280e70d0e0d2410c81110dbe0edc0c886af039a0c4c1c480eb0bfa09d437082e7032e06dc07685e500a603741c1805f065611542db85b90ab60ebc14281490db20e6c35b4383869208641db80ed0bca039c34380dd085a0e5c35b86d902920ca414283fa82b30cac358411181d601e42fe82750dc20b9c0cb81b701d2191407685e501ce1a1c06e82110682086418686af0892044406581c902521ab2088c0e70d0e03a40f2815900bd032e065828d02a20fec10180b7031612fc08880c10135032e0a880ca861b05441738197039a0c34065c0cb018a1aaa186c1cd06260a340a882e7032e0fec061806084eb06dc03c80eb0bfa03a432280ed0bca039c3438053068a085406e82110682113c13a81930312063c35286c70d821ba41f986df00be0a34195830d0892103c35783dd0daa0c4c17286b2861b03ac2fe80e90c8a039c34380dd07920f641eb86db0d5e0c341708382836f01e4073868700a603a4108834108ce1c440db86ae84eb01e422b844f04ea03ac2fe80ed0bca037410184090da9115e073868701d207940ef805f07e61b1a227c0e900f21914073868704220d040e281cd0d82113c3574409897e0b94213427581da17940a781510d4a1ba436f407981ce166403c80a504ea0fc6172869087770d1410a820907e201ea192c3f300bd09d60738079014a03b42f081bf0b3203a41dd86670026053c0c9832500be09d434c828d0bc6039c0748211043200bc095866884eb03b407385e101ba0d2410c83b7072e10b434a8671050a09d40eb870b09a50c962cc819301da039c05285e1037e037423281db06490eee0738079014a03b42f0859900a603740748211068210241dd81f30312065c0c786790d3619d43748699051a0fcc02f843307ba0fd434b832308a616dc2ad85f9089f0f5c224443381ce03a405283f300be03b42f0828d037e0d1410a80dd01b610442ae85f90d3a10941a783c90fa210ec2d385a901a2156c22785fe87e70d1410483f30d9e15721ddc079014a039c02980e90776075c0ea81db0ce219e402f86e70866114610a8209030510ce22c87b688630564224442d869208641cc83b6877701e4052840901da039c2f0805301ba03a41088349068208641dd814902a219c434c83b707120e6c1cc86910d2a017c1e6828b064e111c22a85f909f50eee06e8079014a10240df86cb097616641dd809e854f027c05d82a7002211da213c015013d1026073846b08d21a64374869a877701e407380a50b3203b42f080150d210e3e1eb83d500d90c96009814f0b4101e6074807903221972141c7a30f360eac3ce4191868208440dc415984120ef4367407981ce03a430c81d901da175c2cc8349084e070403c865b032e0b9c0c8842505060d3c192814b0292054431486310cb20e640ac4325884e1094173819708ce03a407685d701ce186406e8209075e0f2c2cb857f071e10241ee846107121aa449c8659072e0e643298631007a04d2141c427032e0b9c0c8842508ce03a407685d701ba0d2410c8209077619640a8828d075e165c141840912720f741c48460850703a410c8349077619641a8864e8323119c07480ed0bae039c30c805301ba0d2410c82090f9e064422e805f06560a0c1a783bb0cb205441d5856e8507039c07486190656119c07685d701ba0a0c32c8151051a0ebc1fd85970866102a141c0e701d21864195846701da175c06e834904320edc1c484550b6616dc2dc8947075e102c0a484330c62156c1cd82850ca5064623380e901da175c02980e701ba0d241ee8191069e10242c585970b5a0ebc0a5814902a218a4318865902b20e641c4845100bd06461ee80530f9e119c07480ed0bae03741a4821907761f2432c815106a60dcc1d786250c52165c20381910792073c3194079884e166403c842505050b0e1ec86548507014c07480ed0bae1ae4392817f802a193a03cc345042a082403c807b88ba0efc207407981ce03a430c859901d60fcc1f88637012601d43a7405381ce03a410480eb082a0a0c22e817f07e60fc404980530586166403c80a50cae18dc03d874e80f3039c07580930cf21a5c03c874e8587039c07580930682084420a844701da0374074834904321a1c2f286e30c8a17f436e86c708ce0c4c0e6807b05ba0c940c481df0eae10a43ad840d07761b7c0a8828d07f5014e20a820908ba0f7422f83410422111c07380dd01d60bcc17c82f703ee0e34316846700a6029c217868f0d0a0b7424684c50585014e23380e701d6024c07680dd01d218342ea86350c8601d40c481df05ba0b0c3ab854d0a9210c426083cb090e014c04e41f781ce03a4216417f85060d041088415088e039c074817f03ee10b605580a90836187a0fbc415041211741ee845f01da03a435a81f7085a10bc05385d5051a0a1432383970c7d10b61c682e7032e) (ReplayFast.packedGroup 6 0x1d8c1df828300be18640ec8599079203740d386e5035a0f5c319818f129a141c0b642a781ce03a432c80a50d31006607380e90ec6082422e805f068a0854208859900a603b407583b306b600ac1a982a7002600642f3435381ce03a431280a50ccd0d461de8345042a104407685e501d617f402983b306b61a9416ec02b00260a9e3928723089a1c7a141c209077a11720f1c76303c61b8213ac76301ce03a435e420b83b6114a0f1c0e701d2142a0dbc76301ce03a43638677014e18d20b5c4250786166a0aac3b30222108c1c0411187660e8207fc1510759031e0a8828d09f101ee173855280f311341f4405380a61d8a036c06d0836106434f406d8cf61a1a029c345042a03b407380dd01d208441a080eb00a601e403d80ab015217b42e980ff0c3611ac0a8828d02aa01b41c4811100be031c0ed844708aa187c2d885b50b5a0c140e0895901a2121c21d816b05ce0f241a784130c390446036838902aa03a403c807b015603b407380a90ba603fc30d828d08d603741088341032206dc2ff857d0222156a0dbc07900f602ac054819100da055407480ed01ce174c07f861b051a11ac0298345042a0374108834104320d3c0db8459088e187c18281c10916256421d83c9082618741a981190c0506de1a7819101d2039c07585ed068a0854108834104121174208861d032e06dc0f18111860a0c0430f81110c29078e0c880e901da039c2e9828d08d603ac2f680dd0373168c24641b781d203b407385d3051a11ac07585ed0b760d2c06e82110682004424283bf0892187c18281c1069a122c1b78959087901b60aa80e900f201ec05580ed01ce02a42e980ff0c360a340a8846b01d617b40298345042a08441a0806d0892187c18281c1036e017c0ed81b905ba0b9c30b861d07da103a0dcc0e701d603a42f6834501ba121c1fd85ad0312065c229860b0c3a0f742ae41b7841212d20c8c0e901ce03ac2f682dd05ce185c1dd861c80db0554074807900f602ac07680e70152174c07f861b051a054423580eb0bda014c06e83c900da187c18281c1087616a42ad82e105ba0b9c30a86170c3a0f641dd860900be063c105406d87920554074807900f602ac07680e70152174c07f861b051a11ac07585ed01ba01b41eb83db0c3a18540cb82e7060212344a3840b069e0a0a036c0e901d60f44036415580f201ec05580e901ce02a4104831b063e185c02f813701d201e403d80a90156039c108834102aa07040dd861f0c120f4c224415580f601e405580a901ce03a418f805f063a184c1ce860703ae0e2407585ed0636185c1dd861d032e03b42e980ff0c360a340a880dd127204ae1a8860e81ff01e403d80a90156039c074834904320edc07f831f063a017c1cb861281ff01e403d80ab015204ac07f80e701d20d2410c83b70322187c0e0830508ce03b42e980eb0bda014c1a2821501ba156c19d85a9098210ec1e4860f002a055430e86e9081e00ac39284590849055607380eb01d217b40cb809e8257039c07580e90bda0b9430740ff80f6039c03c80ab015203a407685d30516183a03dc07900a603b407380dd01d208441a4834104320e3403d860d0bb6055407f86b5032e06dc197828d050a1a2434083b702560e6c0dc838900be19bc31681e3029207342b741b780f20e3407f86b505ce065c0aa80e701d201ec306830701da176c06e81b700be0c7c10fc33b0982087a0dbc15500f20e3407f86b505ce039c074807b0c1a0c1c06e81b7067613040cb80ed0bb6087e213867c83bf130404f41b780f2039c03d820906360c743428681036e09fc0ef83f708b9077e22c8345078e0b4a0dbc209026f0fdc230412b869208641cb83b681ff0554073807b00f203a4095813701fe0c6c18f86850776017a0aac0e700f603a4108834108ca119c02f84310d1904de073807b00f20e34172867c8257039c07685db02530a2c33e40ff80f2039c074807b0c1a0c1c07685db071a03742ad848b067616a449d8545098203fc34486e90cca19f40c9842681ff01e407380e900f61834183838d00a608441a080ff0792112431680cf06e619a41088219025503fe07380ed0bb603a430685c1069608441a086a10d1a11241ea83d70d0619cc0c781c5084e0a9a03dc341042206e403c80a700f60e34029842501da03a42ea86b90e4a033600a863a818f08441a083cc80f7031c07680e900f2029c2ea832100a60d1410a80dd0692086403d8647076e10b41cb81910c5e18fc0db862d029200ec14287410e96119c22c83bf0e92103c3a286b50806101421a407b818e03a403c80a7071a014c1a2821501ce082407580cd01fe04a435a83f3077618d404980750ebe116403d4129871203b407480a70baa18bc01d828d02a211ac2de8321071a0d2c06e82e7036e156c243833b09fa15f42408493026e05ac0aa805706a601d40818011056d03fe03c80a7018e082407f40cd818e01e40538209019a03fe23083dd01fe1ad40db8079071a0b9c0cb80ed01d2029c2ea828d02a211ac063832101ba08441a0821907f6156c2ca84070792112409481ca81ff082423080ed01d2029c2ea828d02a211ac190838d042a039c06e82110682086407583f3077618d4049864300ea06243ab82dd0eb20eac10f840d08921d6c2bb862c819b03b407480a70baa0a342358321071a)) (q (ReplayFast.packedGroup 6 0x226069863707e6078c0cb8483091e05fc02b407b84ea039c07480190c8a1d8c1048415083210ac02f845d077a1ea2033c0e90032191413a81c108ce0154073861903b203ac2f880ed0bae1d8c06e80670832017c0288653007a0ca4069807b0c6e0fcc0f14051882a082407380e90ec609d400c86450832017c22e83dd08be0e2402883eb0b25019e07480190c8a0704233805501ce18640ec80eb0be21d8c029836d068a085406e843d0b3e16a42d585ad075e06240cb818f0c6e078c31983f300be0cac229855b07ba0b84161840e80ab03a400c864501ce18640ec80eb0be203b42eb876300a60db41a280dd06720ccc143828d050a19b4153865306fa0de413a81cb00a210f42d583af032606240cb86250c6e078c1ad819c80a31d8c07380e90412105420c805f072e117a00cc76300a2029407380ed0bc216640338089003207cc029836d035602d42fc8275019e01542d440b58ec601442cc80a500ce022400c80e701d2075c33881d50cf203b42f081bf00a60db405a82a7051a02dc334837f0d2600c418880cb0afa14dc13440cb81da039c2f0828d0432082407f80bb871204ea05bc28d005e049427a84f3031615d402c83b1001e004c1a7811b0ccd02d607380ed0bc20de434980310e59022607680e70ec6014405285e100a611ac23382a70d3a0de434980310e11019e07680e70ec6014405285e1041205240a88671054e068407680e70ec6014405285e102a20a9c02980e9029619a41be869306f617e413a81bf06da01b406785a9011202ea00cc0e70ec60144052859907e2039c3b18051014a1664029836d01d2019c0c48197031e19e40f1867507e6017c04582750bf2109437280cf0b52167c2d680b506461a5c1fa801908660a9a05ac0ed01ce1d8c02880a50bc203742ad828d08a60a9c1ee801881170d14108834101b60f5c1e1844480cf03b4073876300a202942f081bf0b320374101805588121a42028c76300a6085407680e701ba03a410480eb0d0e17f42f280b500a2019c04581e308d20b9c07b83bf0506017c0f2832b01961b7c0ca834f00aa1b640ab86b7077a052401d80d3030606da02ac0dd0ec6039c34380ed0bca03ac2fe808b03c611a41738067016a03a402980f7077e0a0c02f81e501961b7c195805106da0a1401e805502961ab41bd82750626156c2d4843e80ab120c1fd848f016e015207bc0eb0bfa022c0f182e708d2019c05a80ed0bca039c343876301ba03a4108834101ee1b7c18680cb0dc6079422281c58846017a07bc0e70d0e1d8c074820901ee07940f0805f0d6e06861cc84b481ef03ac2fe808b03c60b9c0338051016a03b42f2805301ba0d2410c8195069e0ee40d080f70d5a00bc39741a181d617f404581e305ce11a402880b501da179407386870ec6014c1b680dd01d2052c0a486ad0d6e06841be839904ea1b5c02f8313087e0a1c1958638832b11a41b684eb08161b8c2cb837b075e052c356408b80ce014405a80ed0bca03ac2fe876300a60db41a2821501ba115c045870f08260d3c03186df08e21a9401580130e41022e3b1845700ce014405a80ed0bca03ac2fe80e70d0e014c1b680dd01d20efc141805f08ca022c36f815101960ebc19882e10b561b6c21f83d50dc5022e07380e90ec60efc141835100bd019e02880b501da179407585fd01ce1a1c3b1805306da037407481ff0312065c0c781b703c61b041f9805f0656019c1eb83d904ea1b6c18982e1087e022c2d4802f0062156c356866d051a0df436f406781d617f40cb81e3031206dc1a2821280a303ac2fe8345079201440c48197036e084c0f1405181da179402886ad029602d407585fd0ec603740ca833506620b9c03381e30112115c101419581da179402886ad01d617f40ca86d480a30f2405a80ed0bca03ac2fe80e70d0e1d8c0298345042a068413a8467062603dc0fe814f02a21a9436f847106fa078c36b82e7050e00c402884ef099a031425d809a81ef068413a831301da1794029836d038a1b7c1be86d7050e00c407b80ed0bca014c0d08275038a1b7c1be86d7016a133c05d41c58626119c05a80ed0bca03ac2fe80e70d0e1d8c029836d068a085406e80e9061a0a340f1841308ae0d3c0e3857f01a20ebc0c481b707e61b5402f82e5065612420d0c0b501da1794029837b06fe1b7c36b8031062206842678050834303b42f2828d00a60db407bc4cb04d102d63b180ed0bca03ac2fe805303f207ec0e480b5038a073435686c10dc60dec36f81a1002603dc35283c9039d068607685e5051a03ac2fe805306da0d1402c85e303160b84173857d0db6078c1d8834f034103de36080ed0bca03ac2fe85c90696004c008848509be03dc1e98770874310fc143863880c705441468062871f03a407685d70c8a1d8c029814b02a218a41bd82a687070de420b4373851a13dc0e342dd8ec60dbc02983bf07920db407380e901d60a0c02f838f01ce03a430681e5064203b42ea838d068a0854075862d082e0c1421b859f0b4e16b4068845308aa0f741c48411069e071c323835b05ba188a1b7c053077e0f243b1836d068a085407680e701d203ac05480ab0ba617b4141805f083e0c7c0ed83530c3e070421c859f0b4e16b4068845308aa0f741c48411069e071c30d835b05ba180a1a9c0eb01d20e3a0b6c0e701d2) (ReplayFast.packedGroup 6 0xd3c02883b10d120ecc09b405181ce0bdc074860d060e0db410883410aea2564011c0cf0c5a108c222401980221d8c029836d068a085407680e701ba03a40758019014e0c1c05485db0bea1a2c0118051082611c433e834f02521a24172846b038e15f4204855b03120c7c19281b680a3008c00887630032029c07380a90d160c1c029836d01d20d2410c83c9077e0a0c1a9805f0c5a0c7c20b81cd087e167c2d6805103ea17bc22a835b07120ee2028c3c900321d8c00880a9014e039c34583530c5a0734183805306da10fc2d380d10b3e16b407483bf0506017c20b831f004603b42ed8345042a01440f9845307ba10441a7835b02520ec43444051879200643b180110152029c073868b06a618b40e6830700a60db421f85a901ce03ac2fa80ed0bb600ae204867c804700443b18019014e039c054868b01d617d407685db01d21994009802b077e0a0c1a9805f082e008c392402b8ec6004400c80a901d6039c05385f501da176c009814f0d16014c1a2821501d2103c094802b00b200bc01886690cfe0dfc31683eb07de0fb41e1806d0d1e024c3af402b81ce03b42ed80eb0bea004c0c984a7097601dc33e401980221d8c02980ed01d2019c16e8051003201d41c685d5005601ec044c28b0c7501ee07680e90baa188c009814f00f6015a015c0ed01d2175431180130326039c3068215068a104c1a7836d018200f431f802b0c8e071c2be84bf013100ae076834901d60ecc01582810e2e0b44124407b81da03a42ea86230026064c25384bb0c7601de172809e80eb08541a2801105ba104c1a7805107ba1d8c02980ed01ce03a407580ab0ba617b403a86030326053c00980770c360ecc015860f0e3e0b94145807b09e2044c04485a500ad022607380e90432082409981410c0d01ee07480ed01ce174c14580eb0bda0b941a4818b09aa015c12a823d04f60a04309407781ce03ac0748763002202ac2f680ed0ba6004c029836d038e15cc2be85ad00ee064402f841f041501de25f8193013d00663b1801100ce08541a282dd08260d3c029836d003201dc1a580ed01ce0374074838d0baa16f430686470c760c842358151051a071c17280150afa062c26a855b00b2095c18183010016147203bc215068a004416e8413069e1d8c029836d069603b407380dd01d203ac05585d30b7617b430d860f08d6054414681c705ca00542be80d10316135402c825700160004291807509220c0c2af407580221d8c07380e9063e0c6c02f83bb0c2d019e07380e90d6a02ac30e405180220d1410a82dd081d00660088345042a03a400c864905ba11c200cc0110ec60d1410a80e701d202ac30e836f08e100463b18345042a03b407480190c8a175c008814f02a21894153805103c611c41ad83bd0821014600c801101d203b42eb80cb029e18940fe80e70c3203ac2f8820905ce014404e807300ea060431b4051803200441c7827501d203b42eb814b0c52014c3b1864502a20a9c1be8651061e0a1c0fd820101ce18641b680dd097212ec4ac848d087a0ca4028865280ab030406485790139004607380e90032186407585f10c8a1d8c0338055018201ec0fc81bb0c66022c0f182e7013603a400c805501ce186407685d7007618c401e8653016a19143b1805f002203240ec84b70b5a01da03dc0e701d21d8c00c806700aa186407685d7007618c401e8653016a017c23280110192030432281d901d617c41a2821501ba01ec05281e301120f2c36585ad0976114c04e83dd05c2103c1ea8654814b0b9c0cb86cc80f703a400c80ed0bae03ac0bf85f080ef086410480bb08a9004607480ed0032175c073861900aa1d8c06080670c8a076407585f10b7e0d2c06e8211068210540d384450506017c232841d02da078c17381970d9612ec008809c80ab019c02a80e9003219143b180e70c32076407585f101da175c2df834b01ba08441a08077082a069c222828300be119420e816d03c6065c241848f00ae004600882b480ef03ac07480190be203b42eb817f00ce015407480190c8a039c30c81d901da175c1a2821501ba015c0c5807700f6078c207808901b60efc31987110376080a03dc0e901da00642eb805501ce186407585f1042a08242c6807300ea061431b407781d203b400c85d700aa015c25185ad03161914073861903b203ac2f8876307ba01ec0f1858d00ea01dc06286370cae114c1fe805e80f7019c07480190c8a039c30c81d901ba02240528203037601ea052c0e90ec6039c23281c50e21022607580e9003217c40c7807b811618ca033c05501d20064322876301ce18640ec80ed0bae019c196807b0112017c05280cb00ae128c05b85ad0cc5032e07580e90be203b40bf85d6816f019c03d80e90032191413a81c108ce039c30c81d901d617c4029836d068a085406e84a5031625641018439032e0f2420781e2814b039c07480190c3203b42eb8219041200ec318813f003203a4073861901da175c01e8653007618c43b1808900be019c03d80550c8a014c1b68389073605642d782a6811303a407380190c3203b42eb80a50ca6022401d8631016b0e743734089803203a413a806701ce0cb432281c108ce015430c81d901d617c407685d701ba0222052c0e9003209d403380e7065a19140e0846700aa18640ec80eb0be203b42eb80dd007a)))) (q (q (ReplayFast.packedGroup 6 0x2be05980ae816b10a421040a792520a62052c2510a4102761108228813314b4121409381d603a4034408b81f61a8c26e4089905e0da441a407b84fe092a03bc1690b0101d613f824680db16741174067895e020a031c1690b990186171822e80bf0434127852080b306b417c834680af0bfc008405582d206b417c816080a7150c2714051844a112a01ec22108ed00ee079853e805b03cc000402b81de1542011c2230d910086111833e803309c411b4013840e049a008c0e701d20824029836d0ec6004400980a90156008402f802b00320cb4197831d0c26008c30f81c1087a169c06884b501d203b407385d307120e5c07f861a8047039c07487630042017c21182110682008a015c211068210540fb80238506111200cc0e701d21d8c010805f0032004400980a901d602ac2f682e701da174c234805306da0374104802b03e2075c303803b0046187c21e85a90ab60a34142861b0c260e640b5845e8047014c00c84690ec6004400980a90156039c07580e90bda0b9c01581f10042017c0eb8607007600f426b81f501da174c1b680dd04320824011849101a200b430880510cd20dec30d80bb018d01460198124805b008c1b680e701d20de4016861a8077039c074821106820c14180861f0c2a108c1e88444805b086410480bb075900ae07380e90ec6008402f80190022004c05480eb015617b417380ed0ba611a4029836d041200ac2bf802d0cd206f40a5803d06660c14181861f0c220de430d803b075900f62d5836d01ce0374074833b087a008c30f402d81d203b407385d301ba00b419d8287051a18441be861a805b039c074803c805700643b18011002602a407380eb01d202ac2f6819701da174c234805301ba00b4334802b007b0c14181861f06fe1842015c76301d2039c00880130156037400c8469015203b42e980eb0bda065c01686690042017c173805306da0824015861f06f6186c063803b8712108c22f402d837a052c1d7402b80321d8c00880130152039c07580e9015617b40cb82e701da174c234805306da03740e0843d075e16a40a8814b0ab6186c334828706fa1842010c0190ec6004400980a901ce03ac07480ab0bda065c17380ed0ba611a4029836d01ba107c18f81db0042187c18281c1087a16a42d5855b075e0a1c146814b0c22186c1be86688043004c0ed801100321d8c05480e701d603a405585ed032e03b42e9846900a60db406e8021060618441bc837f0c3619a40de812b00c500863b18011002602a405580e701d20084307402381d203b407385d3050e0a3430883790c35008600981db00220c7c20f80190ec602a407380eb01d202ac2f6819705ce03b42e98469042a037410480150516121c19d85ad0982114c04e83dd07c201cc0c2860a8027006423480110ec603b407380dd01d20e34173819700260efc01080a7060e176c141805f063e014400887630042029c073867c80431d8c008838d01da03a42ea80cd01ce03a43b1805300260efc141805f0022183419080ed0baa0f2400c838d032e0b9c234836d01ba00840168647004607ec0a5862706fa0dec31e83a10c59008e07480dd071a03b42ea80e70c1a0c84016864703ca00ac1438023070618f2016c151051a00aa010c76300260efc00882f305e20f043e1401380321d8c008838d032e0b9c234805301da037407480130642029c2ea80550c8e054414680210c4e00b40158305060618b41bf863c805b03a400887630026029c07685d5019a0e32010c0110ec6004c053838d00ae014c3b180110026029c07480ed0baa0154323828d02a216f400c838d032e0b9c1b6834b01ce0084060803b007a0274317863f097a02d424780d100be01641d6838b005a0ad202bc0e901da03342ea402181da03a42ea828d02a2008202ac0110ec6004c053832100320e34173846900a6037402a80570676130407680e90baa0e340cb82e7019a027a02bc0110ec6004c05380e901da02242ea405581d20c14181862d06f218f2015c0550676124c02b402381da03a42ea836d01ba0ccc143863d06fa0de40e5862d075e16ac21e401380321d8c008838d032e0b9c02980ed01ce03a42ed860d060e00ac332801300460184143828d0cfe1a241be8669039200bc0a6402381ce00ac332801900221d8c0298209004610bc25a4023871a039c07685db002603a43068307032e0b9c234836d01ba08441a081df0b560cec17b80228057039c07685db0ec6014c0748349043200ac2f7814b029219a4337837d0cfe0a1c030806707320ee2015c01101ce03a4306830701da176c00c8763071a065c173846901ba00ac02f831f00a219f2030c7630022039c074805f00da0c7c306830700320e34173846900a60db41a2821501ba08441a0820901d6156c2d480cf0c5a11141e183c700c201cc0c282d50d1d01b61088341082a111420b4051802a0a2c0dc402b8022039c074860d060e03b42ed80190ec60e340cb82e708d2014c1b680dd005601441a7806706e61a22033c209076612d2028c0e701da176c06e83490432014434483b9085e087a028c21501ba0864146833b03be003c08e402b81ce1d8c008838d0032014c1b68209065e0c7418d86810d0a01440338689026e039c07685db032e0e2407f802b0af9019e1a48219072e0ee2028c0e706361a14197836d0412) (q (ReplayFast.packedGroup 6 0x16a021c0810e9a02840b98043008a0a8c037877f02ca1dac05c8785001a022a056c107005101160b981190efe02043a680a1027e0114281815f09d21dcc07881370ed6038c06f8173040a07a409385f301ea040a022c0ad0f26046402287ac827f05cc3bf80ad0f2604643d6816502be140c022c54105320ae402241378306066c0144119877a010a08ac119005103c6050820f01a5010e040874d00860a8c050806f00d606640e8817080871e9c3bf811501021d340b9877f015a1e4c050877302be140c2a082990572010a022c2bb0249010e04781730efe057c27f890f093e039406f8733124e010c02287a1025a09dc0f783a6810302b43c9817301021e14078800b0e5503c6112813701e21dca09bc52f03950206040878d0da212bc29d85470769020607180df0ace0204257853b05320a8c09ac23504b6091a092c2490f1902b63bf80ad0ed605a41e087a6822b05a43b540ad82e61dfc0af8503098e0f1c3da80e101be1d840d680ac81e70f1c3da40db844a121206bc371121e158c15d817906aa15c2069c06900de0c5c05e40cb8576034a063c0a1011d031613e8246818706b444b408b8052041c04540a7916e04cc444409d81e2069a04bc097001a002c01d87fc812f0274053803b057a05dc11080f10186085c29880970fb9030e128810b06c502d611280b4816f03c409240ab84461b4a053c03b10a5027601d885501e6088423c890f0076216c40f814d00cf091c13f8862807700ec02ac00d00b100ee02a806700aa00ec11081b311ba220c110809c80ab029c02a886c814f0f0c110805502c205aa02ac3c300a9020e151816500dd015601d822100aa225c110803b00aa020c411405580aa237c04ec10d042d01560bb81ad0106058c27f890f01b620b201dc34f00aa00ec04e80a7000e003411e807301e621c40e280b7039a0614126813e814f02741a780550076019e11081b3112900ee1108067007502761a78055013a019c006886c80cf001c00682bd02ee071c27485031212040c0b1815f028e06940c6811509e213b425f850702de052409b853b049a019a04ec3bd013900ee0bb82bd01e60ddc01d80ab02d5027602a8221018e0a9415e889301e605dc04e408381e6055a02ac0550106029c00680cb10da088406283bf001a058406140cb801a220a061c17b057e160c08284ff0a0612bc48783710a82030a053c08300aa08840d98221014e0efc47940a781e60be40d681351065020e02a834f01960a940a8800d000e220c15f817b014e0a640d481a50a76150c257890f06e2134404181cb02be063c43683e907ce153c0818465028e118c06b415182a2032c02a82210366220c44a82a50322018a0a8c151001a21da0a8c055044206cc46440cb80aa2204110800d11de03cc15f817b013b05fc41840558786015202cc00b1001015602a809d00ea232a02ac09d077a015406582a500b205dc449405984fe15b402c40cb835a138c065854309a2058c0bb882280ab06b402a817702c6140c2a081cf09c5015643780551135027604e88ed013a054415283bd11d105460d684e30a8613440b181771121032e0d682f902a1027606582a5013a0ef4478409d819608840d683690c02027415c83bd054a092444d409d86d20be4079809c8197075c06582b90492232a065c0f30195075e07982990a8208841a68369053214ec4878897029a20d20d5c1ab013d07562208386836f0ecc1ae409f921e06dc0804067813e019a068c24f11b902de15e822102f606cc11581c701a202dc28185290b0602ae25980ab0109061606483b50a760dc425782bd014e05ec0d483e907ce020c1c88327030a11520e7c2a5118d0736110834d0a560aec121822b00a1072e06f80e300f905761b0815d076d072615d8298838f14ac2a080b704560ed20e2c51502f601620e0c367118506fe4658369118906f648f829883730ecc1af41b7820e0d7a0c0c2210301030e061839307d106ce15f817b01e60ddc01d84b30a020214055858283570ea41ca41a7856e249a0cbc179124d06160cb81848343225c1b48890833b0da43fb419591ae0da4468419189a2053a0b5c0f302d5062e152856880ab0a9402a405784120d0410881b300ad06261b4885082ff03040bf837682af0be40d681358182055c1bb40c5857e05ec079891d05b612cc496855501560a72061c2bf0aaa153c0be865f07d2030c06080c5020611540a385b5099204d20c2c09f098216e20c0c00b090905fe2598084814f0afc05385828283002c0a0416d81e20ad20b0c1ad110903be077810d02c105ae0bb856482c30adc3264141844205020acc2210a39055e25580b082a3030429e829a829f150c2b4414d82ee249a0a5c3651121052615283b48283099c28e40c781e6088c063413f816e24c41da413b9002002c43a4137857a0a9429980b6816b03cc17c81ad06ce0b7c05a412b80c6248406d4129858205ec17d4125844609ec099821c823b13a4484411b86ca0ad2089c5eb01f5012e434836710c1009e083804b004d025e083809681ff088c24240db821a036a07bc22300010376083858481b705dc08140d382f20d8a068c2bd016e24c414e40cf854a21d205dc251054a02ea066c251048101b6128806c81970be41b486c281930af423d83b4818f149c1da40bb845e0c2c05bc2bd0485) (ReplayFast.packedGroup 6 0x173c1f183df0b8e06f42e8409981aa0894111802f04b2026445f82a9054104d615582a081ab00bc12440af844a088c49e4051848e0b1404c827d01d900be017823905d2073a017c221044a22c4017815b059a0884421402f82b6089411081cb044222ec0178221117a014402d813d005e116c11080af089a029c2e240af80e60354110886b106e03040e3405b80ea056a017c3c700b600bc062801700b602bc1748134815f02bc123805a815f08941df8221120a016c03a81c5005e09f400b82eb0592241c0ae82250442240c4808291080223fa017c22504420f1c458833d005d01c6057807080b70f0c1e3805b04460894110823911e9073e11b809984de02620e2c1c50032088411283c71161072e16588b0838b071403a8019044204f40d780a7010f021c2e140798b0e01e20cec2230339071e11083c7010e06bc2e041c58032056e1118221115d03b6076801680a3089411088b0808b151c0284025814214d428280250b22056c022409b800a026a0dec3f903d506ee467836711ad06be45e894110b100f6005803c835306a400480030fc106a640180050fb1067e42688a9012e224a0c1c10b03310476069822c817f02fc037409b8306144a042c2e5013501061118041010a12cc0a340418446008c296824500820472056c0c1015905860b08852833b089445f418d8246072a0aec15d06b9029e0538826807b099c01e414d8446063208cc0070231034e00680d2824b0034117404380861c62089c0650f1903ce270810081cb048c28940a582d20292071c85b0576217206fc22501b618aa067c26d04e6005a059c49b122600e411880b30d890326085810d0fd9028e43c80cf11010266135801681230434089407f84f6032203ec2af054101ee0ce87f0808f093c04c4043808e010c1ba874d0ee61ccc3bf804700ca1e3407180df02ee01f425984e7029a01ec3d04057808e0194092404780ca1e3402b8793059a1d3415c80e301be01fc258893f01221ccc032878d01ca037c02380750f4204cc3b9409180ca143c3c6406580ca1caa046c2c701460242037c0a10119019603787850016088c3b0877f00ae1e4c03280f281c3098412f406581c2037c0d6806480df015c2ab879280af1dac02b80090e55015e02b878500de1dcc3bf876b017208e43d382a302d20a6429c84d9092a03ec1e78107021a0ffc1b0879880df015c3c280e301ca1dcc3b5806f0e320014085801b0932136c05c87a701f605a43bf406f80de1e3415e874d0572067a0c7c005038902b615f81bd0aa901be02b806d0f09015e3b980570e32001c11280e301ca1dac085801b0932056202bc18f0e9a028402b82a300de05943b5800d035202b40cc41a9844a060a0d3c1070225015e3b5800d031e1d3402183750572015c3c687730532008c2a14057831e1d3402180a1011a009402b8246833f010c1ba418f8ee6025c3bf40bb849e02ea0bdc24f0ae1025605f82b9012905be165824880db09240368246804300841a1858282a7054c080406b8b2201aa0a9c03f003d049e23281bb083e15ba078c1ed08b903b6156823a81d70e040a9838481d321dc46181231019039e1d9839e81a7001c00587d2817706bc1204011802208e2049c10b000a06ca040c08101b1022e2a780c109c901b611b828f005d01a6106819f01a5016e17482d280af0a4c06c820700b500d6034806b02ca0a8c2884031800e01b2008c011011500be008821a802f004400b4015800e02ea008c02f00ae1d8c07487af00220f1c0e38031002a1efc11282bf0002150c28d8336802b03a41a2809300220b5c1e381c701e20304076803101ce03ac11182c1006a05c42fb85df02f60054012871a81e3071c074801100621cec3a48223058205640a38563125a0f1c39e82990546071c16080ed01d600940d440358062071c0c780988023084410480f10022024c1a280e905fa0b5412440118422082401a801080af069c02b40e9805e069c1e18056806b069c01740318eda0024396402f8f0e00d43c38221005e0984018403580160034394402f838e084410c872d0e6a1d8c0608127005d00c607480eb095205ba017c03101da039c07480350c2200bc2ee403581da039c07480350066174a0dac2bd030900460da8010806303b407380e90cd6181401885d8839b0944055401180220d0417f41cb801203f20e3c0930e9d047609b811c838b042c27081028367088c080890f02b106161128184835f158c09f41a98e2a145c11c87388333003407d409381261e020c2c199053902661118098812706a404980e701d203ac0c241a98422082407841a781d203ac157806a834b0014085819b830603ea052c2a50149064623f80050321024e3ca80e901d601ac04982a302ca039c075808d011e05cc15c8510833300042a14191826e140a04cc0010131063e15e82c10f81063612080010a590616047829f00d5060e09b84de830311b42f440db88da036a0bfc46d03010506236814082e311b40bf411b88da046a07ec46d01f903de23680f682df11b428e40ff88da03fa0afc46d05690146236805082b311b423c415788da11d20a8c46d08f9051e2368376827f11b42b0413788da1212000c46d0001019623680648233094401ec46d007903d6236815881e306bc008408b85620acc00b408183d2024406a4045867a))) (q (q (ReplayFast.packedGroup 6 0xd43ff800900b200d4000854300ca216401b803880cb00240008543027a072401c405980b200d4036885a80b300d442c803510b600d400680010a86062c09a40398786219a01ac29500d60f0c038806500b200e401288011106000c3ef80351076151c056403582f20aec05080bd018a00d415181d1010e08ea038c05900ca0f0c012888300460122032c0250276016401280230a860efc1e180a30392220a02cc059004a01b443b405980ca009402c802500e201de43b807510fd01c601c8025104202740bc83c3110501ae012882080cb009443a4039804a21ca016c2a3052e01c2013c541006d00960138025104a1fe44168009021a06340b4802c804b009c01c802500d6019403b8557101d01de00483c30249019620a8065113a07144058789116604dc077810d09be05b428681b3022e1afc0ee8175028a0484045406b804a00e4013806b00ee2024408810d014e0f0c40b40a78b0a12240244077801204dc2748077074a137c08680fb030e03e409085fb026204bc35f80ef0046019420a83c300921ec408b808b86d6120a03bc00900460f0c02488dc80d722740e288b302b2035c1e188ba8093150c01bc5470391009e01c8027104e20943fc8009078604dc419850302f2152c05c8830804f009401c806b004e0f0c01b88090fae205c085802b01d100de012803900d6009c1e18009026e137c2748503077e00dc0248077114a03943f3407780ee042c072858511c901de3fa80770fe501261388154806f029c0244027878608dc11c826104e20a8c0138037078e203a01bc271078e0efc45088cf0302234a013c0271012205c05680bd0ff5009e00481370046054426f8543093a072447281230d7e009c01b406b913a071409b850307860efc45d8077117100e601c817d007201ac006802501b6008c0ac84e90a5a148c24c808b02a602fc059408b878600343fa87e7019206ba01cc02500720f0c068403980d6046c01283c3001a008c29680db09d2056424c8153077e00e4045815504c203d415287f28117036c274808a82a7003408580cd04a2054a0cfc2c102c905f61e1800d024b0f1c45088d5119a05e4086816c80d70f0c035802501a3003407f8503077e0f1c45088d500ee234a035c3c300d60094006802302b2148c2a1802501a20a941df88db1152035c47740d183920344092406b80d6046e1e183bf001a036c2818833104a01dc418406b804a0efc03583c300730034011854300720a940e480f511ca099c40b4039801a054424e80db0a06238c47788151152048c13381a502f200e40b1406b877e0f0c006802502360554130827301ea0a8c152806b033d046e0068159093e008c291854301b6140c274811b054a142435381c9053608fc45588eb08fe04cc2ac411b91d223bc0cb88a8805f00bc07e40bf854a00b61df8830804b00b4012806d038900960168075037a009406d84e9077e01241e180a70fb602a441240a7811606440768169114d022e3f887f5032e1f9a024c7f3106206444744025837a00b4123827700da09241df8147125a056424f80db09d201d41e18025014e22ec4138909011601240b980bf1085009615c8509106223bc474892702fa0a6442682a3004903a62748584805b072c01640a982d203b2016c02d037a0f0c054402d823600b407483bf118e227c0b480fc805b0efc0de88c502aa098413888af113e231c152802d035505561d980eb02a9046e1e181c70235072e004880c8153072c44f4039815200e20ccc1990535046e08d8019115d071e11381c68237046c46141cb81b613a4460810d0b0a23220e3c89f105207140e588c8837b06f41e381c7117d072e0bc809c838f0f0c450882b038e13a40cb88d4830305a40c041c7826e0034004806d10350646002810b032219320e2c00d0012202a0dec1bd00ea0f1c468416582fa05920dec3c7117d06be0bc816c8357148c33041a5857606120cec1690319066e09b8502811f09dc0474199925a051a0c8c13709d102ee0008522802f005c05d409b802e026a0c6c0170335060600b818c82e3005c0c8416d802e06020b5c01702d503be00b80ee82cb005c0b8415f802e05b208dc017023503f600b80fc805b005c016415d802e085a015c0170055056600b815882af005c0ab4151802e05420a3c017028d04fe00b813e826f005c09b4001802e00020adc017124504f61528135877e219208bc01702bd040e14481aa80d7028403540ed802e069206ec1b9022e06da06ac1eb0221011615d8044818b02f4050846e817b072429d890f01ba14d2059c251024902be1ac84a10331027600b809c81330b34124408f836e039c1ff83e480c3040c1278060810f0c6405e405b8102023a017c1650165005e00b8223044a035445f4017878e005c02d807d013200bc11081af010d026602d80750279016e1108223015e22ba017c05b005e089404c405b80b602be00b891481332234099882a80b700bc1c48221014d00be017805b044222da017c017005e02bc11d402f805e005c03ec07d055208ca03ec0c501d900be112807511a1005e00b802f0496056c0178017049600bc0ce825d00f9005e06a8259005e08841128223013223d400b8135019d005e06a82210132088c47b822511ea0964147802f078e0f1415088fd11f60f0418a88f90886005c21482ed0b96) (ReplayFast.packedGroup 6 0xa61e0807900a201b400b80ff0a06018c073402380460f140134023804e014403f800b004602740df804701a6093c08683c101a202bc0b480c68047009c028807f044e002c01487df02061fac06480230fd900a6013805100fe002c0148017001a00b4451884711822374020882c805b0e24028802d108a019409580de805b043400680228053005c0288389044e025401680350052217a01ac0351146237446f80c1102100d60288389044e0254014802c8047093c0d980ab004604b413b856b06ae0e8a014c0a1005201840348173022a01bc10380d8805b043c464806500ee00da013c07f0016009c46b8879001a217401688d500ee2282016c879001a06540dd809f077a234c43c88cd021a06744504027802e01fc021800b004e00d4016406d8382043a016c00d009603a400488e7005a039a01ac00d006a017e0688053018e02241de813701a613a403b819711d900d6006838900ea017c1de806d006a025c041403580ea0e2401b87ff10ce008c04780e3006a217a041c083005a043a041c1470106213c05888f2810704dc28184e9004616240bc85810576161448881a507d2059c084808680db0e2442b88ab00ca0264456405f91e2219401688a8808b0b040b28824804f01fc0058027008a05a43f340458fee0d9c3f7807b00ea1fac005807f054a017c02287ec804f009c041800d004604dc0364083801a0a940118543029202e2036c54309d201b2013c00d004e01c40df4027801a01d40878389054a009c01b4061801a0434048808300c101fe03f8011117a03ec43a88b100ea22bc42c82f9038a06d40a388430162227203fc00b023601fc00887e880ff004442c8875038a01fc4218081117601dc44e407f814e227202ac01101dd011e46c836911bd002e0058043008e04944468011111220144478367112e01fc0a04047824a223403a888b002222243bb838906da015442a880501ee036c0a385430a46140c25580f1107e011c01380f5045e06641b5826504c6093417a8490808f01fc44b8047110d03c607883b500fe225a092c07511160044444885500aa03fc28183c1078e224c44b8887035a11fc00b400b8fc622441b2888f0016048e00c888880170684005805b878e2232005c891034201fc02d888b100a002c1df8071112501fe15283bf1125016e411807f107e201400580f70a86028414c82b900b5044622e81108237004445e410f804a232a01dc855107e00ec4444105877a0efc07240e185de038207cc007039903060bf81ad0a062442016c1ad026e00b42818518817321442718838816b0a94013406580ca227a051c7f706ce1fba03cc8f106ce238a02cc8b3104e202c02c87e88023004411b406580ea229a017c003005d01160068064802f043c436801710ee009402280b9012a01d404e8116808b00940514017818221e443680250182011403c8873016a03e400b80950002023c44140f9812a220c000852d01f102d605f8105110501e61de80b4808b02d41de804500f202d2022c0bf008a220a05ac86d004a030443c80a3816a030444280a3012a009c42940b5818221e444088730032221405a887c813f05641d9809f036e04b41f58110821f030443c401184d60042060c557018104160b0815a818303041e2888310da0414439404182f20b04020410590a6221404a8076820700340d440fb916e0da445e408f8a5a162404740d590a20d9c424406b80d6035207cc87510f205ec43d40bf817e2212078c2bd0cbd03be45a8367117903a6409836710310126000804881cf22b41b388a4811f0aec047858e81cb23cc1b388e4817702ec35340b189561404058402d82a2130c17c8027005a061206fc3c1118d02c64968047835a0be432f8163008e02c2017c04d00710026004802e81af062442540c7818e229a069c8f306d223aa068c8f106d223a2062c1430189014e0298862818f0da445640c591c20d9c476405386d221a2013c00100a5005e43f80c5078e02740138875104209ec00b887b10da04cc081813e810302841678081018d031643c802710e6025406f809d01830094436407984e212b2013c01910e621b443f8025110a03041de888302f2155c43c82bb004e01e2060c87d10e621b401288851102155c43c80b5816a214a05fc36710f90276442836910fd026617c81a480e30a94038407d836203c40734077835a0262028c07700fa0144310407780ea01da04cc19b122101de03b88a700ee21cc03b83c7115a026444e800d06d2057a04cc8ad1132003405f4077878e08f404c807710422214436813310a606b4082817902de220a04cc3c7013a23b445b800d1122030404c884a818308f401b80a7835a05aa04ec3c7013a20d41b4816f1046207c0538832813b027404a80be813b0f1c45e809d0132214204ec00d112e05dc04e40bf86d2045a05ec0bd0fca000c40340bd800e002c3ea40ad800e000c40540a7835a056a043c1db010d01a60d18068812b071409d408b81a606a2043c31f024d0196032818c80db01b428440718002053a036c2b900d900be0918267005d01b629a857b06e901ae0f381b880cf03040944065820e06e2023c173012900be0178156804b0f1c01240358016011a012c025006a21e202cc003009a094c087803988e6055a012c025006a0f1c42e403780ce216a01ac03510a6)) (q (ReplayFast.packedGroup 5 0xc000883f00060014061886d001200ac28181710b06000c44983bd1129001600380190006000401d805a8007001400188290022002c0028009002e042c413804f10660ef44188015078a20aa005c00500022072002c0030002002c42281130012000400b8011108609443a8810b000a003c3fd804d031e03cc00f81dd025e126424b84db0a3e149428981830166047406685170242061c16c830904c609e41fd400b801a002400b810b000a05740328009002e0014085815d00222274004801702160014005400d8012000c00b8025000a0e240df80b700a5000e01280750002035c0288195002203ec04b80c68003001c00c8003001200040288075032a014c044801301f6005c0d0819111da02d402f40018006001c004800f002e022c000801b01f622bc04d800d0126047c1d98139025a096c1d1401b802e0024085807300ae056404d80ed02da126448781c3030e04040ee81450036094408c800b003e00cc3fc401b905220343c7804d005e080c00d84bf01090006004800f011601cc444805711161ddc402882300120134128815900020464017814d0932148c131826504f2007411782e103260172006c009001e01644574003801a00940038805004609dc12d81d5112608dc02d88890012000c15280710041008e0048025100a000c00383c7111a048c01283bf11260a940cc80e101e9008600488890062222a009c0ad0011003600380190012003c01280bd023e005c07e83bf110e05a44494007802601d4003806d1115001e0038055000e00240128889100a0f1c1e18003111a012444a4007800e039c0128886800f00840048251000e06ec00680bf0216032c08280a500f1001e0048251000e00941df889301762232010c00904a20f040108025111e00f440240218012003403c80a9017d004e06280250296223a006c89706ce223a005c25101f200e401f81b28013002c012802700fe002c004807b00a60f140698051037e005c006801301ae067c0444013878a034c00b800d018e05e40b681070a69002603f800b004e008c00b800d00a20e2400483c500fa01ac13b80290042004c3fb87f500ee1f9a009c3c507660234067813901d60e0408881d300250086016802111e6029c4274021804201dc0874021806a20d440e81ad004100d603b806710a100b603288ab008a2102014c0230012002c01383c1078a01ac1c4807f002e00340168029006e219c40f88390082215a016c0230012002c01383c1078a01fc00b800d0fea1f9c3f9817902d2069c0dc4029878a023406e4009804e01fc00580a30096005c006802901aa020407280e9001a0024473807701cd) (ReplayFast.packedGroup 0 0x80110129000608b800100062152000c003110e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17389 : (runProg 6 (evenMask 217) (s17389,get4 s17389 0) p17389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h69 h73 h74 h82 h83 h85 h89 h100 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have good : Claims4 f s17389 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u32 Z1640 32),Z3054,Z5056⟩,⟨⟨(R Z535 u9 9),(R (R (R Z7509 u21 21) u82 82) u85 85),(R Z535 u9 9),(R Z535 u9 9)⟩,(R (R Z2028 u71 71) u111 111),Z3323,Z5260⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7749,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u48 Z2349 48),Z3559,Z5865⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z2781 u114 114) u117 117),Z3842,(R (R (R Z6450 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z7083 u21 21) u71 71) u82 82) u85 85),Z184,Z184⟩,(R u49 (R u1 Z1669 1) 49),(R Z3130 u57 57),Z5072⟩,⟨⟨(R u74 Z593 74),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u74 Z593 74),(R u74 Z593 74)⟩,(R (R Z2131 u73 73) u97 97),Z3385,Z5309⟩,⟨Z1112,(R u48 Z2405 48),Z3639,Z6018⟩,⟨(R u96 Z1452 96),(R (R Z2835 u115 115) u117 117),Z3874,(R (R Z6477 u21 21) u85 85)⟩⟩,⟨⟨⟨Z320,(R (R (R Z7332 u21 21) u85 85) u89 89),Z320,Z320⟩,(R (R Z1788 u3 3) u51 51),Z3189,Z5141⟩,⟨⟨Z735,(R (R Z7654 u21 21) u85 85),Z735,Z735⟩,Z2209,Z3439,Z5603⟩,⟨(R (R Z1199 u71 71) u83 83),(R u112 Z2480 112),Z3704,(R Z6150 u71 71)⟩,⟨(R u32 Z1523 32),(R u121 (R u113 Z2927 113) 121),Z4211,Z6646⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1924,(R Z3262 u111 111),Z5189⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7678 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2255 48),Z3498,Z5744⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z2678 u100 100) u114 114) u115 115),Z3767,(R (R (R Z6301 u21 21) u77 77) u85 85)⟩,⟨(R u32 Z1580 32),Z3006,Z4779,(R Z6796 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z6971 u21 21) u70 70) u85 85) u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1646 96),Z3077,Z5060⟩,⟨⟨Z545,(R (R (R Z7568 u21 21) u83 83) u85 85),Z545,Z545⟩,(R u48 Z2047 48),Z3328,Z5264⟩,⟨Z990,(R u48 Z2359 48),Z3566,(R Z5879 u70 70)⟩,⟨(R u32 Z1419 32),Z2787,Z3857,(R (R Z6455 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z7109 u21 21) u71 71) u85 85),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1723,Z3163,Z5097⟩,⟨⟨Z628,(R (R (R Z7640 u21 21) u85 85) u89 89),Z628,Z628⟩,Z2164,Z3395,Z5417⟩,⟨(R (R Z1143 u82 82) u85 85),(R u48 Z2410 48),Z3647,(R (R Z6046 u70 70) u82 82)⟩,⟨Z1478,Z2840,Z3878,(R (R Z6482 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7338 u21 21) u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3210,Z5145⟩,⟨⟨Z739,(R (R Z7658 u21 21) u85 85),Z739,Z739⟩,Z2223,Z3451,(R Z5671 u100 100)⟩,⟨(R u32 Z1209 32),(R u112 Z2485 112),Z3716,(R Z6162 u71 71)⟩,⟨(R u32 Z1533 32),Z2946,Z4535,Z6670⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R Z1948 u37 37),(R u48 (R u32 Z3283 32) 48),Z5211⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7682 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2269 112),Z3505,Z5749⟩,⟨Z1316,(R u49 Z2692 49),Z3794,(R Z6340 u77 77)⟩,⟨(R u96 Z1604 96),(R (R Z3025 u51 51) u57 57),Z4900,(R (R Z6819 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R (R Z6976 u21 21) u70 70) u85 85),Z152,Z152⟩,(R u96 Z1650 96),Z3103,Z5064⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7574 u21 21) u83 83) u85 85),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u112 Z2064 112),Z3337,(R Z5272 u100 100)⟩,⟨Z1005,(R u48 Z2363 48),Z3615,Z5951⟩,⟨(R u32 Z1426 32),Z2801,Z3861,(R (R Z6460 u21 21) u85 85)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7115 u21 21) u71 71) u85 85),Z262,Z262⟩,(R Z1737 u50 50),Z3167,Z5110⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7645 u21 21) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u74 Z2177 74),Z3425,Z5501⟩,⟨Z1165,(R u48 Z2461 48),Z3656,(R (R Z6112 u71 71) u77 77)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2866,Z3882,(R (R Z6487 u21 21) u85 85)⟩⟩,⟨⟨⟨Z360,(R (R Z7342 u21 21) u85 85),Z360,Z360⟩,Z1822,Z3233,Z5160⟩,⟨⟨Z743,(R (R Z7669 u21 21) u85 85),Z743,Z743⟩,Z2235,Z3456,Z5706⟩,⟨(R u32 Z1221 32),Z2645,Z3756,(R (R Z6247 u21 21) u85 85)⟩,⟨(R u96 Z1557 96),(R u121 Z2978 121),Z4731,Z6710⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z7499 u82 82) u83 83),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u101 Z1956 101),(R u112 (R u96 Z3309 96) 112),Z5230⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7686 u21 21) u85 85),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2302,Z3514,Z5813⟩,⟨(R (R Z1355 u82 82) u89 89),Z2748,Z3823,(R Z6390 u82 82)⟩,⟨(R u32 Z1627 32),Z3031,Z4916,(R (R Z6825 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6981 u21 21) u70 70) u85 85),Z161,Z161⟩,(R u96 Z1655 96),Z3109,Z5068⟩,⟨⟨(R Z586 u10 10),(R (R Z7578 u83 83) u89 89),(R Z586 u10 10),(R Z586 u10 10)⟩,(R (R Z2107 u9 9) u57 57),Z3352,Z5303⟩,⟨(R (R Z1037 u82 82) u83 83),(R u112 Z2389 112),Z3619,(R (R Z5981 u21 21) u85 85)⟩,⟨(R u96 Z1440 96),Z2822,Z3866,(R (R Z6469 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R (R Z7295 u21 21) u77 77) u85 85),(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),Z3180,Z5137⟩,⟨⟨(R Z694 u10 10),(R (R Z7649 u21 21) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,Z2189,Z3433,Z5540⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R u48 Z2468 48),Z3697,(R Z6130 u71 71)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z2891,Z3886,(R (R Z6492 u21 21) u85 85)⟩⟩,⟨⟨⟨Z379,(R (R (R Z7424 u21 21) u77 77) u85 85),Z379,Z379⟩,(R u101 Z1899 101),Z3248,Z5183⟩,⟨⟨(R (R (R Z774 u71 71) u77 77) u111 111),(R (R Z7674 u21 21) u85 85),(R (R (R Z774 u71 71) u77 77) u111 111),(R (R (R Z774 u71 71) u77 77) u111 111)⟩,(R u48 Z2243 48),Z3488,Z5727⟩,⟨(R u96 Z1242 96),(R (R Z2652 u50 50) u51 51),Z3761,Z6278⟩,⟨(R u32 Z1575 32),Z2988,Z4769,(R Z6721 u70 70)⟩⟩,⟨⟨⟨Z522,(R (R (R Z7505 u21 21) u82 82) u85 85),Z522,Z522⟩,Z1995,Z3319,Z5253⟩,⟨⟨(R Z906 u50 50),Z7738,(R Z906 u50 50),(R Z906 u50 50)⟩,Z2314,Z3536,Z5849⟩,⟨Z1375,Z2774,Z3829,(R (R (R Z6404 u21 21) u83 83) u85 85)⟩,⟨(R u32 Z1632 32),(R u121 Z3038 121),Z4932,(R (R (R (R Z6889 u21 21) u70 70) u71 71) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6949 u70 70) u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1642 32),Z3055,Z5057⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z7510 u21 21) u82 82) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u48 Z2035 48),Z3325,Z5261⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7750,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u48 Z2350 48),Z3560,Z5870⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z2782 u114 114) u117 117),Z3852,(R (R (R Z6452 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u49 (R u1 Z1675 1) 49),(R u121 Z3132 121),Z5077⟩,⟨⟨Z600,(R (R (R Z7637 u21 21) u85 85) u89 89),Z600,Z600⟩,Z2136,Z3392,Z5312⟩,⟨Z1114,(R u48 Z2407 48),Z3641,Z6022⟩,⟨(R u96 Z1456 96),(R (R Z2836 u115 115) u117 117),Z3875,(R (R Z6478 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z7333 u21 21) u85 85),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R (R Z1789 u3 3) u51 51),Z3205,Z5142⟩,⟨⟨Z736,(R (R Z7655 u21 21) u85 85),Z736,Z736⟩,Z2212,Z3445,Z5649⟩,⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R u112 Z2482 112),Z3706,(R Z6156 u71 71)⟩,⟨(R u32 Z1530 32),(R u121 (R u113 Z2930 113) 121),Z4379,Z6650⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1937,Z3264,Z5192⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7679 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2259 48),Z3500,Z5745⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z2679 u100 100) u115 115),Z3769,(R (R (R Z6302 u21 21) u77 77) u85 85)⟩,⟨(R u32 Z1581 32),Z3009,Z4848,(R (R (R Z6806 u21 21) u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z6972 u21 21) u70 70) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1647 96),Z3078,Z5061⟩,⟨⟨Z548,(R (R (R Z7569 u21 21) u83 83) u85 85),Z548,Z548⟩,(R u48 Z2048 48),Z3331,Z5265⟩,⟨Z992,(R u48 Z2360 48),Z3572,(R Z5883 u71 71)⟩,⟨(R u32 Z1420 32),Z2789,Z3858,(R (R Z6456 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R (R (R Z7111 u21 21) u71 71) u85 85),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,Z1727,Z3164,Z5100⟩,⟨⟨Z634,(R (R (R Z7641 u21 21) u85 85) u89 89),Z634,Z634⟩,(R u74 Z2166 74),Z3397,Z5453⟩,⟨(R (R Z1147 u70 70) u82 82),(R u48 Z2411 48),Z3649,(R (R (R Z6053 u21 21) u70 70) u85 85)⟩,⟨Z1482,Z2841,Z3879,(R (R Z6484 u21 21) u85 85)⟩⟩,⟨⟨⟨Z353,(R (R Z7339 u21 21) u85 85),Z353,Z353⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3211,Z5146⟩,⟨⟨Z740,(R (R Z7659 u21 21) u85 85),Z740,Z740⟩,Z2229,Z3452,Z5679⟩,⟨(R u32 Z1215 32),(R u112 (R Z2487 u111 111) 112),Z3719,(R Z6166 u71 71)⟩,⟨(R u32 Z1534 32),Z2958,Z4687,Z6680⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z7449 u77 77),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u101 Z1951 101),(R u48 (R u32 Z3284 32) 48),Z5213⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7683 u21 21) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2274 112),Z3506,Z5752⟩,⟨Z1325,(R (R Z2705 u21 21) u37 37),Z3800,(R (R (R Z6353 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1605 96),(R u121 Z3026 121),Z4903,(R (R Z6820 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z6977 u21 21) u70 70) u85 85),Z158,Z158⟩,(R u96 Z1651 96),Z3104,Z5065⟩,⟨⟨(R Z563 u67 67),(R (R (R Z7575 u21 21) u83 83) u85 85),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u112 Z2065 112),Z3339,Z5280⟩,⟨Z1014,(R u48 Z2364 48),Z3616,(R Z5956 u70 70)⟩,⟨(R u32 Z1430 32),Z2802,Z3862,(R (R Z6465 u21 21) u85 85)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7116 u21 21) u71 71) u85 85),Z263,Z263⟩,(R (R (R Z1759 u97 97) u100 100) u114 114),Z3175,Z5122⟩,⟨⟨Z671,(R (R Z7646 u21 21) u85 85),Z671,Z671⟩,(R u74 Z2180 74),Z3427,Z5505⟩,⟨Z1167,(R u48 Z2462 48),Z3658,(R (R (R Z6121 u21 21) u71 71) u85 85)⟩,⟨(R (R Z1515 u77 77) u89 89),Z2867,Z3883,(R (R Z6488 u21 21) u85 85)⟩⟩,⟨⟨⟨Z372,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z372,Z372⟩,Z1828,Z3234,Z5167⟩,⟨⟨Z749,(R (R Z7670 u21 21) u85 85),Z749,Z749⟩,(R Z2236 u111 111),Z3460,Z5707⟩,⟨(R u96 Z1229 96),Z2646,Z3758,Z6270⟩,⟨(R u96 Z1560 96),(R u121 Z2979 121),Z4751,(R (R Z6717 u70 70) u82 82)⟩⟩,⟨⟨⟨Z512,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z512,Z512⟩,(R u101 Z1958 101),(R u112 (R u96 Z3310 96) 112),Z5236⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7687 u21 21) u85 85),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2305,Z3528,Z5816⟩,⟨Z1360,Z2749,Z3826,(R (R (R Z6401 u21 21) u83 83) u85 85)⟩,⟨(R u32 Z1628 32),Z3032,Z4922,(R (R Z6826 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R Z6994 u70 70),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u96 Z1656 96),Z3115,Z5069⟩,⟨⟨(R Z588 u10 10),(R Z7602 u83 83),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R Z2108 u9 9) u57 57),Z3372,Z5304⟩,⟨(R Z1040 u83 83),(R u48 Z2402 48),Z3620,(R Z5986 u89 89)⟩,⟨(R u96 Z1444 96),Z2823,Z3868,(R (R Z6470 u21 21) u85 85)⟩⟩,⟨⟨⟨Z308,(R (R (R Z7308 u21 21) u82 82) u85 85),Z308,Z308⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3181,(R Z5138 u100 100)⟩,⟨⟨(R Z697 u10 10),(R (R Z7650 u21 21) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,Z2203,Z3434,Z5541⟩,⟨(R (R Z1196 u83 83) u85 85),(R u48 Z2471 48),Z3699,(R Z6134 u71 71)⟩,⟨(R u32 Z1520 32),Z2892,Z4123,(R Z6516 u89 89)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R (R (R Z7425 u21 21) u77 77) u85 85),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,(R u101 (R u69 Z1901 69) 101),(R Z3258 u111 111),Z5184⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z7675 u21 21) u85 85),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,(R u48 Z2248 48),Z3489,Z5733⟩,⟨(R u96 Z1244 96),Z2672,Z3762,Z6282⟩,⟨(R u32 Z1576 32),Z2991,Z4773,(R (R (R Z6736 u21 21) u71 71) u85 85)⟩⟩,⟨⟨⟨Z531,(R (R (R Z7506 u21 21) u82 82) u85 85),Z531,Z531⟩,Z1996,Z3320,Z5257⟩,⟨⟨(R Z907 u50 50),Z7739,(R Z907 u50 50),(R Z907 u50 50)⟩,(R Z2319 u37 37),Z3540,Z5852⟩,⟨Z1376,Z2775,Z3830,(R Z6432 u83 83)⟩,⟨(R u32 Z1633 32),(R u121 Z3041 121),Z5001,(R (R (R Z6920 u21 21) u70 70) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z6959 u21 21) u70 70) u83 83) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1643 96),Z3056,Z5058⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u48 Z2039 48),Z3326,Z5262⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7751,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u48 Z2351 48),Z3561,Z5871⟩,⟨(R Z1409 u89 89),(R (R Z2783 u114 114) u117 117),Z3854,(R (R Z6453 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R (R Z7107 u21 21) u71 71) u85 85) u89 89),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3155 u117 117),Z5083⟩,⟨⟨Z621,(R (R (R Z7638 u21 21) u85 85) u89 89),Z621,Z621⟩,Z2144,Z3393,Z5368⟩,⟨(R Z1119 u21 21),(R u48 Z2408 48),Z3642,Z6026⟩,⟨Z1472,(R Z2838 u115 115),Z3876,(R (R Z6480 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7334 u21 21) u85 85),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R (R Z1791 u3 3) u51 51),Z3207,Z5143⟩,⟨⟨Z737,(R (R Z7656 u21 21) u85 85),Z737,Z737⟩,Z2217,Z3446,Z5652⟩,⟨(R u32 Z1203 32),(R u112 Z2483 112),Z3708,(R Z6158 u71 71)⟩,⟨(R u32 Z1531 32),(R u121 (R u113 Z2933 113) 121),Z4419,Z6656⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1942,(R u48 (R u32 Z3274 32) 48),Z5197⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7680 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2260 48),Z3501,Z5746⟩,⟨Z1307,(R u49 Z2682 49),Z3771,(R (R (R Z6304 u21 21) u77 77) u85 85)⟩,⟨(R u32 Z1582 32),(R (R Z3020 u51 51) u57 57),Z4854,(R Z6808 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1648 96),Z3080,Z5062⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z7571 u21 21) u83 83) u85 85),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u48 Z2050 48),Z3333,Z5266⟩,⟨Z993,(R u48 Z2361 48),Z3613,Z5930⟩,⟨(R u32 Z1424 32),Z2796,Z3859,(R (R Z6457 u21 21) u85 85)⟩⟩,⟨⟨⟨Z259,(R (R (R Z7112 u21 21) u71 71) u85 85),Z259,Z259⟩,(R Z1735 u50 50),Z3165,Z5103⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z2167,Z3399,Z5459⟩,⟨Z1148,(R u48 Z2456 48),Z3651,(R (R (R Z6054 u21 21) u70 70) u85 85)⟩,⟨Z1485,Z2864,Z3880,(R (R Z6485 u21 21) u85 85)⟩⟩,⟨⟨⟨Z354,(R (R Z7340 u21 21) u85 85),Z354,Z354⟩,Z1820,Z3222,Z5147⟩,⟨⟨Z741,(R (R Z7667 u21 21) u85 85),Z741,Z741⟩,Z2230,Z3454,Z5692⟩,⟨(R u32 Z1216 32),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3724,(R (R Z6245 u21 21) u85 85)⟩,⟨(R u32 Z1535 32),Z2959,Z4711,Z6684⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u101 Z1953 101),(R u112 (R u96 Z3300 96) 112),Z5217⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7684 u21 21) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2280 112),Z3509,(R Z5785 u100 100)⟩,⟨(R Z1330 u10 10),Z2734,Z3806,(R (R (R Z6354 u21 21) u82 82) u85 85)⟩,⟨(R u96 Z1607 96),(R u121 Z3028 121),Z4904,(R (R Z6823 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z6979 u21 21) u70 70) u85 85),Z159,Z159⟩,(R u96 Z1653 96),Z3105,Z5066⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z7576 u21 21) u83 83) u85 85),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z2083,Z3341,Z5287⟩,⟨Z1015,(R u112 Z2385 112),Z3617,(R Z5958 u71 71)⟩,⟨(R u32 Z1431 32),(R Z2810 u51 51),Z3863,(R (R Z6466 u21 21) u85 85)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7117 u21 21) u71 71) u85 85),Z267,Z267⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),Z3176,Z5127⟩,⟨⟨Z679,(R (R Z7647 u21 21) u85 85),Z679,Z679⟩,(R u74 Z2182 74),Z3430,Z5508⟩,⟨(R Z1172 u21 21),(R u48 Z2466 48),Z3675,(R (R (R Z6122 u21 21) u71 71) u85 85)⟩,⟨(R (R Z1516 u77 77) u85 85),Z2887,Z3884,(R (R Z6489 u21 21) u85 85)⟩⟩,⟨⟨⟨Z377,(R (R (R (R Z7411 u21 21) u77 77) u83 83) u85 85),Z377,Z377⟩,Z1843,Z3235,Z5173⟩,⟨⟨(R (R (R Z772 u71 71) u77 77) u111 111),(R (R Z7671 u21 21) u85 85),(R (R (R Z772 u71 71) u77 77) u111 111),(R (R (R Z772 u71 71) u77 77) u111 111)⟩,(R Z2238 u111 111),Z3462,(R Z5712 u100 100)⟩,⟨(R u96 Z1232 96),Z2648,Z3759,Z6272⟩,⟨(R u32 Z1573 32),Z2984,Z4757,(R (R Z6718 u70 70) u83 83)⟩⟩,⟨⟨⟨Z518,(R (R (R Z7502 u21 21) u82 82) u85 85),Z518,Z518⟩,(R Z1976 u70 70),Z3317,Z5242⟩,⟨⟨Z894,Z7734,Z894,Z894⟩,Z2308,Z3533,Z5834⟩,⟨Z1362,Z2750,Z3827,(R (R (R Z6402 u21 21) u83 83) u85 85)⟩,⟨(R u32 Z1629 32),Z3035,Z4926,(R (R Z6827 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R (R (R Z7056 u21 21) u71 71) u85 85),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u96 Z1657 96),Z3120,Z5070⟩,⟨⟨Z590,(R (R (R Z7633 u21 21) u85 85) u89 89),Z590,Z590⟩,(R (R Z2109 u9 9) u57 57),Z3375,Z5305⟩,⟨(R Z1041 u82 82),(R u48 Z2403 48),Z3632,Z6008⟩,⟨(R u96 Z1446 96),Z2833,Z3869,(R (R Z6474 u21 21) u85 85)⟩⟩,⟨⟨⟨Z309,(R Z7311 u82 82),Z309,Z309⟩,Z1765,Z3182,Z5139⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z7651 u21 21) u85 85),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,Z2204,Z3436,Z5586⟩,⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R u112 Z2478 112),Z3701,(R Z6142 u71 71)⟩,⟨(R u32 Z1521 32),(R u121 (R u113 Z2921 113) 121),Z4147,Z6552⟩⟩,⟨⟨⟨(R Z404 u71 71),(R (R (R Z7427 u21 21) u77 77) u85 85),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u101 (R u69 Z1906 69) 101),(R Z3260 u111 111),Z5185⟩,⟨⟨Z777,(R (R Z7676 u21 21) u85 85),Z777,Z777⟩,(R u48 Z2249 48),Z3493,Z5738⟩,⟨(R u96 Z1245 96),(R (R (R Z2675 u100 100) u114 114) u115 115),Z3763,Z6284⟩,⟨(R u32 Z1577 32),Z2999,Z4775,(R (R (R Z6781 u21 21) u77 77) u85 85)⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u101 Z2004 101),Z3321,(R Z5258 u100 100)⟩,⟨⟨(R Z908 u50 50),Z7740,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u101 Z2338 101),Z3542,Z5859⟩,⟨Z1380,Z2776,Z3831,(R Z6446 u83 83)⟩,⟨(R u32 Z1636 32),Z3044,Z5007,(R (R (R Z6932 u70 70) u77 77) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6961 u70 70) u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1645 96),Z3075,Z5059⟩,⟨⟨Z544,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z544,Z544⟩,(R u48 Z2045 48),Z3327,Z5263⟩,⟨⟨Z989,Z7752,Z989,Z989⟩,(R u48 Z2352 48),Z3564,Z5872⟩,⟨(R u32 Z1414 32),(R (R Z2785 u114 114) u117 117),Z3856,(R (R Z6454 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z7108 u21 21) u71 71) u85 85),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1712,Z3158,Z5091⟩,⟨⟨Z622,(R (R (R Z7639 u21 21) u85 85) u89 89),Z622,Z622⟩,(R Z2162 u10 10),Z3394,Z5414⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R u48 Z2409 48),Z3644,(R Z6040 u70 70)⟩,⟨Z1476,(R (R Z2839 u115 115) u117 117),Z3877,(R (R Z6481 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z325 u3 3),(R (R Z7337 u21 21) u85 85),(R Z325 u3 3),(R Z325 u3 3)⟩,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3208,Z5144⟩,⟨⟨Z738,(R (R Z7657 u21 21) u85 85),Z738,Z738⟩,Z2219,Z3447,Z5658⟩,⟨(R u32 Z1206 32),(R u112 Z2484 112),Z3710,(R Z6160 u71 71)⟩,⟨(R u32 Z1532 32),(R u121 (R u113 Z2936 113) 121),Z4507,Z6664⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1943,(R u48 (R u32 Z3280 32) 48),Z5203⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7681 u21 21) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2261 48),Z3503,Z5748⟩,⟨Z1309,(R u49 Z2686 49),Z3773,(R Z6328 u77 77)⟩,⟨(R u96 Z1603 96),(R (R Z3023 u51 51) u57 57),(R Z4863 u100 100),(R (R (R Z6818 u21 21) u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6975 u21 21) u70 70) u85 85),Z141,Z141⟩,(R u96 Z1649 96),Z3101,(R Z5063 u100 100)⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z7573 u21 21) u83 83) u85 85),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u112 Z2058 112),Z3335,Z5267⟩,⟨Z999,(R u48 Z2362 48),Z3614,Z5943⟩,⟨(R u32 Z1425 32),Z2797,Z3860,(R (R Z6459 u21 21) u85 85)⟩⟩,⟨⟨⟨Z261,(R (R (R Z7114 u21 21) u71 71) u85 85),Z261,Z261⟩,(R Z1736 u50 50),Z3166,Z5104⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7643 u21 21) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u74 Z2171 74),Z3424,Z5480⟩,⟨Z1154,(R u48 Z2458 48),Z3654,(R Z6090 u70 70)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z2865,Z3881,(R (R Z6486 u21 21) u85 85)⟩⟩,⟨⟨⟨Z357,(R (R Z7341 u21 21) u85 85),Z357,Z357⟩,Z1821,Z3228,(R Z5152 u100 100)⟩,⟨⟨Z742,(R (R Z7668 u21 21) u85 85),Z742,Z742⟩,Z2231,Z3455,Z5704⟩,⟨(R u32 Z1218 32),Z2628,Z3733,(R (R Z6246 u21 21) u85 85)⟩,⟨(R u96 Z1556 96),(R (R Z2970 u50 50) u57 57),Z4723,Z6686⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z7492 u82 82) u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u101 Z1955 101),(R u112 (R u96 Z3306 96) 112),Z5224⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7685 u21 21) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2295,Z3510,(R Z5788 u100 100)⟩,⟨(R Z1333 u10 10),Z2736,Z3820,(R Z6380 u82 82)⟩,⟨(R u96 Z1608 96),(R u121 Z3029 121),Z4910,(R (R Z6824 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z6980 u21 21) u70 70) u85 85),Z160,Z160⟩,(R u96 Z1654 96),Z3108,Z5067⟩,⟨⟨Z565,(R (R (R Z7577 u21 21) u83 83) u85 85),Z565,Z565⟩,Z2084,Z3351,Z5298⟩,⟨Z1035,(R u112 Z2387 112),Z3618,Z5966⟩,⟨(R u32 Z1432 32),Z2821,Z3864,(R (R Z6468 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7133 u71 71),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),Z3179,Z5133⟩,⟨⟨Z680,(R (R Z7648 u21 21) u85 85),Z680,Z680⟩,Z2183,Z3432,Z5537⟩,⟨Z1173,(R u48 Z2467 48),Z3677,(R (R (R Z6124 u21 21) u71 71) u85 85)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z2890,Z3885,(R (R Z6490 u21 21) u85 85)⟩⟩,⟨⟨⟨Z378,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z378,Z378⟩,Z1844,Z3236,Z5178⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R (R Z7672 u21 21) u85 85),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,(R Z2240 u111 111),Z3465,Z5720⟩,⟨(R u96 Z1236 96),(R (R Z2651 u50 50) u51 51),Z3760,Z6274⟩,⟨(R u32 Z1574 32),Z2985,Z4763,(R (R (R Z6719 u21 21) u70 70) u85 85)⟩⟩,⟨⟨⟨Z519,(R (R (R Z7503 u21 21) u82 82) u85 85),Z519,Z519⟩,Z1977,Z3318,Z5247⟩,⟨⟨(R Z905 u50 50),Z7736,(R Z905 u50 50),(R Z905 u50 50)⟩,Z2311,Z3534,Z5837⟩,⟨Z1374,Z2754,Z3828,(R (R (R Z6403 u21 21) u83 83) u85 85)⟩,⟨(R u32 Z1631 32),(R u121 Z3037 121),Z4931,(R (R Z6828 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),(R (R (R (R Z7070 u21 21) u71 71) u77 77) u85 85),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1658 96),Z3121,Z5071⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,Z2110,Z3384,Z5306⟩,⟨Z1095,(R u48 Z2404 48),Z3633,Z6014⟩,⟨(R u96 Z1450 96),(R (R Z2834 u115 115) u117 117),Z3873,(R (R Z6476 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R (R Z7320 u21 21) u83 83) u85 85),Z310,Z310⟩,Z1770,Z3184,Z5140⟩,⟨⟨Z724,(R (R Z7653 u21 21) u85 85),Z724,Z724⟩,Z2205,Z3437,Z5597⟩,⟨(R (R Z1198 u71 71) u85 85),(R u112 Z2479 112),Z3703,(R Z6148 u71 71)⟩,⟨(R u32 Z1522 32),(R u121 (R u113 Z2924 113) 121),Z4171,Z6574⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R (R Z7428 u21 21) u77 77) u85 85),(R Z405 u70 70),(R Z405 u70 70)⟩,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z3261 u111 111),Z5186⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7677 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2254 48),Z3495,Z5743⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z2677 u100 100) u114 114) u115 115),Z3764,Z6290⟩,⟨(R u32 Z1578 32),Z3005,Z4778,(R (R (R Z6794 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7508 u21 21) u82 82) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u101 Z2015 101),Z3322,Z5259⟩,⟨⟨(R Z958 u51 51),Z7748,(R Z958 u51 51),(R Z958 u51 51)⟩,(R (R Z2344 u77 77) u111 111),Z3555,Z5862⟩,⟨Z1383,Z2780,Z3832,(R (R (R Z6449 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1638 32),Z3052,Z5053,(R (R (R (R Z6934 u21 21) u70 70) u77 77) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17389 ok17389)
