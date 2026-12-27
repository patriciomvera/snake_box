import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s29336 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 9371909869724328706120) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407095878) (lf 738672811656380438) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 66528305913909) (lf 8781596026274342125606) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828891648401540) (lf 9297870665461944008728) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675520925874) (lf 90170759168036) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 990910679573217476) (lf 891820487888912452) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980599029) (lf 135254024044626) (lf 16980599029) (lf 16980599029))) (node (node (lf 7895918115861830975622) (lf 7896161312436369653788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 882803394304573490) (lf 8389107765) (lf 8389107765)) (node (lf 16846119123) (lf 945864778902454292) (lf 16846119123) (lf 16846119123)) (lf 3522841)) (node (node (lf 29140078370853) (lf 9372026945722454507560) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 675614712372822024) (lf 178126521434181) (lf 178126521434181)) (node (lf 2900074) (lf 7305658340891777351716) (lf 2900074) (lf 2900074)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 7600761199080276983824) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 9150666042126304673878) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 882803392895287346) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923153974) (lf 8560181060790966075442) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1225023081257508872) (lf 7527172385566955733016) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 101717107859607) (lf 91270269943828) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 1044950571801182290) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445881521099733975230) (lf 9076870056433054236754) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972865490711134344) (lf 9297915704756752678942) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341807) (lf 1157560357318737988) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1071984262045827092) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 161631833489447) (lf 9298059828740921819182) (lf 161631833489447) (lf 161631833489447)) (node (lf 113812943986823) (lf 90169080578056) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 7748524313849688014884) (lf 66527500509225) (lf 66527500509225)) (lf 3162467))) (node (node (node (lf 110510650499207) (lf 8855220860888101011472) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 725162012505718792) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 15570403432) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554793) (lf 9224263857341322543172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 9372080980121890029592) (lf 1237139) (lf 1237139)) (node (lf 3825655861) (lf 1157522970835828758) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 1125982378402168852) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 119859250954386) (lf 9150368779262130241576) (lf 119859250954386) (lf 119859250954386)) (node (lf 17114325167) (lf 16778215457) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 7305658333195195957270) (lf 14967070879) (lf 14967070879)) (lf 3506487)) (node (node (lf 89464347826477860678582280) (lf 9371909858729212428340) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 7748515291257270468616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980222125) (lf 9224416962136467374116) (lf 16980222125) (lf 16980222125)) (lf 3482023))) (node (node (node (lf 7379454313395251101828) (lf 9298113855443775946768) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102266796662930) (lf 10805674004) (lf 102266796662930) (lf 102266796662930)) (node (lf 48933972369429) (lf 107761669537812) (lf 48933972369429) (lf 48933972369429)) (node (lf 13946297033705294348346) (lf 115462009143366) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 47832447000599) (lf 9297942725255005323292) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 1157560355171254308) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 1071947978161569812) (lf 14564368537) (lf 14564368537)) (lf 3490065)) (node (node (lf 12819095703) (lf 9298059825442386935848) (lf 12819095703) (lf 12819095703)) (node (lf 1564833) (lf 945832896689225736) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 115458787917846) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211591)) (node (node (lf 8560118009301034123400) (lf 9150666024534118629430) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 9224416946743304585224) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718415) (lf 9076680881059448520742) (lf 17114718415) (lf 17114718415)) (lf 3473785)))) (node (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 9372081006510169096264) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532684431) (lf 945838394515800086) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 9003056034351061729318) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87420906365063) (lf 8855193843688383250456) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 141300398669892) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 13288718406) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445872513900345000124) (lf 135255500439656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026205551422750854) (lf 8855401011470265925660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685107381) (lf 11946434610) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 1126008766681628692) (lf 8389369947) (lf 8389369947)) (lf 3490077)) (node (node (lf 160532187676709) (lf 7896044227642150830124) (lf 160532187676709) (lf 160532187676709)) (node (lf 117111747289221) (lf 891787497707831304) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908903) (lf 9076545771971115532324) (lf 1908903) (lf 1908903)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 9297861653864642740240) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 9372081014206750490710) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 1071954577245192242) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 130853829984306) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 79724190736521) (lf 8855337958876459368472) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 141300398063636) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 1108013061212389480) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056895) (lf 9224444021117626990696) (lf 1056895) (lf 1056895))) (node (node (lf 10671595667) (lf 9371756724247253647390) (lf 10671595667) (lf 10671595667)) (node (lf 8523341879) (lf 17248600134) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 1108019656671526932) (lf 6376087639) (lf 6376087639)) (lf 3424553)) (node (node (lf 11745435815) (lf 8855392014166615818286) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 9224110701968642834440) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 115459727441956) (lf 16175145161) (lf 16175145161)) (lf 3309923))) (node (node (node (lf 84122371432581) (lf 9297978747454954586128) (lf 84122371432581) (lf 84122371432581)) (node (lf 8855234388183685070992) (lf 1157522969896304648) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823237144659) (lf 16778363002) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445854497302812360920) (lf 134153572876356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1728659) (lf 7895918118056491204636) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 1044923634303172630) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 11006148628) (lf 5973385289) (lf 5973385289)) (lf 3482023)) (node (node (lf 1279072875734892573) (lf 7379517376979811090472) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 516129) (lf 1157555960211685458) (lf 516129) (lf 516129)) (node (lf 17114587343) (lf 9076545764274534137878) (lf 17114587343) (lf 17114587343)) (lf 3375425)) (node (node (lf 128104447402149) (lf 8043618185729653817398) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 108860778528776) (lf 110514274869385) (lf 110514274869385)) (node (lf 16913105068) (lf 7231925408891845099558) (lf 16913105068) (lf 16913105068)) (lf 3277173))) (node (node (node (lf 86321394720901) (lf 9372026932528314974224) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412517) (lf 141298251169828) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 134149948997652) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578660539) (lf 135253218738246) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033067543) (lf 7822239228152575868956) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11585104751533025091634) (lf 882796797234806822) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9150562459341049888920) (lf 11945787412) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3293461)) (node (node (lf 122608365592727) (lf 8855364989270316662824) (lf 122608365592727) (lf 122608365592727)) (node (lf 1548449) (lf 675618018558132232) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 135249997512726) (lf 2105567) (lf 2105567)) (lf 3342663)) (node (node (lf 483373) (lf 9372080996614564446262) (lf 483373) (lf 483373)) (node (lf 182525104881741) (lf 107761670127684) (lf 182525104881741) (lf 182525104881741)) (node (lf 111225898279995991730552880) (lf 8560181054193896308774) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3195259)))) (node (node (node (node (lf 13221601413) (lf 7379382255796850196496) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 9298239990318203011150) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416623758) (lf 1071946880663797796) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136355885252788) (lf 9224480013630762303526) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 113810124972175) (lf 8855220865286147522584) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307581975) (lf 2105486) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 1107994369514717254) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186097745982) (lf 137454926381166) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 48929945346069) (lf 9372080982320913285148) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 1157559256599134258) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 16375513108) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 98967590600869) (lf 9371756733043346669614) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924366468) (lf 6051207670890045292552) (lf 116561924366468) (lf 116561924366468)) (node (lf 2023623) (lf 9076599815166644076580) (lf 2023623) (lf 2023623)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 7379454313390888255504) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 9372081028500401651824) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 1071964472849842244) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 8560235103986494619698) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114908697059465) (lf 8855392002071987912728) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322647) (lf 127554154201108) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 882787994900283412) (lf 118211661586583) (lf 118211661586583)) (lf 2105599)) (node (node (lf 14698127507) (lf 9298239963929923944478) (lf 14698127507) (lf 14698127507)) (node (lf 12819325111) (lf 14094180434) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 90170020102166) (lf 8523604055) (lf 8523604055)) (lf 3326251)) (node (node (lf 819750800968704134) (lf 9371909855430677545006) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 40136939708425) (lf 91268592222216) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 135250937036836) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))) (node (node (node (lf 110511187370117) (lf 7896107262643771342864) (lf 110511187370117) (lf 110511187370117)) (node (lf 168229171789875) (lf 9127075848) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211795902611) (lf 1108000966450266194) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854496202495295672) (lf 9076743947946906239044) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46732801155093) (lf 7379454319987958022172) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 1157560354231730198) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 1098968476816801812) (lf 5973286937) (lf 5973286937)) (lf 3178761)) (node (node (lf 14832607389) (lf 9150404808059149271080) (lf 14832607389) (lf 14832607389)) (node (lf 466993) (lf 1157560359734657128) (lf 466993) (lf 466993)) (node (lf 778329) (lf 107762206408726) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 128104984289445) (lf 9150485880549023481910) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 127552476479496) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 8560090982201348735014) (lf 69826572574767) (lf 69826572574767)) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 6715317487938654404632) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 1319052) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 10067492886) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654822838458) (lf 9224317901636362715206) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 118208171548823) (lf 9371765730346996776988) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325107) (lf 11141128230) (lf 12819325107) (lf 12819325107)) (node (lf 12765696389844770185298) (lf 13153894420) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3277079)) (node (node (lf 270365) (lf 8855392010868080934952) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 882783601417551880) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 9002956946363166375958) (lf 2105565) (lf 2105565)) (lf 3457353)) (node (node (lf 876591) (lf 9372080998813587701818) (lf 876591) (lf 876591)) (node (lf 14832738501) (lf 127552879427688) (lf 14832738501) (lf 14832738501)) (node (lf 16175194289) (lf 9224263840848648126502) (lf 16175194289) (lf 16175194289)) (lf 3375485)))) (node (node (node (node (lf 10134560903) (lf 8855121781696298680336) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 9298239993616737894484) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 11141218342) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 9002893911361545863218) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837191354318991) (lf 8855256894083166552088) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123407757334) (lf 88520752545812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 15973073006) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578824415) (lf 8781695129655400267858) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 101715094462601) (lf 7600815249972386922526) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 13154656324) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 1071972167417741332) (lf 14832853149) (lf 14832853149)) (lf 3260709)) (node (node (lf 1368103) (lf 9371765740242601426990) (lf 1368103) (lf 1368103)) (node (lf 179225630408775) (lf 8781325793804024987656) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3473761))) (node (node (node (lf 1188989885655154697) (lf 9297915697060171284496) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702673) (lf 88520216608776) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 1098987170125742150) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950943288) (lf 8560181070686570725444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6493974569610265067656) (lf 9298140881439586730008) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653869361651925142) (lf 738678859641421846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1044917583901540372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 14698373267) (lf 6715398561528040243240) (lf 14698373267) (lf 14698373267)) (node (lf 12819292335) (lf 17248927854) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 9002749780780306956310) (lf 8523603999) (lf 8523603999)) (lf 3277107)) (node (node (lf 57727112241189) (lf 9372062977818008420398) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 7305712368694143107080) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007723) (lf 9002956954059747770404) (lf 1007723) (lf 1007723)) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 7822347307946563190800) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816485367955) (lf 1157540562082611208) (lf 102816485367955) (lf 102816485367955)) (node (lf 119860996235410) (lf 1126027459587686504) (lf 119860996235410) (lf 119860996235410)) (node (lf 68727732002907) (lf 9224416979728653418564) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1243039680132513813) (lf 9297915703657241051164) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622761) (lf 17248321572) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 891803990382395412) (lf 16711885015) (lf 16711885015)) (lf 3375377)) (node (node (lf 10551960982613844549654) (lf 7600959370658021179432) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 96718788214909369626001440) (lf 78074721927176) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056861) (lf 9076680872263355498518) (lf 1056861) (lf 1056861)) (lf 3260741)) (node (node (lf 6789194545579406164104) (lf 8855392018564662329398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 137448081276936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584176538449985582) (lf 107763280150566) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375481))) (node (node (node (lf 112711552835717) (lf 8855139800492854706200) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 10805690388) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1044926382545371174) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227619420) (lf 9224480031222948347974) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 118208171532423) (lf 8855337961075482624028) (lf 118208171532423) (lf 118208171532423)) (node (lf 1126004373065261234) (lf 1157555957258895398) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846135515) (lf 1098986069003108372) (lf 16846135515) (lf 16846135515)) (lf 3408153)) (node (node (lf 1319069) (lf 9150548923247225389096) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 1044913188003184648) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 9003083047152732979222) (lf 1777825) (lf 1777825)) (lf 3359055)) (node (node (lf 4094009381) (lf 8855392028460266979400) (lf 4094009381) (lf 4094009381)) (node (lf 990906280989720716) (lf 108861046964244) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9445818464106941382832) (lf 134151559610406) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3473789))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 9298239987019668127816) (lf 12684992677) (lf 12684992677)) (node (lf 114912858267791) (lf 801723206439682070) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 9002956955159259398182) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 918828892453732493) (lf 6715371531134182948888) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098979476296319140) (lf 141298385403942) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269854716114) (lf 13154500676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067245757) (lf 137453047332946) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7896026205551489900690) (lf 8043735265026314502172) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 882803392157089842) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 1044943972181000212) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375389)) (node (node (lf 1315079681447624741) (lf 9372062974519473537064) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521466949) (lf 738665108095533064) (lf 178126521466949) (lf 178126521466949)) (node (lf 1958121) (lf 91270471270436) (lf 1958121) (lf 1958121)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 7822122127965194256400) (lf 13355835527) (lf 13355835527)) (node (lf 3288719405) (lf 9298239994716249522262) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 891810592150044722) (lf 5436448841) (lf 5436448841)) (node (lf 1684412239320891446) (lf 9224263847445717893170) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1225023082331373585) (lf 7600959361861928157208) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 105015642841255) (lf 141298384551956) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 1071972169565454418) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881521099197104318) (lf 9076897078030818508882) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878685320454294) (lf 9371702681051725103134) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341791) (lf 13288128545) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1099005860212703252) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 161631833538599) (lf 9371846805035894243374) (lf 161631833538599) (lf 161631833538599)) (node (lf 14430052551) (lf 7748371176069194350600) (lf 14430052551) (lf 14430052551)) (node (lf 1621357445551554600) (lf 8560181053094384680996) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195235))) (node (node (node (lf 92919001325703) (lf 9297942718657935556624) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 1157507576733286408) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 15973056622) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641238745) (lf 115461874925636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 6715326497336932417564) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 882794047717539862) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 747687700647411732) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 119859250970770) (lf 9297942731852075089960) (lf 119859250970770) (lf 119859250970770)) (node (lf 17114325151) (lf 16778272890) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 91269531746326) (lf 14967038159) (lf 14967038159)) (lf 3522871)) (node (node (lf 97318121824421) (lf 9372026952319524274228) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 8560172030501967134728) (lf 114912455614661) (lf 114912455614661)) (node (lf 16913400012) (lf 9076870031144286797860) (lf 16913400012) (lf 16913400012)) (lf 3506545))) (node (node (node (lf 7379454317793297612932) (lf 8855401004873196158992) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 17248124948) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 108861181181972) (lf 51132995625029) (lf 51132995625029)) (node (lf 13946306040904549089338) (lf 127556637229126) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 47832447049751) (lf 7379508363183486566428) (lf 47832447049751) (lf 47832447049751)) (node (lf 9150418326558640242840) (lf 1125990077601628196) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 1098969576328445972) (lf 16711885001) (lf 16711885001)) (lf 3522833)) (node (node (lf 12819095695) (lf 9371846801737359360040) (lf 12819095695) (lf 12819095695)) (node (lf 2105535) (lf 1044912088491556872) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 127553416003606) (lf 1827037) (lf 1827037)) (lf 3227975)) (node (node (lf 8560118009301034107016) (lf 9298239977124063477814) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 9224479997138087886856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144046262788145326) (lf 9224254833649393369126) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506553)))) (node (node (node (node (lf 11074084997) (lf 5756068777307456864272) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 9372081008709192351820) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 1071939184082403350) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104664330421) (lf 9076843010646034153510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387271) (lf 9297915701458217795608) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 1163297) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 945864782929084486) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 137454523727976) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 9371909845535072895004) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 17248436274) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 14093533204) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 99517413531813) (lf 7896161321232462676012) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924391109) (lf 9126969352) (lf 116561924391109) (lf 116561924391109)) (node (lf 2023663) (lf 7231925407792333471780) (lf 2023663) (lf 2023663)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 6198817656675055681552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288702993) (lf 9372026973210245202010) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 13154484292) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 134152364916786) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316511015053) (lf 9298059816646293913624) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418983) (lf 141300532297748) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068499) (lf 1126027459721904232) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056893) (lf 9224480049914646020200) (lf 1056893) (lf 1056893))) (node (node (lf 12550660253) (lf 8855337962174994251806) (lf 12550660253) (lf 12550660253)) (node (lf 4228243487) (lf 1157552660871446598) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 1126034055449444372) (lf 6376087631) (lf 6376087631)) (lf 3522857)) (node (node (lf 11342766215) (lf 9298113871936450363438) (lf 11342766215) (lf 11342766215)) (node (lf 44535120453701) (lf 6567788562548890320904) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 127554355527716) (lf 16712016073) (lf 16712016073)) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 9371765723749927010320) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466419) (lf 882794046778015752) (lf 1466419) (lf 1466419)) (node (lf 185823505580115) (lf 1044950571666964562) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445854497302812360888) (lf 135253084520516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 8855148809891132719132) (lf 14161436819) (lf 14161436819)) (node (lf 3825541145) (lf 1157552657650221078) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 945846087204503572) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 10478164998020239958036) (lf 7822239234749645635624) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1056831) (lf 1157559258746617938) (lf 1056831) (lf 1056831)) (node (lf 14966972575) (lf 97866601611286) (lf 14966972575) (lf 14966972575)) (lf 3408193)) (node (node (lf 97318121824393) (lf 9297996782744185028662) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 7748524298456525225992) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554572898476) (lf 7305712385186817523750) (lf 138554572898476) (lf 138554572898476)) (lf 3309941))) (node (node (node (lf 95117487743109) (lf 9372062961325334003728) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 91270270779430) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 135249460641812) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654890217690) (lf 137452242026566) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1252047979033116695) (lf 7896026204447548293148) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107379) (lf 1157532867514368038) (lf 12685107379) (lf 12685107379)) (node (lf 1794139) (lf 945853783786012692) (lf 1794139) (lf 1794139)) (lf 3326229)) (node (node (lf 122608365592719) (lf 9298086847040151207976) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105533) (lf 738668413341433864) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 137449020801046) (lf 1826977) (lf 1826977)) (lf 3375433)) (node (node (lf 7181131821) (lf 8855337977568157040698) (lf 7181131821) (lf 7181131821)) (node (lf 14027432133) (lf 108861181755462) (lf 14027432133) (lf 14027432133)) (node (lf 13577380161131920359472) (lf 8781541983078813581350) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3219847)))) (node (node (node (node (lf 13221798021) (lf 7600743184681767469072) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 9372026966613175435342) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065200782) (lf 801732002532704294) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 138554908508340) (lf 7305793456577180106802) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 783713206245908614) (lf 9297942723055982067736) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65425170161687) (lf 141302814589032) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641470487) (lf 1126008768024232006) (lf 52232641470487) (lf 52232641470487)) (node (lf 115457138711701987074490430) (lf 135256305746036) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84628054252200188107210772) (lf 6420223629252828135454) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 1157560356110778418) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 16509747220) (lf 14832853205) (lf 14832853205)) (lf 3522847)) (node (node (lf 94569275629700) (lf 6863008546213539004462) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 6124994647185017716744) (lf 1630279) (lf 1630279)) (node (lf 2023591) (lf 7305793448880598712356) (lf 2023591) (lf 2023591)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 7600815242275805528080) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 9372081032898448162936) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 1098986070614114372) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 9076843017243103920178) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 114910844559503) (lf 8855401009271242670104) (lf 114910844559503) (lf 114910844559503)) (node (lf 135801968320663) (lf 141302814277652) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 891795194289242132) (lf 135804116164759) (lf 135804116164759)) (lf 2105597)) (node (node (lf 14698373277) (lf 9372026940224896368670) (lf 14698373277) (lf 14698373277)) (node (lf 12819325103) (lf 17248698450) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 7748371183765775745046) (lf 6376054815) (lf 6376054815)) (lf 3162419)) (node (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 8560036922513145774088) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621220008) (lf 137449960325156) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342697))) (node (node (node (lf 110512261111941) (lf 8855337954478412857360) (lf 110512261111941) (lf 110512261111941)) (node (lf 168229171806259) (lf 10805641224) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410819158163) (lf 1126015364959780946) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 9224317900536851087428) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 7600815248872875294748) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 1157516374705487908) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1107975676205760532) (lf 8120901657) (lf 8120901657)) (lf 3211529)) (node (node (lf 990895282853224588) (lf 9297978760649094119464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1056825) (lf 1157559260625666158) (lf 1056825) (lf 1056825)) (node (lf 778321) (lf 7748515298953851863062) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 101716168319113) (lf 9371846809433940754486) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 130851011411976) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856700463) (lf 9002812839971183280166) (lf 62129856700463) (lf 62129856700463)) (lf 3277175))) (node (node (node (lf 112711552868493) (lf 7379400274593406222360) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995749) (lf 141301338177618) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 1107967981235650582) (lf 134704738771155) (lf 134704738771155)) (node (lf 2072701) (lf 9076843028238220197958) (lf 2072701) (lf 2072701))) (node (node (lf 118209782161559) (lf 7600959364060951412764) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610995) (lf 17248337958) (lf 138001528610995) (lf 138001528610995)) (node (lf 1558312547588472923) (lf 945863679390810132) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3293463)) (node (node (lf 270361) (lf 9298113868637915480104) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 891790800672309256) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 9076743922658138800150) (lf 1810593) (lf 1810593)) (lf 3490121)) (node (node (lf 876603) (lf 8855365006862502707272) (lf 876603) (lf 876603)) (node (lf 121509793800333) (lf 135249460822134) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145169) (lf 115459861659686) (lf 16175145169) (lf 16175145169)) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 9297843639466133225488) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 9372026969911710318676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 1044926382411153446) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 9076680887656518287410) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354310790) (lf 9297978751853001097240) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101717107957927) (lf 141297310679060) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907479) (lf 16375726196) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578824383) (lf 9003056058540317540434) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 119307280507017) (lf 7822176178857304195102) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 13154394180) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1098993765584617492) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 30239724216359) (lf 9371783754641110941742) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167279687) (lf 9076473698983914684424) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 9002893903664964468772) (lf 66528037642313) (lf 66528037642313)) (lf 3490145))) (node (node (node (lf 1188989886728896521) (lf 9371702673355143708688) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686383) (lf 141296774742024) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1107994369380499526) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445950812216) (lf 8781541999571487998020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850316) (lf 9298239960631389061144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076626847213796245654) (lf 747686058896179222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1071939182068416532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3219847)) (node (node (lf 102265185861778) (lf 7379481348182792060968) (lf 102265185861778) (lf 102265185861778)) (node (lf 12819292319) (lf 16509747233) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 9076536757075279380502) (lf 14967070935) (lf 14967070935)) (lf 3309875)) (node (node (lf 26940786663433) (lf 9372080992216517935150) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 97865662087176) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517069) (lf 9076743930354720194596) (lf 16980517069) (lf 16980517069)) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 9298086833846011674640) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266796671155) (lf 1157552656710696968) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130453138) (lf 1126035156169080950) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727731871803) (lf 9076897070334237114436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1237015) (lf 9371702679952213475356) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1157552658589745188) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 11140382740) (lf 14564384921) (lf 14564384921)) (lf 3408145)) (node (node (lf 1288081174635479071) (lf 7822320299542938452008) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1564861) (lf 76974940913672) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 108861718052886) (lf 729169) (lf 729169)) (lf 3293509)) (node (node (lf 8560118009301034123428) (lf 9298113876334496874550) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 8560235080896750436360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114734831) (lf 7748515307749944885286) (lf 17114734831) (lf 17114734831)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 9371648634557661675544) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460773) (lf 17248141332) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 891810592284262450) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658288700) (lf 127557442535506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782210711) (lf 9298059818845317169180) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 1157559255793827878) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 1107993268392067092) (lf 138003676356819) (lf 138003676356819)) (lf 3424537)) (node (node (lf 1319065) (lf 9298122875837170237480) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1071934785767456776) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 9076870023447705403414) (lf 2105553) (lf 2105553)) (lf 3539279)) (node (node (lf 97318390243469) (lf 9298113886230101524552) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1146900) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157)) (lf 3506557))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 9372026963314640552008) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967695) (lf 891795198987255830) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675405039931916340) (lf 9076743931454231822374) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 918828892453707908) (lf 7379454317788934766616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675319574692) (lf 97867340562482) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098997070630109380) (lf 1044942875219787844) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980599005) (lf 130857453863016) (lf 16980599005) (lf 16980599005))) (node (node (lf 7896026202252887867526) (lf 8855392004271011168284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 11945787425) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 1098987168514752532) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 160531650773029) (lf 9372080988917983051816) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747322053) (lf 747672307484491784) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023657) (lf 7748380198661611896868) (lf 2023657) (lf 2023657)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 7895909104260166680592) (lf 11208417415) (lf 11208417415)) (node (lf 3288719401) (lf 9372026971011221946454) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 11946524722) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537855774774) (lf 115460666966066) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10035389090458612408328) (lf 7822320290746845429784) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 105015642841239) (lf 141299189956628) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 1108000966584483922) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445881518900173848766) (lf 9224471030620763357266) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7969822190145161576584) (lf 9371720695450234617886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 13288874054) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1108013059601661972) (lf 16980353181) (lf 16980353181)) (lf 3309863)) (node (node (lf 100617059377319) (lf 9298086850338686091310) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430101703) (lf 8781388844198808289288) (lf 14430101703) (lf 14430101703)) (node (lf 1621361843598065704) (lf 9076689887159191650340) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3228003))) (node (node (node (lf 110511187370119) (lf 9371756716550672252944) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686377) (lf 738678858701897736) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 16375709812) (lf 1728595) (lf 1728595)) (node (lf 136905641238713) (lf 127556503011396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 7379409283991684235292) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1157533965952270358) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 882795691481792532) (lf 5973401673) (lf 5973401673)) (lf 3416479)) (node (node (lf 1286173) (lf 9371729708147047514152) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 17249026170) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 7748380190965030502422) (lf 17114587351) (lf 17114587351)) (lf 3359035)) (node (node (lf 101716168335525) (lf 9372062981116543303732) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 8781532959386884407304) (lf 119310502125765) (lf 119310502125765)) (node (lf 16913399980) (lf 9224443983734231646244) (lf 16913399980) (lf 16913399980)) (lf 3539313))) (node (node (node (lf 7379454317793767399558) (lf 9298122862643030704144) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538661834773) (lf 88520753512470) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 1163284) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204713140411) (lf 130855172161606) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1252030385236410391) (lf 9371756723147742019612) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1531963) (lf 1157562554194542628) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1107976775717404692) (lf 14564270233) (lf 14564270233)) (lf 3178773)) (node (node (lf 14966579343) (lf 7822347321140702724136) (lf 14966579343) (lf 14966579343)) (node (lf 1548473) (lf 1125976881784373256) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 130851950936086) (lf 1827033) (lf 1827033)) (lf 3260743)) (node (node (lf 3959808045) (lf 9372026953419035902006) (lf 3959808045) (lf 3959808045)) (node (lf 1679437) (lf 9530605588) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 108862791794726) (lf 1974385) (lf 1974385)) (lf 3539321)))) (node (node (node (node (lf 13221568645) (lf 6198790635077291409424) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 9150548944137946316878) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065200838) (lf 882795696313892900) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 138555110105300) (lf 9224416963235979001894) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 113809185431687) (lf 7379472332187444281368) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424633258023) (lf 1319054) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1044943974731415622) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243729007) (lf 134156391448686) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 13745439023113) (lf 9298239962830412316700) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1157552659529269298) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 15570108436) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 99517145063557) (lf 9372026947921477763116) (lf 99517145063557) (lf 99517145063557)) (node (lf 112163609419908) (lf 1044909887320129544) (lf 112163609419908) (lf 112163609419908)) (node (lf 1958087) (lf 97867541135396) (lf 1958087) (lf 1958087)) (lf 3473755))) (node (node (node (lf 1122313) (lf 7379409277394614468624) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 9372081016405773746266) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 945863683283238980) (lf 7583965201) (lf 7583965201)) (node (lf 17114783959) (lf 135251876560946) (lf 17114783959) (lf 17114783959))) (node (node (lf 114908697059469) (lf 9371846792941266337816) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418967) (lf 1318932) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976631447) (lf 738672804676943892) (lf 122609976631447) (lf 122609976631447)) (lf 1056889)) (node (node (lf 14698143901) (lf 9371900839435329765406) (lf 14698143901) (lf 14698143901)) (node (lf 8523341871) (lf 1157555959406379078) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 6567779563046216957974) (lf 6376087583) (lf 6376087583)) (lf 3195179)) (node (node (lf 100617059360903) (lf 9150548926545760272430) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 7231871349203642138632) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016041) (lf 130852890460196) (lf 16712016041) (lf 16712016041)) (lf 3178857))) (node (node (node (lf 110510650499205) (lf 7600959357463881646096) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 1157532865501102088) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 1071972169431236690) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445854497302812229816) (lf 137452107808836) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004497941) (lf 9371657643955939688476) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 1157555956185153558) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 1044925280483049492) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 12684861581) (lf 7896026211044618059816) (lf 12684861581) (lf 12684861581)) (node (lf 499769) (lf 1157555961688080488) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 8560090973405255712790) (lf 17114587295) (lf 17114587295)) (lf 3440961)) (node (node (lf 128104447402121) (lf 7896107283534492270646) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 9224263824355973709832) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 97867675353126) (lf 1957999) (lf 1957999)) (lf 3342709))) (node (node (node (lf 112709673787525) (lf 9372080975723843518480) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 107762945196100) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 882787999866716182) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654890217658) (lf 8560235114981610897478) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100615582834835) (lf 8855256896282189807644) (lf 100615582834835) (lf 100615582834835)) (node (lf 138001394393267) (lf 11140382753) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978131) (lf 1107983372787269652) (lf 67626206978131) (lf 67626206978131)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 9371873823335123632168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 747675612596191240) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 8560235088593331830806) (lf 1810649) (lf 1810649)) (lf 3408201)) (node (node (lf 876589) (lf 7896161328929044070458) (lf 876589) (lf 876589)) (node (lf 114912724033677) (lf 1163404) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194345) (lf 9002902911963730853926) (lf 16175194345) (lf 16175194345)) (lf 3244411)))) (node (node (node (node (lf 882795696314450053) (lf 7822104113566684741648) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 105015105872015) (lf 9372081009808703979598) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 882796795825520678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 107764085456946) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321764486) (lf 7379508360984463310872) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 65424633159703) (lf 141303217242222) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 14094024786) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578889967) (lf 137455329034356) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 84628054252200188107210760) (lf 6715371534432717832222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 1157533969039278148) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 16778215444) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 98967322140804) (lf 7896026214343152943150) (lf 98967322140804) (lf 98967322140804)) (node (lf 47834058006599) (lf 6567716504954852261896) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630375) (lf 107763145932836) (lf 1630375) (lf 1630375)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 7822176171160722800656) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 88520082391048) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 13288702022) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 108864805060676) (lf 2039929) (lf 2039929))) (node (node (lf 97316510998665) (lf 9298122867041077215256) (lf 97316510998665) (lf 97316510998665)) (node (lf 7010591510958326464662) (lf 141303619682324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 10066509844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105593)) (node (node (lf 14698143891) (lf 9372062969021915398174) (lf 14698143891) (lf 14698143891)) (node (lf 12819325087) (lf 15570575464) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 8560027923010472411158) (lf 8523604047) (lf 8523604047)) (lf 3195187)) (node (node (lf 26940786663461) (lf 9298239972726016966702) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 9002758780282980319240) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255299691) (lf 8560235096289913225252) (lf 8255299691) (lf 8255299691)) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 9298059812248247402512) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816619602099) (lf 9127862280) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380739747986) (lf 1071984264059142248) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827377979499) (lf 9003056050843736145988) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1243039678521868309) (lf 7822176177757792567324) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639129) (lf 882795697723179044) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 801731996492808212) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 1302559) (lf 9371765736944066543656) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 1157560360137310318) (lf 401441) (lf 401441)) (node (lf 778273) (lf 8781532967083465801750) (lf 778273) (lf 778273)) (lf 3178821)) (node (node (lf 128105521160357) (lf 8855364996966898057270) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 134149546344456) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076637231) (lf 9076599816266155704358) (lf 61030076637231) (lf 61030076637231)) (lf 3309943))) (node (node (node (lf 95118293049477) (lf 7822122132363240767512) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859460787) (lf 141302814572648) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330785989) (lf 11007016996) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732084797) (lf 9224416980828165046342) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615985488019) (lf 7822320292945868685340) (lf 100615985488019) (lf 100615985488019)) (node (lf 16845889723) (lf 1044926383820439590) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 1044942872669356052) (lf 138003542139091) (lf 138003542139091)) (lf 3326231)) (node (node (lf 270353) (lf 9371900844932887904296) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9530572808) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 8781695096670051434518) (lf 1777873) (lf 1777873)) (lf 3539273)) (node (node (lf 1342130966965370924) (lf 9298086864632337252424) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13758931085) (lf 82472767504404) (lf 13758931085) (lf 13758931085)) (node (lf 16175145137) (lf 127554489745446) (lf 16175145137) (lf 16175145137)) (lf 3416479)))) (node (node (node (node (lf 13355786375) (lf 6198808649475800924176) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410574) (lf 9372062998708729348180) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 1098969577939697702) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 108863597101106) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 9371765728147973521432) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 90170758299668) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 16509943926) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578693311) (lf 9076843034835289964626) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 119309428007063) (lf 7895963155152276619294) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 1157552660737228868) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1108000964973576212) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 1324087980348211239) (lf 7600959373956556062766) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 9224047651573859532808) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 9076680879959936892964) (lf 66528037642281) (lf 66528037642281)) (lf 3514795))) (node (node (node (lf 1188989886728962057) (lf 9371720687753653223440) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 88519813005320) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1126008767890014278) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445145505848) (lf 9002902928456405270596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850312) (lf 9372026936926361485336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 1157516373765963798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1098960780235292692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 119857371906194) (lf 7822203205952626606120) (lf 119857371906194) (lf 119857371906194)) (node (lf 17114325175) (lf 16509837430) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 9224110709665224228886) (lf 14967070927) (lf 14967070927)) (lf 3326259)) (node (node (lf 57727112241161) (lf 9371765743541136310324) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 9076599799773481287688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980517037) (lf 9224317882944665042980) (lf 16980517037) (lf 16980517037)) (lf 3441009))) (node (node (node (lf 6198790635083801870468) (lf 7896161305839299887120) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100067639189650) (lf 1157559253780561928) (lf 100067639189650) (lf 100067639189650)) (node (lf 1744981) (lf 82472901722132) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 9224471022924181962820) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30238650343447) (lf 7822203199355556839452) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 1157555957124677668) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 945847186716147732) (lf 14564368585) (lf 14564368585)) (lf 3440913)) (node (node (lf 10551960982613844549654) (lf 7896107275837910876200) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1564857) (lf 882782501905924104) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 7748524306153106620438) (lf 1056849) (lf 1056849)) (lf 3342661)) (node (node (lf 8560081976655523119240) (lf 9371900852629469298742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 8781695088973470040072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194319) (lf 8560172046994641551398) (lf 16175194319) (lf 16175194319)) (lf 3424633))) (node (node (node (lf 774704907479523460) (lf 6198817661073102192664) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846777897163571364) (lf 88520753528854) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134705007206597) (lf 11946541106) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025499227422780) (lf 130855977467986) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 118209782145159) (lf 7822347314543632957468) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107771) (lf 1157560355305472038) (lf 8389107771) (lf 8389107771)) (node (lf 14967070931) (lf 1126007667169984532) (lf 14967070931) (lf 14967070931)) (lf 3473689)) (node (node (lf 1319057) (lf 9371909852132142661672) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 1107963582786486280) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1712289) (lf 9224443976037650251798) (lf 1712289) (lf 1712289)) (lf 3162451)) (node (node (lf 11879686309) (lf 8855401035659521736776) (lf 11879686309) (lf 11879686309)) (node (lf 61029271330887) (lf 127552744914964) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727597867093) (lf 137450094542886) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))))) (node (node (node (node (node (lf 9798992004) (lf 3506559) (lf 9798992004) (lf 9798992004)) (node (lf 12684992653) (lf 9372062992111659581512) (lf 12684992653) (lf 12684992653)) (node (lf 122609439662223) (lf 10067476502) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407238955171892) (lf 9224317884044176670758) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7527046286980976582788) (lf 7895963151853741735960) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1098981675520925860) (lf 107762945212484) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 1107993270003089476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980598973) (lf 134155988795496) (lf 16980598973) (lf 16980598973))) (node (node (lf 7896026205551489900678) (lf 9371900838335818137628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107741) (lf 11946696754) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 1107994367903711252) (lf 6241869901) (lf 6241869901)) (lf 3473693)) (node (node (lf 160532187643941) (lf 9371729710346070769708) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111478853765) (lf 882780298318872584) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908935) (lf 8781397866791225835556) (lf 1908935) (lf 1908935)) (lf 3424597))) (node (node (node (lf 13355901063) (lf 8855139796094808195088) (lf 13355901063) (lf 13355901063)) (node (lf 3288719377) (lf 9372062999808240975958) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 945853787678588978) (lf 5436448785) (lf 5436448785)) (node (lf 17114800375) (lf 127555295051826) (lf 17114800375) (lf 17114800375))) (node (node (lf 10035389090458612408328) (lf 7896107267041817853976) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 135802505322675) (lf 107762944606228) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415255) (lf 1071984264193359976) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105473) (lf 9076870068527682142312) (lf 2105473) (lf 2105473))) (node (node (lf 972878685320454280) (lf 9371729702649489375262) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 13288611910) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1126027458379579412) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 96218610196615) (lf 7896161322331974303790) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583378350214) (lf 9076536749378697986056) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16712081641) (lf 9224263839749136498724) (lf 16712081641) (lf 16712081641)) (lf 3260771))) (node (node (node (lf 110512261111943) (lf 7379517363785671557136) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686353) (lf 1157516372826439688) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 16509927542) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641107641) (lf 130855037943876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1466515) (lf 7822131141761518780444) (lf 1466515) (lf 1466515)) (node (lf 8120639543) (lf 17248206870) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 891802890870751252) (lf 8120901719) (lf 8120901719)) (lf 3449251)) (node (node (lf 10478164998020239958036) (lf 7379508369780556333096) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516153) (lf 1157552661676752978) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 8781397859094644441110) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 92919941079177) (lf 9372080995515052818484) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9002893888271801679880) (lf 128106595147973) (lf 128106595147973)) (node (lf 16107798700) (lf 9224480012531250675748) (lf 16107798700) (lf 16107798700)) (lf 3178869))) (node (node (node (lf 7379454317793767399556) (lf 9298239956233342550032) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 29140480991253) (lf 90170759151652) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 130851414065172) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067032763) (lf 134153707094086) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1252047977422454807) (lf 7379517370382741323804) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8254873651) (lf 1157522971909570598) (lf 8254873651) (lf 8254873651)) (node (lf 16711884953) (lf 882803388063301652) (lf 16711884953) (lf 16711884953)) (lf 3195157)) (node (node (lf 105014031999119) (lf 7896134297435675148328) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 78074452541448) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 134150485868566) (lf 1827025) (lf 1827025)) (lf 3293511)) (node (node (lf 385069) (lf 9372062982216054931510) (lf 385069) (lf 385069)) (node (lf 1495245659191222340) (lf 82472902688790) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 13577380161132323012656) (lf 7748524314949199642662) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3187075)))) (node (node (node (node (lf 11074117765) (lf 6420151563962208682000) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 9371909873022863589454) (lf 7449468967) (lf 7449468967)) (node (lf 999913480378695822) (lf 11007000612) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138555110105268) (lf 9076897053841562697766) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 96217938927759) (lf 7379481339386699038744) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258007) (lf 1163393) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 1071965572495687750) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634616894) (lf 135255903092846) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31337759301653) (lf 9372026939125384740892) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091067) (lf 1157555958064201778) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 15972810772) (lf 6241755165) (lf 6241755165)) (lf 3440927)) (node (node (lf 99517413499013) (lf 9372080991117006307372) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561655931012) (lf 1125974681820758024) (lf 116561655931012) (lf 116561655931012)) (node (lf 1958055) (lf 7748434241857140441124) (lf 1958055) (lf 1958055)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 9371657637358869921808) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 9372063014101892137072) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 1044942875085570116) (lf 14027448525) (lf 14027448525)) (node (lf 17114783927) (lf 137450899849266) (lf 17114783927) (lf 17114783927))) (node (node (lf 97316511015049) (lf 8855364980474223640600) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015642742935) (lf 141301337702420) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 747680004065902612) (lf 135804116164807) (lf 135804116164807)) (lf 1056881)) (node (node (lf 12550643859) (lf 9371909846634584522782) (lf 12550643859) (lf 12550643859)) (node (lf 8523341855) (lf 1157559257941311558) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 7231862349700968775702) (lf 6376054863) (lf 6376054863)) (lf 3244331)) (node (node (lf 12282355879) (lf 9298122879135705120814) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 7305658325498614562824) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 134151425392676) (lf 15638012073) (lf 15638012073)) (lf 3211625))) (node (node (node (lf 92919001325701) (lf 7822320286348798918672) (lf 92919001325701) (lf 92919001325701)) (node (lf 168228903354419) (lf 1157533965012746248) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953392339) (lf 1098993767195508818) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302006923448) (lf 8560235113882099269700) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 46731190542357) (lf 6715371533333206204444) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 1157559254720086038) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1071946878649925652) (lf 8120901705) (lf 8120901705)) (lf 3383707)) (node (node (lf 14832345229) (lf 8855256902879259574312) (lf 14832345229) (lf 14832345229)) (node (lf 499761) (lf 1157559260223012968) (lf 499761) (lf 499761)) (node (lf 778333) (lf 8781451902290172985366) (lf 778333) (lf 778333)) (lf 3506497)) (node (node (lf 97318121808009) (lf 8855337975369133785142) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 115457848393736) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574799) (lf 7748434242956652068902) (lf 69826572574799) (lf 69826572574799)) (lf 3211639))) (node (node (node (lf 95118293082253) (lf 5829873772398985314328) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740197) (lf 141300398653508) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 891795199121473558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555311210682) (lf 9076743949046417866822) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 118207768879251) (lf 9297978754052024352796) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845873339) (lf 11141390374) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195859) (lf 891820483057057812) (lf 67626341195859) (lf 67626341195859)) (lf 3227927)) (node (node (lf 270367) (lf 7896161319033439420456) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 801718808124735496) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 8781596017478249103382) (lf 1810641) (lf 1810641)) (lf 3424585)) (node (node (lf 483375) (lf 9372026955618059157562) (lf 483375) (lf 483375)) (node (lf 14027432077) (lf 115458251522130) (lf 14027432077) (lf 14027432077)) (node (lf 16175194321) (lf 9076689888258703278118) (lf 16175194321) (lf 16175194321)) (lf 3342715)))) (node (node (node (node (lf 9597689991) (lf 7895891089861657165840) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 9371909876321398472788) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998018190) (lf 891803995080278054) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69827109511255) (lf 8560172053591711318066) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837190414786694) (lf 7379517368183718068248) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93694038668630720082395158) (lf 141303619895412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 15570419816) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889919) (lf 137455463252086) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84628054252200188107194376) (lf 7379454321087469649950) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 13153894433) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 1044950569250865172) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 98967590576260) (lf 9150404811357684154414) (lf 98967590576260) (lf 98967590576260)) (node (lf 1468220762757857351) (lf 82472499068936) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1108016365787725990) (lf 7748515306650433257508) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3440993))) (node (node (node (lf 1188972293469110281) (lf 8855193839290336739344) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702697) (lf 141296640524296) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1044943974597197894) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393833) (lf 7748524331441874059332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114908697043081) (lf 9371909843336049639448) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 141303753916436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 945838390622994452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105585)) (node (node (lf 14698373279) (lf 9372080983420424912926) (lf 14698373279) (lf 14698373279)) (node (lf 17114325179) (lf 17248878696) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 8781388851895389683734) (lf 6375989279) (lf 6375989279)) (lf 3227955)) (node (node (lf 22542605918217) (lf 9372026949020989390894) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 7231925392399170682888) (lf 57730333745223) (lf 57730333745223)) (node (lf 909419) (lf 8781596025174830497828) (lf 909419) (lf 909419)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 9371846788543219826704) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617462112403) (lf 17248092168) (lf 100617462112403) (lf 100617462112403)) (node (lf 117661972979858) (lf 1108013061078171752) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827377979483) (lf 9076843027138708570180) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1243039680132481045) (lf 7895963154052764991516) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622839) (lf 11007172644) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 882796790993436692) (lf 14564384969) (lf 14564384969)) (lf 3326217)) (node (node (lf 1288063580436160534) (lf 7822257249148155150376) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1056817) (lf 1157560360539963508) (lf 1056817) (lf 1056817)) (node (lf 761937) (lf 9002893895968383074326) (lf 761937) (lf 761937)) (lf 3195205)) (node (node (lf 128104447385737) (lf 9298086854736732602422) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 135249057988616) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438094895) (lf 7305793449980110340134) (lf 69826438094895) (lf 69826438094895)) (lf 3342711))) (node (node (node (lf 112710479093893) (lf 7895909108658213191704) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573477) (lf 141303619879028) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 11141234726) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329235005) (lf 9224444002425929318470) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 118208171532435) (lf 7896107269240841109532) (lf 118208171532435) (lf 118208171532435)) (node (lf 16845856947) (lf 1157552658723962918) (lf 16845856947) (lf 16845856947)) (node (lf 14832853203) (lf 1071964470836232212) (lf 14832853203) (lf 14832853203)) (lf 3375385)) (node (node (lf 1319071) (lf 8855401018067335692328) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 945833996200853512) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 9076843001849941131286) (lf 2105561) (lf 2105561)) (lf 3391821)) (node (node (lf 1417261) (lf 9371873840927309676616) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 107761535320084) (lf 14832738445) (lf 14832738445)) (node (lf 16174948529) (lf 130853024677926) (lf 16174948529) (lf 16174948529)) (lf 3441021)))) (node (node (node (node (lf 10134610055) (lf 7379400270195359711248) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 9372081013107238862932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965263) (lf 1107976777194455078) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923154006) (lf 7748524321546269409330) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1225005489071464456) (lf 7379535382582227583000) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 135802102669491) (lf 141298250317844) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 16778379386) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099734106334) (lf 9224416987425234813010) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 828750302635278472) (lf 8855193846986918133790) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341815) (lf 1157559257807093828) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 1126015363751493652) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 161631296618535) (lf 8855337970971087274030) (lf 161631296618535) (lf 161631296618535)) (node (lf 13893181639) (lf 7231862342004387381256) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 108862657576996) (lf 62129453998121) (lf 62129453998121)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 7379481334988652527632) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 141296371138568) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 14094008402) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955257345633878072) (lf 9076689904751377694788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252833928) (lf 9372062965723380514840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 801729254424723478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1107967979624251412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 119859250970780) (lf 8855220874082240544808) (lf 119859250970780) (lf 119859250970780)) (node (lf 12819226783) (lf 17248993398) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 6567788570245471715350) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 57727112224777) (lf 9371900851529957670964) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 107761266884616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16174915757) (lf 8781695104366632828964) (lf 16174915757) (lf 16174915757)) (lf 3457393))) (node (node (node (lf 7379382255801213173892) (lf 8855391997673941401616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102266662445202) (lf 1157560353292206088) (lf 102266662445202) (lf 102266662445202)) (node (lf 48933972369477) (lf 97866064740372) (lf 48933972369477) (lf 48933972369477)) (node (lf 13946306041455445885018) (lf 9224480030123436720196) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 47830836387863) (lf 8855220867485170778140) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 1157559255659610148) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1044926379994693652) (lf 16711885013) (lf 16711885013)) (lf 3457297)) (node (node (lf 10671546511) (lf 8855337967672552390696) (lf 10671546511) (lf 10671546511)) (node (lf 1564849) (lf 9396355080) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 9224263832052555104278) (lf 663585) (lf 663585)) (lf 3162439)) (node (node (lf 8560118005452542083208) (lf 9371909859828724056118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 9076842994153359736840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507191861423) (lf 9002893904764476096550) (lf 132507191861423) (lf 132507191861423)) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 7379409281792660979736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9002857885867424759972) (lf 141297311662102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 1098976175143682098) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020102025498824769596) (lf 134154512400466) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6715326495144419672198) (lf 8855364982673246896156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 882803388063301665) (lf 4094074909) (lf 4094074909)) (node (lf 16846151899) (lf 13288128532) (lf 16846151899) (lf 16846151899)) (lf 3490073)) (node (node (lf 1351717) (lf 9298239969427482083368) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 1125977981296001032) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 7231871364596804927524) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195219)) (node (node (lf 11879686285) (lf 9150548940839411433544) (lf 11879686285) (lf 11879686285)) (node (lf 1504262754990161999) (lf 134149814779924) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 68727597867061) (lf 8560235097389424853030) (lf 68727597867061) (lf 68727597867061)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p29336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad44f386b313d215dc2b885fb0bfa3c6a35cc3070a2218fc33f87db041b1fd43f941838d6e1acc2e185c508fe1ac435a89e713ca27a4353857106ee0dac0c18955059a08c410686b90c7e1f6c3ee86c50d8e1fcc3de85eb0aae10b433f884b060e01cc7c346b98d621ad44f3857706ee0dc426384cb099e134c4ef89dd13a6227422881271f120144003420d83061adc35985c308fe1ac435a89e713d215dc2b885fb0bfa277424483850b662cda0c1c6b70d66170c1f285c503ee11fc35a837106d606cc106860d0c1e117423c8263031609f4065826105ca1afc2c485850b06060c1ba837106d60d8c5698ae115ba3cc435d8ae28307060c38a871b0d721b0438f875b0706068457546bf95b62c7435f818293331c6c38ec7910eb508363588a770d6e1acc2e2837106d608345a589bc8d7f1c7479b83828d7706842da87210e461aec35f87e90fa6198c31284eb0916116a106c6b10d6a279c4e984cf0d6e279421486b308fe27a4353837506c617fc1648b4f0c7e16242c187dd15f62d4c36387bd0bd6083410d899894ef16bc35886b70d6617142e18f9908fe1ad44f389e906e22d3c2ff89bd1ea2032c53b4f998d6a1acc2bd85770c1a0e142d78f9c88ff1ac435a89e70d6e2794359857b0aee16642ce859b12aa274c23f85c50b8618347cd838507b111fe35886b713ca1ad44f3859b13a616744aa85990af615dc1ba837108fe07847c2c59507c111fe7cc86b10d6a279c35989e90d6e27942ce895506e217147a889bd0bfe11fc2cd89d3008e3e127c1cb111f062b7a7ccc47f0d621adc4f286b513ce166c4e9859d12aa1664065825d14ef1adc359837506e217140c581e3008e014c003447f8d621adc4f286b513ce166c4e986b31f3217142e1847f07ea0e1453b4f9f8fbe1fda53bc6b30d6227a435a89e713ba17f453b447f8d621adc4f286b513ce16744aa837106d611fc5a5c18b050d1c06366870088ff1ac435a89e70d6627a44de85ff169615dc2b8847f163e27742348ab49f331ac435b89e50d6a279c2cd89d30b3a25542cc86b30af615dc2e28f991f3b0f647cdc6b50d660dd41b8860f0b2a062c0ed4f998d6e1acc2e186b113ca1ad44f3859b13a63e5e1c2860c9f2b062c13e4f9387ea01fa7c8cab70c6e2aca7c7c37f0eab16043aa8f8d8fce1e827c5c6b70d6617127c4c57706ee0dc40918019024d3e1e0a988f09f0b3dac35885770ae20ddc1b8836b1f0a002c778800f024e2ad40a989dd113a033c4784f8596221ac41b8836b15be09fc4de8f8384ce2ad27c0c2f71eff031c1304f7d8d6e1acc2e14f7b85ee04ea7bcc15f02793dde2bd8577002200241f14f75833e00ec7b9c71f0da31f9c3684f719e0a068a7b7c06902a53cc635986b10a0219aa393c7271e620e6a7b6c37506c6009400f82189ed703240034f6984da06222a4c6b10a9215fa7b3c23d031607627b2c6ad098e14a42b04f5b86b218f47ad874c9ec310dc7b0412f825e001a7b1c179061a0cc41bc4f61870a0f6a7afc761073529be26e8482878b14f454f83c494db29b453783789ebb0e1428d83f8953f144c28a8390953b2a7c54e8378878b10c41e2857e9dfb062c0f143c5878a103a376cefd0dd93d6e36387dc9273158438287f50f290cb64aa832d12713d660d382188f371b2c3cd85608fff20043ff4f578fd61bb27aac1e100520f827a9c2f305460982534c23d0622062c533ca6914ce0de2572c23d0622062c1044ae395c62b941bc4f4d82f63d342bb83789ea3062c188827e9e9f0c4411e8378823f05ec08f4aa195422a8c1bc4f4d82f604927a5c5930b2200ac0034f1d9e3a1c82349c6a90a621a4a247c493091e15823a2c8010e893d2635486929e8f1fd43824f458fa21fb27a1c7b90ef320043bc4f419e0a067a79fc7a30b013cf639186f18f6e1bc279dc57b06ee0dd403980ba9e4f3c9c1cc4f398f221d9a790cedb0e3d1cc635b86b51e411b0e36187309e6f1b0c3ae4f358d861c9a799c727073a3cc636187689e5f1aec3b0839c9e5b00640304f2b8016064a794cef503453bbe1468eef1dc13c9e3b387910e493c96006838c9e47003400349e18d6e1ad42cf85a113c13c862cf85a114413c7e3b08f1d8fd61dfa78dc48313b93c662338f0a9e2f1b0c38e4f1584121712789cec50ef91b963f386e493ab175c2e889d49e2312547814f0f8032001a786c2511e02112a3c1c7910f051e9e3d385809e17160422587a78f4e1e063db87809e131adc35a86b30d6228bc2ff8a309e0f120c1c74f058b021c843f587a29e0711341298f018f061e4439d4eff851a3b9277ec7eb0e693bee0dc81a09df30a34768c5811da2094a77bc011000d3bd639086bb0e6a094a779c0d115693bc62bb857100261222777c1a31ddb3ac439a4eeb849e3ba639a8ee78d761c840d04ee585162b42771c4790c193b8614682529dbf1e9c2c04edd8e663b6e3f387149db33b5476bced10b013b5613482509da716041288ed18f4e1ce63db87389d9f010405e4ecd8152005c04b4ecb8c3a26e2764c6b50d6609dc3074ad995b206e459b4ec78046001a762c7e70ea93b0e061801f000d3b0600b80069d7f16041ce8ebd8f463aee3f587609d731f4439746bd8d7a3ade3d285809d6b12c422d4eb38fa21e92396c72d1d631fac3904eaf841e2b32756c20f1699) (ReplayFast.packedGroup 6 0x185479b4f9b804628ea7ccc6b10d6e21a44c0822f1e2a22f401780050d6a28bc16784d302e61acc51886a70aee15a41bb837106c6005c00c801d003605b44998f99014e1b7436386fb0fba045479b80df01ba185451281830c7612dc15a85fd0bfe286c4e1844f04aa050a7ccc6b10d6e15ec2b48421081e284a7c3c5af12513d560b98117014e1bec3ef86dc9ea315ec2bb837506e207841f08a469e6f1adc35885770ad20dc41b184bd057a289407081829e2b3e2475680c11e293c6e3f282990e871b343a14f15800e3c262bb837706e200240934ead86ee0dc42bb8122927324e40a44b1f845217aa58acead15ed2c4652e83b1163d2bee010800694930c1c0a546bb8bfe1aea435ca4910d62c541dc8b1c95bf2c4457d837106c62b3c15a898692c71adc35889630b362b7a4b1c6b70d62258c5024efd86ea0dc477e49358b3a24d2779cebd0f253bc637d87df0f2d1b2636486de9dcb1ee475ec8010e151e1e7cf878696af045c466814a96a718945a5c7350f9f1fac3e74afd838e0652575cf01049d2b8e1b883630b220ada524c86b0776292256fc5a11301258e2ce896295bb22fc30d88b694bf1acc35886b514661adc518857b0aee0f8c504859b0062296a527c6b50d661ac4519861b145129361ba837106d60d8c00d80251e9929261d88b2a948f1adc35a85b30d6228bc45e8981140a168401a8a5a943b2c4c7728afc942f0dd41b8858903b1279630d8ad0938b17fc77949bf87aa0e324c8c999030d261e1458182926b00bc52d492f9d7a1602496c01f017924a62bd857706ea0dc40238f54924f1d541c147a18f421602492c4c70c7d23960648482919b1c143fa86f8908b1adc2e1482f8d921efa3b7c5fb050d1ae626986b8845b1adc35a8b4f15be075c2d9408f81b6060c06e8091058a1adc35a86b30d621a9c2b8837706d6023c2fd876f126e24cc49a859b0d7218fc46687dd02a61b1c3de85eb045a08cc492806f105d1dbe04785fb01b6060c06e809101c20b1408585770ad20ddc1b1816d12aa19dc3b78ec9018e098409b88e5108a116c25e8023000e249c52f82950b2a291a493c37506d60024491c2091f1523962b4836306ee05b41d486b70d6a1acc358857706ea0dc41b586330b2216142c984b703b611e4435801700c6002478a486b949e29341d78a5a8edf036c0c186b50d6215dc2b4837106d609f43b7886b0c6616442c984b70192001c00b8a490516291a435c8450192001c00b80211492291c1468a5e908b1adc35a86b10d4e15dc2b88569090212e41bd8a25144e166c41ec63f07821f843b8c7c10ee119de35a86b30c1d023e06d818301ba0244070856906ee0d8c047883d0cee05b241ec3a90d6e1ad435986b106e20dac49b8933126a24b42cd85fd01a229745a789290b66075c14346778306036c06e80e10122023c358837106d619dc0638129050220f448380cd137d20f606880cf11c919de06d818301ba0384048808f07520dc41b58677050e1dbc0038017004600845278a47052a0e3c52f8a4d075e161452d476f831e3e2a33bc18301b603740708091011e20f416286b50d6219dc50e80d1138919de06d81830d621a9c2bb85690b36211433b85eb0f7a1b1c3b787dd07820efc31e846d0726185425e8a16908b2d3c2c2825d16ae0a3c588483d8d6e1ad435986b10ae20ddc1b8836b146228bc50d85fd01a2033c52e89c3121e005c1438153025219d6007800681231adc358856906ee0d8c214842b083a24cc4348a13012205b2047c5770ae2122424182c50d6e1ac42bd856906ee0dd41b18675011e05b4497893308a208c41198923105e02f405d883b801200fc003408f8aee15c424484830d6e1ac42bd837706ea023c497893308a208a41198927105e022c0038ef7001a02fa047c5770ae212241bd84830d6e1ad435880c915a60f043b886c90fc220ec5178229046626e4047886a907715dc2b884830ad2032435b86b10d4e0dc41b5863f0c7a185433b8a251e1212f44e18023050e3bc400346778d661ac4114822d046208cc33b85ff10da023c4dd46778d620dc41b58677011e211441e8b4b107519de358837106d626444c38b4b128919d61bd856906ee0d8c33b867502d919de35b86b50d621a9c49989350b360f042f5876f0fbe1ef233ac44506f60b140b986b70d6a1acc35886a701922b4c1e0876b0ede1dc436786c70d921e2436e87bd0fc202942f58869146228bc51289e5012218fc22786750cee284c515852b09e12b4e35b86b106ea0dc42cc8add0b361684569898095bb166435b86b50d620dd41b88a2f0b3e260c569ca770042001c009800d03c529de1ba837103b607844f3c00b1d81279616281730d6e1ac435386dd0e9a02941ac8869064a023c4db49df8d6e1ad40c585b293bb1b3439549d38aee0ddc1b881231f1226f6061800692ab1ad4359860c91e30304003489d870a1222425cec50ebd1d6e2bb837706e2049a23fc233085a029a0c1c6b10d6a279c35b86b30aee15c42e1818308fe132c26789dd13a60e1424046bf846610b42f546bb860219fa23fc1830d6e1acc2e185c50d6215c41bb836b0d7611fc478807b02a511fe23f86b10d6a279c35b89e50d6627a4353857706ee0dc428883070cfe1ae43f98351059a0b3c3628955113a1eec09385eb00b610a44e946bb8d62)) (q (ReplayFast.packedGroup 6 0x1ad435b8a2f098e1a9c1b5800713a603b414085fb0c75088e1bb83710aee049c01686b10d6e1b6c0b8805b140a10ac05240f38d621adc3a586b314620c1c0b886b5145e1a9c07880f31266060c163832706b21ac435b809f138601ac35a8a2f0aee0ddc1b881270446095c434805501de0c062d98a7484af01ac35b86b1045e08ac4c08ae51319088e35b86b100ae016c434822f1301027e38686f90d621adc0b886b5145e027c45e82230aa2131c5128ead01e203cc4998183064e0572111c6b10d6e1ad451786f9013e22f416486b3146217fc3ed86a70aee0ddc1b8863b0c7e049c7c4812301ea03b400340ef80aa015c4b140ed8d621ad435b8a2f01de03b4512861b030503d6028804f12c5027e164817109a60334089406b8d661ac435b8a310d6a28bc78a88bd02e6134c16782231386027c524809f00d61ac435b80f51266284c78a88bd02e604bc12b800713de1fc409883230d9e28ac385852d02b1095e35986b10d6e28c435a8a2f0446270c2ff830100d6284c353812f000e27bc0988a2b0a12196c33d409f8d661ac435b86b5044601ac5098f15117a027c00380c90c1e1b0204fc6b70d623c5445e80f51266037c51280db00d6027c50985770ad2164c37d84b8844701ac509822304ae3b24562800684af088c03586b10d6e03d44998a131e2a22f439f80070186095c5418ace8e7f088c03586b10d6e284c3598a310d6a28bc2bb85710bfa286c24186fb8196001a17ecf911569088e04f8589013e088c2bd82fd0aee3e14111806b14263c541b8836b00ba02a413e822300d6064c79d8f7c860b05cc5ab42fd80d6284c78a8063148d088e35886b7013e0dc41b5827d050216240e3818b0bf6263417e822306091b1e35a86b31dc50c1635886b701ea24cc78a88bd0306037404f8a130d6a28bc35985770ad216542c9860d08f212d4512810713c9088e35986b10d6e28c4182806b01ea24cc04f8a130d6a28bc78a88bd059e134c0b986a706e20d8c0d289b70656088c1ac874d0d8e1f7431d861511e20ae217ec6b10d6e027c2bd857707c628142ca886a81ef1f7c37d406b8d621adc78a88bd06e20dac007801105fa19dc13e86b10d6a1adc5178f15117a003c00882fd0bf60b3c26986a706ea00241b880f703c6166431f87dd0d8e1d343ec86cf0e7e19dc07a8933013e0664125806b03060374193829685fb1acc35886b714621ad451785770ae20dc41b5876681eb284c35886b701ea031c0038011001e3c5445e86b314621ad451785770ae20dc41b5876701ea3b241ba8371001203dc50b81e280d7027c35886b50d6e28bc78a88bd059e05cc3598a310d4e09540d289ef136e0bf41908359044e088c434806b131903de00880091e2a15ec2bb8a4281eb284c35b86b10d6628c435a8a2f06e20dac1b180f715c20ae407a8007001e09f44e185ff0cee3e0a570c593013d29fe5888b2e81ef027c2c980f68d831acc35886b714621ad451785770ae20dc41b5828109061b0207bc183013e284c35886b50d6e28bc07b800714fe186c5128b1315c129264878511019a292446681129627057c53d86b70d62284c07b800706d60dc4007827d13863c5445e86b3019a243c03a80770b952b862bb856915bf165425e4ab794ba043455a40f78d621ad435b8a2f0aee15a455b861b144a03dc06484b8956f1ac435b8f15117a15dc2b480c101922b4425c8eae94ff2c4c35b86b106e20dac007827d15c22adc13389c2813f284c53f88f114fe284c35886b71e2a22f41b8836b013e001c79b8adf1ea23e1e06382809ea31adc35a86b30d6215dc2b4837106c63b2415a860d030603845128451096e164425c4adf8d6e1ad435986b11386183c35986b10d6e28c435a8a2f0bfe2b7a79bc6b10d6e284c53f80070d6628c435a8a2f158a270c2ff8f3715bf031c56f4f37942629fc0038ac50ced3abe0708a24958b0dc41b580c704f92a0e06e818294ff3c542bd857706ea0dc4007800900220764521ca471eee27162c383da8ecf122414386c1943627144e1409f813e2af435b86b114fe1b044db8eaf0812178a360c37506c6163410d409f813e29fa050c0cb0501027e55e8ac51e2a027c1058a4314261ac435a86b7145e3c5445e82cf09a605cc016800901520454434805d00be1bec0d983a90d8e067c36e872501421b0421087670731290e1b183750436160c7a8409f957a1ac435b8f15136e027c7a885831d5d027e35886b50d6e28bc78a88bd059e134c0b9802d0152045443486fb044e027a509c6b10d6e290c541801f0042022c04689b70bc6284c7578abc94271ac435b8a431e2a22f45418089126602345098537011626dc1958023002e00847a88599003e1ad451782cf09a605cc3538f370c2a18f43ec86cf0e16056a541c6b10d6a1adc517857b06ee0dd405e8041007e258c2d98a9294871ac435b8a43002e0d8c00c801b003a3c5445e8375043226dc5418a7f041e3cdc2c58a9494873e6435886b710d23c5445e8f9b1f0e28140188a3b000a007c0108a771486161479b4f879f0e3e627acc37506c63d627cdc37506e200a42c381e09f331ac435b88691e2a22f40b98981005e08bc7cc8a471f36027e36386dd013d3e6e117802f0d621ad435b8a2f059e134c0b986a70af615dc37d87290fba045406d8f9b07c216640e0863d0332) (ReplayFast.packedGroup 6 0x5c247867b9412166c549448f8af615dc24783d88c731ac435980f51f12230400083770af615dc1ba83e70cee28241f08639004602f403f46778d621acc7c488c107ce0dec35a8a33059e17ec02a86a706ee15ec1ba859b0d762acc018810d10da24b456543e78d661ac41bb857b0aee0dd41f18a5f141221b44358023017903d635886b30cee271c35a8a3300aa0ddc2bd857706ea0dc41f380f5024e0f8c4608a090b362acc33d8a5b006a04344c28acb03c603140c6800681eb0f9c35886b30cee271c48886b5146601542bd85770ae200b436082cf09a61b3c2cd859d141226141ec805300b203d44368233085a3d540678a1f0902001c1b8836b01963e5403e46cf87ce19ec53a86cd80123daa362c009000d1b0601683e70d661ac448881710bf61ad451980550d4e0ddc2bd857706e2230409186c107b2015c02d886d130a08cc216859d059a029c33d86e109621e7451487e312491b061bb83710aee1ac435988c102460f9c2fd86b5146601543538a090852166c267867b018a1b044c28231059a18fc3ee87df0f7a17aa360c6b10d66230402780068cf71acc35885770ae2120433d8a1e87cf1ac435983e71412015435986b10d6a28cc2cd8b3687cf0dec35886b30cee271c48885fb0d6a28cc02a86a706ee15ec2bb8371091e049c1f088c101ea0b3c26980110c72282c04284250a1e3bf44c2859d0c7e1f6c3fa877707cd18e635a86b31f2d123e35986b10d6a28cc247849b859a0b3c4c2805b1181123e1e4802d0d8e17ec35986b10d6a28cc02a86a70aee15a431c88c109a6123c2ce898500b221b4119842d0d8a18ec30a84b51452126c5058385143e033c55786c11555126e0b8850f014e1b8c36f87530f821e7c37e856109360452362c055085a08cc0b886c4891f1acc35886b5146618e446084d3079200b436381710bf6015435385770ad22acc5a3863f019e1f743f18a1f0fbe1e741c287970dfe282c08a84250a1e036c24786cb896e28a231cc3c9005a1b1c0b885fb0d661ac435a8a3300aa1a9c02b805b10da2614119842d0b3a2d1c59586c10c721b163ee87df0dba029a360c6b30d6215dc2b48615092a12d451446bb8852166c267883c8cef098c33b46b98572131a33dcab3163a11a45a345ff96562d1c5658497145117f631980f2898f03cc4f443018d661ac435a8a330aee15a41b8836309720ae451481830c36038c5684257801a0f241c640f581ea3e2a079c6b30d62293c0798a2881eb17ec35a86b30d621a9c2bb85710ad20ddc1ba837106d608240a980f5000e03040648301024617f443d88bf11821444183867f0fe61b143ed85ff0306164416384b9116e095c263863a8bff0dac1ba820901ea001c060867a86030dac1ba820901ea001c0608ec906020dac1ba82091d922b042c88eff0b2a2af22fec36b06ea082476480f5000e030406485ff0ae20ddc0a985fb00aa1ad435986b10d4e15dc2b486b90306164407084b91452289c48585fd019a16744e08ae512f91ae61b58375041219ee76482228bff2a6c2ca8aa515c6261c55141478a220c1c33f81470ff61e7438445fd859e1ae22a8c58707c5095e35a86b115b903d60c7867681e7038456840ed86ea248a048c0c51d69023e366871280d72bdc5a8828d1619015635b86b10ae20ddc1b5806b00aa054c48740559efa1ac435a86b7145e0dd41b1836b06e2015406d808f1e9a22f42bd837700d602fc43486b3146202442fe8a1b1eba095a048c0910d621adc1ba836306d60dc402a80db011e3d3455b88bc812315ec035857107f21ac435a86b7145e0dd41b1836b06e2015406d808f1e9a22f416784d30d6628c418385110d4e15dc2b485fb0d8e19fc3f986c50fb618ec30a84b9144a1264539408f8d661ac435b8a310a220c1c0b881490d621adc01680f3143603d445e86b31462144418386b5145e134c1678305019a270c02a80db0d4e15dc2b8856906ee0dc41b583630e0a1c2436286cb0eda1fec07685fb09061224140837b01963df41c28a05011e19f412a89ef0cb628ac2278a2501be24cc048816d15a60f02076c7090d961fec35886b701d903ce35886b50d6e28bc3598a3100aa036c18385110aee0ddc1b880f3099605c416780cf16ad0c061118182856b3d847be4257940a00c451b422386e20d8c15a8593057103d602a80db1d5903ce09188bc81df113c240409f8d6e1acc2e540558d661ac435b8a31060e144435a8a2f0d4e0dc41b580550d8a1fcc04f86bb0cfe1dbc4e1409f9efa1adc35886b314621ad4517830700aa1b143f985110d4e19fc2fe8a1b0bf6027c2bb85711139027e02a86c50fe61acc35886b71462144435a8a2f0d4e03cc077809e81e701ac35b86b10d6a28bc4b1830081df062c7c540ed8d6628c418385110d4e19fa04fc6bb1385015635886b702e201ac35a8a2f0d4e15ec2bb857106ee0dd437c87db00aa22f426982cf022a044c01680cf017e286c4348031140a03b41f1809f091103b61c28f7c813f17ec2cc863e80ab15dc1bb8371024601ac35886b50d6e28bc2bd837706ea027c43480bf01de015402b8300813f1ac435a86b7145e027c4e1825701da0b34111898081db1ac435b809f138603cc51286b10d6e1a9c3ed86b5145e131c2bb837706e20dac09380ed001603d414385fb0c7d03b67c483710d62))) (q (q (ReplayFast.packedGroup 6 0x1acc35883770aee15c41b8836b024e230400380c9018e29bc1408a1f01a2271a021c0290d661ac435a8a3300aa0ddc2bb856906c600b4021859b0b3a28244c280f500b6016402988c110da05cc16784d3085a029c36f87c10dfa045406d816d126e037c5148f6b096d021e02786b30d620dc41b58911019e033450f89c7070a0a1c0c580868117013c35986b10d6a28cc2c982fc80871acc35886b51466022c24d808b01ea2a4c1ea80430d621acc01681ad0f8a1d4c39587bf0f821f8435a8a330d4e069c4c2805b03ae230426980410c7d06b602a86a70bd5069e0e081990089015e35986b703ee172a021c02d009e1acc35886b5146601541bb857b0aee15c41ba855b0aae10b4212886d141602ec02c805700e601c44c288c1131e24441668303060a033c021415995660a1c13689c681eb015435986b1046208cc4c2805910d9022e0458a92811b013c35986b10aee15c41bd846d0085022e35a86b70b660734022c5830af615a41ba83630089010602786b30d621ad451985770ae20dc41b582870912271c3008a1e80531acc35886b5146601540148a090b36010454940438912287a020c6b30d6215a41b18377011600640b6893702de006c00e802d00aa1ad451980291412166c21486b70d4e15ec1ba80410b6621b40218233118202342f485cd008b105410f8044811b1acc35886b514660b3c26780550b3610a435385770ad21efc3e187c10f3a1f8437e87730c7a04541df8615093a0c02045c6b30d6200a450483770af615dc1ba8371017a21b40458027024a23040188a3a8117015435986b10d6a28cc0148a090b362a4c2bd837500521adc35a856906c616cc2c18415008a069c10f40458d661ac450a80551376174c0ac40298af615dc01483a1011a01142c183e0808b00a404685cd0742015435886b3011621b4216823302ea1ad451986a706ee15dc2b48363005a0064023804502da261446089370b3a0b3426985e90f7e1f043f086fd0c7a045430a85fe80531ac43598a15005203d47b681598d621adc2f18a9481eb1acc3588a1501ea00a4045886d0d6e0ddc2bb8371024a230451d8a95005e178c7ac898481eb00a402a841f0d621acc045886d046605d435a8a330d4e00b402389850b3a17a405280f38f8603b63ce86e081170ddc2bd83751d9d00a600280010d661ac402a85770ad20dd41b185cd0ba626ec10f8a4d035a009400d8029118227a47a58158809f1acc35886b51466015435385fb01ea16640278f89118205cc16784d30c7e1f743ef86dd0f7a022c020886d046610b42f480a70b9a00c40178a09130a023450a8f5901d902362bd856907421052020c6b70d6a0ddc2bd8375017a010401f85b281171acc35886b5146617ec0278f8911820b3c07a85990d4e134c31f87dd0fbe1ef436e817300aa03cc436808b011a26ec50a8229083e174c2f440f3846610b405140ed8ba626ea027c0f50b3217ec35986b10d6a28cc35383770aee15c42b4837106d60d8c079802d0b1203b41e5847f02a624440b8804f11820b3c269863f0fc61e7437f811501b6161425e82bd098d013e359857106ee03d407980ed07aa013c35a857706e218e223fc0f501e603b41ea804f0d661ac435a83770aee15c41b8847f118218e6091860d09020314003447f81e600b407a85990bf61acc35886b5146601543538173059e134c31f87dd0fbe1b7431c847f10d918e635986b10d6a28cc26982cf01e600b40b985fb01ea1664353863f0fc61e7437f811501b603b41e583770aee15a41b180a902da24dc2c285ff81be0c0625e8a2881db013c07a80f30b1216642fd86b30d621ad451980550d6e1a9c2bd856906ea0dc41b58363141216cc21484cf03ae161c2c1860f04fa03b44e988c100be0b3c054863f082a087c3ee8a1513761f7c2e982290f7a17a2076c36b01ea03cc35b86b50b66075c076404f81e603d42cc85fb0d661ac435a8a3300aa1adc35385ff141216cc267804f0096230443682cf060117fe35986b101ea16642fd86b5146601543538051009a230443682cf09a60c0631f87dd0fbe1ef435f40f381ea15ec2bb8301138a03cc18088f1070e2552079c0f50b0e0c0435986b106ee0dc42bb8127118203d42bd856906c60f6c36384b70b0a03cc4f485890579123e35986b106e20d8c35c43018d661ad41b880f50d6e16cc2c4860f1ece3e2a0acc4bd01e503d635986b10d6a28cc02a83770aee15c41b8836b01ea054c2478159024e23041808a090b362acc52d8031021a21b4565806911e10c0635986b106ee15dc0ac848f06d615c407a81530af60f8c1f08f770d8e001c09480c1018e24dc2c8830082b3123c1b5857106ee03d40a985fb0d661ac435a8a3300aa1a9c2bb856906e200b40048007025e032409481310182031c4f88937145a048c180832302de14b44608615059e134c31d860d0fb21204400837b0e161aec0ac8a0901be0f24365448f8d661ac435a8a3300aa123c00b867b091e006400e86b30d621ad451980550af615dc2b483d9008e1b1c4c284b70b3a17fa247c6b10d663e2446086b5146601541bb857b0aee0dd433b8a0912520f844c28023126a02f443640f58d661ac435a8a3300aa0ddc2bd837501ea3e24460848f0cee18e450480bf125221b449a8984891f1acc35886b5146603d44888055003a) (ReplayFast.packedGroup 6 0x15fa0a9c6af0bd104be21f80ba824b182c28e868881eb05e40a940a786f209bc10440a18212040c00c82db024d0236065845a81170c1c33e40878a9a0d0c2c286a480e300344df4057803e024a027c5611de60572023c5611de2044a021c0191379010600b80af039e0182014c047011a00a435986b100aa010401680170152001c436808b02ea08cc21680a512221b640978129026220044f88937145a1c2c191852d02b5010635986b1009e15dc02185710912287c046802906ee15ec1b8812711820104488808b019e001c5548a3f00460f6c55583b114110106027837106d61ac43598577008615c42448a1f0d6a28cc0508601138e0a041bb81271182010404680290af6031c003802307ce0f6c50489df010e263c436807100ad028635886b306ee0dc42bb81271182013c046802914ba2ad40868acf013f007c478408d8086002400780408117010c02786b30d6215dc2b8837106d6122450f808b01a6033c4e388c113a60a02045c6b30d62013c2bb80430ae2122450f86b514660dc41b58ab51552180423389c701422aba023c6b3108a15ec021857107f101162ca821a8087010c02786b30d621ad451983770af615dc2b8837506e20dac00680110026054c05f8287024e244443689c71182033455a8a3f0c0200c450f83871411010e022800706e200a400f802100860d8c02385850579014e39381a0808f1ac4359837706e200a400f8577002e049446080430b0e1ad44f485fd0aee15a42c284bc808b014c021804f0d661ac435a8a3306ee15dc1b8836b008a2ad41ea81271182011c50f86010119014e0028043008a0f540c54047809e15dc2b88483019611440628585091d0116021804f0d661ac41bb85770ae20dc41c784830b0a032c22880c5091e048c4604043809e1acc35886b5146601542bd857706e20dac0218045143e132c045859b0b3a28244c283e1008e0164029805b005a03d4003886d118205d421680a5059e1b7c3e086fd022e0344046cf87138d022e55986b10d66011450f86b51466013c5a78601138e010c014857b0aee0dc41b5846b011a0a045a38013071e032c003801707c1011601486b30d620114045808d1566004c0038017003e3e2452d8acb021a2302045cab3009e2d3c35986b10aee15c41b8836b0906032c04540458086013c35986b10d6a28cc02a857b0aee15c42cd859d141226141f08385070e011c02c802d01ea282c003886d084a05d405286e30ea61e7c241845108a628a451685071ec9010e01480230086001c021809f008a013c2bb857101963c1a021c00d0026010a04fc0550d661ac435a8a33008a28242cd80290046013c2bb8571013e004c1c788e5000d0116014802307921acc358837506e201144c2859503c1022e1408b0d04d6271a022c0430026013c35986b10d6a28cc02a83770af615c41ba837106d606cc0ca81930eb6230449a886d017e01cc77b8391014229ba021c6b30d621ad4519805506ea0dc40f189850b3a0232014c0290086011404583cb078e010602786b30d620ddc2bb857106e20dac1438127008212244e388c1014e2ad2045c0450052010c02786b30d621ad451980550aee15c41ba837106d60a1c04689c70b3a26140f181db0792016c04584891182029e0688a1e813f013c5a78adb0d661ac41b8836b04fe2c3413489c6808b00a435986b10d6a28cc02a8a090b360114046c04f169e2b6c35986b106e20dac0ac40458b0e010a014c17f008600a402786b30d621ad4519805506ee15ec2bb857106ea0dc41b5804510da02f405d800b013e28242cd822d014e161c04640a7871e0e342418073000e02840cb409f809e1acc35886b5146601541e483cb00b202344c2859d169d0116022802d00aa10b4119817500860e4c35986b10d6a28cc05386e30ea61dd404f8a090b36133c1df409f8086013c1e483cb152e023635986b10d6a28cc02781a7011a2c7431b8591164101160218029009e1acc35886b5146615dc2b8837106d6011400780871412027c55a81ad078e12245548a1f08ce180455789c70df60a020d6c04f0d661ac435a8a33034f164417e409f8d661ac40438a090052062a043c6b10d660ddc1b88577024e230402786b51466015401882cd14ba023451f40458d621acc1bb83710aee049c460817f009e15c41b5815314c6244406780cd143e271c244837b0d661ac435a8a3300aa0dc41b18a37059a00bc5048985070a29a404f40438d661ac41bb85770ae20dc41b58043010e049c0a988c11222298c0678a1f056a1ac435986b514660154504859b1526162402240878d661ac40d389110af60dd41bb8043017a21b435a8a3300aa15dc1b88127118206b40e6837b059a2824180802f130a021c53d4301808628ea166c4d3085a08cc0ba859b0062029c1e0821f8dc61d4c3ba41cd8d621acc1bb83710aee049c460804f0af615c41ed84891412287c01880cf147d06b602786b30d6215ec2bb8011001e0f6c0208a7f1411069e01486b30d62069c003807700ea015c4c741a78d661ac40d38a090af60dd41bb8043017a21b40148003009e1acc35883770aee15c42b48371024e230447880c9026200c424184b7145a296450f84471451069e01480430aee15ec1ed801103160f8435886b306ea0ddc05e886d06e2049c51f88c1005e16bc4c2418b809e)) (q (ReplayFast.packedGroup 6 0x1aee16c8f4e8c7f1ab431f463d8d5a18f20a4c1710291052e0b8814a8d1f1aa434746918d521a42051c175014517ae35785ea822f05cc08b411382e6044a08ac173022919fe355867e8cf31aac33c45e78d5e179a35cc79d0ee51ade3ce87108d6b1d1c39e46b38e8e1bd2353c7470dd51a963a386d68d471e4437946a18f221ba234fc7910da91a263fa878a8cfb1fd43bb467b90021e2233bc7b70f91195e3f587ae8ca31fac369464f8fce1f1a326c7e70f5916063d485808ac31e7c2b0464b8f321582324c7970ac118ee3ca856086b31e4c2b042cd8e9e0d620adc16f02b5055e0b78156814b05d4052415d82de057215ac429056901d603a82cc845b1ac411641258d66049213fc17d04fd04be0be812e8c73004c1c740418016010230cc6af0d7d185e0058afc817f05f405f40b982fa02e205ec17d017902ee0be80ba82db05dc0b645f98d6e17e2093c17b024d04860bd8120824705ec09145ff8d6a19422fec6b10d4917a635a864e8bb31ad432645d18d6a192a2cec6b50c91166e35886a28af71ac435045778d621a7a2b8c6b30d1106b60be81ac8ad31f7c39445578e920d62267c3590ea61d42265c15f0129131e0548080882f160475987b48823105c2b3841088a316d4228447f9d761c5a035c02500d5114e0128108830716d43468182882b3aec39a43e7893a0e721ecc01d07cd0e9631b862286ef1cd477043758c461d941b8c7b70fa50dae0068f0e86c716047c687148447088c3b1434f9e4e068a111c7d10f69076e75887568307198c35e87ec80ab007c26540298052015435886b305ee19b202ac37506c601542c9858b0436164435886b3005219ac35a857b0aee15a4280840d15220f2c11184b70c65015635886b3005219b417b805480d70aa4084405580d616542c785890d621acc014866b09d619b417286b70d6a15ec2bb8569026e04e4280840d096a2a4401083d906ee026c11181a9098e2cfc0c1834f00aa187430c8a210b9e28320c1cb2b161a2d1c5658495051e3c0a035c6b10d6600a4335866d152201ac0c182f70046161c1ba836304360dc415b81370272026c53b839f074a132c1b5834f162a076c5a841838d621acc336866b09d601ac20a82f706ea0d8c10d86b70af615a41b882b7081a0f2c1b5818313aa11fc59f441585ca0dc41b18af916aa3cc417b8b49056e2c3c1468f030916125424c8b2d159a008c265406b8d621acc33682f70b1a160c35886b30cd613ac33682e50aee15a41b88363056e04dc09c850107b229dc25a806b069e10541b5c36b157a28741478ae680d72c345958b5100d63c445a340558d6a1ac402a896308a6167c50344c78d6a2cb45a68b5516920d3c24a84c70c3225e439889fe899703040af8108898f1ad43588055144e16744be449b8182057c0a1448f8f4e11321bbc3770af60dd400f8101000e02547848049017d10963f58f5e869f1adc35a834f13c2273c2ce89d0882b007c084436b943a0a3414a8ac0869f1adc35a894f12a2166c4a443019e0a0682033c2891ee100a635b86b300ce2a445a28b390b7200a42ca8593069e2cfc34685c503ee0c041b581af0b021e943e8872f03ea0b941738f7f16150dae59f8b290d6215dc2b483cb158e12f424e89b086032cfc59486b10aee15a4105830107962b1c25e84248053019c59c86b70d6a15ec2b4837506c6086c579820f005216142c88b37081a0f2c1b580c714ee0f6420a893b127e166c4a0436b958e2d141b5836305f22c2c11182e70516264a014c06716722bcc107837506c6086c5a286b50d622cfc3468055137211fc2c38b37005216740638a77128911fe2bd85770ad20dc41b1840d079612f415e81da88a71ad435889631305114634685d883b71ad435881db08a2186430b899488a31ac435a81db0306186c4d84425893a283a1e5c01f02be026a014c37506c6019c10d86b50d6215c42b4837106d60be415b83cb0d1a01544dc80290b3a140c4a280c914ed0f2e57c8b0f051a0b9c4c943c79e66068a033c6b70d6a15dc2b8856906d60d8c2c1858f0b16163403383cb04162d1459b8af3167e2ca42dc84511666140c25a8495084a0f1c17c80c714ee0f6420a895d12ee166c4bc4451819210547a043df8f5616021e5c58d00ce162c2c785830d6e1ac41b583630bc60fec5a28b3f165216e41ef8425078e0be40638ebf0916125422d8b32878f2cfc579837106c60f1c58582b7051a0f2a212c2e505ce0f1c58543df968a2cfc2dc8af30ae215a4275850301920f7c20a85810f461e943f587d10ec21c843f6839d034218743314415966e2b640de89e714ad0f9e005800687bf0ddc2b8837106d60d8c17282e71616098415e801f02be015c0038f6f02750f662bd857707b20f841eec0171e450f2e35981831392195c4e543c786e20d8c06382610286057c15e438580220e32014c6b1005226cc32d899a869f15ec2b4858f0b2a1032182c3af06fd0c062eb85d300a9019e2bd856900ce16342074219933a27dc2e889f280cf1adc358837506c6178c2c7821880cb019c000806485fb05c406782cb022d0b3618b80f4856b1abc118859f0bd509fe11f80ba845b14fc35241e38a8a12d20edc9971d9626b20e6c72d03e906b622082470179069e1ee857507bd062e0ad870b10021b6438180a3069e05220acc4370a2a) (ReplayFast.packedGroup 6 0x221408680cd14ca251c09d80ff14db095413e495b800600042bc836f02ee05e41b4857306e60d840bd8a6d15d2292c0078ad503b22a9c0db88d1110a04340678ac312b604f40778100952f11b454ac3bb0c6e0e043d885a49527003c102819695230ec44df4a8982be126c0608a878276146628c80f495070174031843f04fd12fe1688194897712fc2b284ba94ff0cac0ae4a7b80320422100c20303fa0a120fdc1fb04020a1253bc46714eb1124539cf13070129a619e85450c6217f2092c31502491ec638e87b094c71a043364a5f89b2167252ec4970891296e353875c94b3006c0058a5705b6065252bc05d025e2662527c4671429293629f86690af5292627184df0c71288629d8a20948f10ec05f45238a4603d2521c757070128fe28f80f49477065c16c819293bf277c3a84a378016074c0ca4a33800a007c22d8459145f135425e443d887a17e2516c315141928a600581c7145128ae28d83789453064c18881948d4b1a943ae4a27821a00f2512c3af0701288626b8158943f14541fc4a1d85a60c2a50dc33b01f6151c0b6430b847a0c2c1424a1788da0e024ddc17702f626ea50ac3831e26112a3d6c1b7033e1eb438f45df80260c542dd81250721152e2e285c7062a14842b844118bbe10cc2fc840d0822091c2a580928bbf10cc2ef8a13847617e2507cf390f6128362e485c5141710e42fc46b38d661da2504c01911e1266e2dc899a8c373ac475d839b0c360682503c4d90bd112e626a844f097127fe06284b308ad27de27382e1024d261e0de85a5130e0682466c4e70245041e46681128207040c0028106870b0fd41c249f18a2a146c22c49ef810a01fc11f80bc90d317b42e34029805221a2341c0290d051dce01487728f4700a43d147b580521ed2292c0290a4905660148158814f00a405343c580520f1235dc0290d7515fe0148f6286f300a42bf428580520de2141c28506ca0a0a1cbc495072d1d4e3a981f493d31c743e549e787fe27960ad808f0ef52786303844b13bf1e0c3e549d58312274e382844a932326441c049d187f60e624e7c1b3032923261978690918709ac4db48779192037443b48719186037c43849cb8192140409e49c98152017a4e3c6c90e0d27160de819e9387004c0c949c18f06112a4dfc49d052a014a4dec28b049d26ee15480fe898f00242634417882e11424dcc467070126de76f8739049d0afe15f838093670554105809a891f126424749b1802e3daa4d6c01b000d2676762838293370b9c76846e3851e1b8a4ccc01b0016071c03149938016264a49cc171060624e24cbc64f0f4126560dc819e9327071c0c9498f84da061a1e3c3fb078d2636790819e930f3cd43d949838512098c12e47ed83661fb230fc6370c3d25e63aa838092c7083c0cf4955841a18ea4a8c13b00d2024a4a0c20f03451886310893f86e23b7a49bcee70e2d24d679f86570b4924ce3528768900b20bc402464b875e3e3a324c2d70bd10d460ba864b0c921b2407b80a506a2045a496c013071924a65438a890afd249628080c908b1248e04d8095121708e405f48e595962b241bc48bf89b6049a45ec28d034122de14a81a0913b117422b487b8a02032422d475383ee1d4a436c36706da0a02435c28f04a521a6188823506f1211631b85a4907b182c337419d851a0672400c4670c0d1fee146824e8feb119c67147f384e60bb23f6c26303291e960d081b30f491fae0eb81948fcf0dc439147a58f4a06523f1c28903411e6624c87988fc312541cd47df85b207823eec27704b91f6e13c81948fb310ec13f47d389160e723e8c0cb04c11e2e1ea878a8f9319bc336833d04591f1e065825e8f830dfc15fc99903090aee15f835d05751efe1478ed08f7b06f40d047b788f20e423d5c7ab08b11ed627a84fb0afd1ebe28e866e8f5b3b6c3c947ab80060e423d4c0ab00f91e9e0a6813a8f4b098c127468b8d1618923d1c13d02f2053c2bf479f8bb216ca3cec46b08911e6614a80ea8f2f08e410d4795801a0f241c74793836e06123c8c45d0f0211223c5c00d071d1e26217838c8eef0a540d142cd8d6e0b32358c3710d611b5e36b87d48eeb24bc1cd477380220e3c1c684d50a3615fa3b7c269049d1db61d4845d071d1d9e0db8f408ec7188c2d081a08e7f0ea439f838e8ec30ebc1cd475b87720e6a3a9c1b303251d4631b86048e9f1b5c2c0474d871a0e441d4845d0e970e6c3a4cf1f08911d1e0af80568e7f117422442ed85da097a292c2ef0a491a0e338866f0d361a0c1bc473d84f207140ca4731849e0344224472f84d6093a396c43b0179149617a83788637149418d80f48e57031c70b47299d8a0df21f9c3f307211c9e1d4839a8e43098c308471587620e6a389c46708d63312388cd9b08d23342385c1bf03091c260d981848e0b1e0c38d46f384ce1bca37fc46b04d61bd657584488da711a436946f3849e1bb676e81888dd70aa47c046e98c6e1b8e79f87cf0c451b863cd88068dbf09dc36c46dd80260e4236dc63708d61812365c0270d951b6617b80c704bd1b5e3c184488dab004c0cb46d388923c4c1c146cf849e1bb407446cb801e23c2363c0c304c11b062f386bf905e192a358c625089a1a2c2758670831705c40c540a78622029a043c6b1010d051e0b8814685fb133417e408b8d56022a35ec6af163d)))) (q (q (q (ReplayFast.packedGroup 6 0x81c0ff828495370ec45bc4a9984d209b462f45a19db63b143278187070216843024a85855203ca540c20f132929f6065825c94f312543a74a6d83720a540d087e7074929ae13487fa94cf0ebc1c0884b0fc129961d88a618702212c1cd4a59875e28e252bca571e8129360dc8a4d03e2295e1ef8f1703ce0612526c1b9132a3d0438f8edb03da06124decf1d0891121e13489bc890b121c2b684848c03061c30085a49497076c1c04a45892e215a519c1b9075e26424e4c1c714ad19f6357867c8d8305d436042cf82e60b3a49cc0231465143e287893892a300044a848e5838e2962341c8970d05028e11980a2845308a447244bf85a612fa4a3c009141122b600489c8828f1aac0a341df885a22b20eec1df06da07721a3c3d1068d12e629d84b88117144404543178186251a03dc31700f517fe26f85fe9483032c22b48cd85c2233251ec337149901d628f80748c37186c2d24a3988ce1d263f084950e9128d61dd8380943b001c02f80c113ab0b7c09149c7886a02ea4e0c003071d03ce061825c814710b405180f3115926ee2358f0a92b712741cd4947855a0972494c5170ae1239e0078205032523962e9815291930db41b38a6c8d7f15ac1b08585106119fe288867e8af715ec2cd45098a1219e233ec42d0d7e18621f4c63b0cfa0fa2462c7a10c9e181a2bdc58b0af522b611985e68d8308cc21686c091431a34312489782ee05e409f44d383ae064a167c2cf09a63d6a44ac53911911e7616882bc8e2712543ce47118e261c42446c0c705d6097a43fc17302de125c0734857875e1dd2423c2db09c2049a418c5830bf901ee03d85228bff0b7430485fe8f2708fc05f474188f611f41bc470f862209f2383c6810cdd177632b87168867177421985f88e07081454983f50bbf171c2ef85c88ddb000c7bc45538b6e16022a8c2770c250fce00883f2884f031c12f82d104c110262b285670aa20e9a1a6c331032e28740ca434788e20e3a197c4690895052e0048ec0808b13ac2b9856b008a11142818a7102ae052a181c0c71ef5055e008817902fa3e4a0a5c17d02ee05e40a5807d0006003c09d82e505ee2c1c56b8b1906062ab20a5c17902ee07dc102815700f2052c09d80c7160e2b5c58c832f1559052e10282e505ee2c1c0a58ad682af05e40bb817d040a01fc001813b05ca0bdc583815715ad0d16797877e865f11a413389d48607099c2348f0c852f11ac4e0422b892e0a2c37f418b836e1f02022c0451519052e0be8179029601f20abc17d02f2020c0a5c1f7155a099c077c6ed04a10116077817d02ee05e41b9836114e201fc0008093012a052c2048044829729c4000815681df05f40bb80ef012a29c40a5840902af15e42be8b31164a03247b58ef700122c641ed8a53076203320a5c17d02ee02542b5857d081a024c1b083730089044e133825081df29c40008021002e008c077810787ea2c62077c3e502fa05e42be857306f60fe403e81f7040a03bc38d871d06fe294c1d88b2481df2bbc529879315ad03360be817702f205ec0008003146a29c40078009019a207c4088107019e213c08980ef0279044e0be8177105a05ec4088179103e0dbc1b4837306c2040442880df1572290456188c514c9041e0be8177019a20b40bd881102f2207c51a800300020d84115815701de062c4278a990a1a133407f81070226057429c813b052e215a089c70d0e1e3d1c07b814b069a044a14bc6311499041e1a28347020e052a0c5c00106de29c41b4836106e6003c54e8009147a03340c581b7154206fc2c48ab0834b14e4197815a831705f40bb882d02f6204406e884706de0dcc41881d9034a062a115c17d02ee20b40bd88110202214406f8a988317024c53c40cd955a28d458c8a71001e2b5c538800914a605ec0bb80cd10fe05e44398a71001e000c1b78369027a04ec472850d01a6225413e8255112e0c9c0c583030456052438187071d7a1b240ad85530145062e0bd8177019a21fc44a8a7106de0da4007827d04aa225c1938001000628d414b817910e60d84446818900f21c5c4508651084e00f40c581bf036e14cc29c88a7115a1d04526858515e923961c087570eba1944353803d01ae08bc17f8181111a01e4450850f084e05244e380a291c7095407f48c5837e06dc472858915751d062bc856b0b262b7a14bc17b02f221cc1b7817706d2040407f80ef114a034c536889482af05dc53040cd8002000c0bd817702ae28d453880091496043456180ff005e003c06685790ad60dbc0be83690afa15cc4ad89bb160209f41338947034a024c49441578002000c538800f0012055c0178a5282af03341b7817702f20da41b9817b14ca231446881d9033228e40d280ff11ce0374162832711c609f412582970e821adc0ab48e382f2238c133825d157d28e60bc8177019a0dbc0be8369012628e40868a7d13762a1413e826711c503361b7817d02ee05e41b9817b148a04340178ab901fe033453588d0819b05ec0bb8a45021a2ae407f802f06de05f41b980cd14ce251c535c1d9034a024c5404a6782f605dc07f836f02f20da413e8255027503467628edb070203440c34a65819e03344c840ef8af215cc0774a6182f204f251ac01114e1256e001800106de05dc0bc836906e60d840bd895b0026004453381d914c228d453581b711a2) (ReplayFast.packedGroup 6 0x3e32132c5950b1a09940ce85911f123abc6708f8a86472a4c47382cd84c606cc7754265969a06760ce84690dae1b8c2c8858d0b0e0994145810f1b62099c5a489b70b6e3a9a132c5870b1a11a4002800304ca099c166828d0ff61bcc39d873303ee1a8438e8edb01b2035c1c183811662051408583e5075206cc0db81b9010a018c5b142cd859a06e47d742cd96623b6c7db87a084cb16347b3828d08d22c1c2db88c31e163be44cd8d3909d60b943838f5a821f0a2c24c84490efe1e147ab8eb10f9e1ad43cc80e90eee068431287fb10d605bc191810f044a1aa40d282650599067636b8591162a161c2c6819c96170d0c2fe419d9a4a06747be8a4d0b6e34820cecb0b161a16dc10781b907be3cd40ce4b158dae1b8c2c8858d162a334c6678ce18b6e3cda36bc6e30b223eec36b858d0b2a11a467082671bf6361e14784990de933866c48d870b6e3b9a36bcfbb0b2216342ca858719c2339466f85b70dae3e146714a5b8b6a296a7c2cee7051e12647c24fbb8b2a3ec27dcc7390b6e3b7a7dac1f70b8d3c7e3408f1f0e0d1fb634086128dc7164400186e31f6a16342ca8f6d1f6e1fb42348fb29f6f16dc7474fb58dc616340608f989f6716dc6874f6d8b6e37da371c591000616547b685871e421b8c2348f7a8dc7339466f8499051e3b9c77889b70dc6117413186350c22338a3f6c49908920a2c3f64f77821a03a27b6cb5508d216542c8858d07be1ad479a80031eee3db47d887fb041e273e13189cf03393ec60608d429f5f03046bb4fad8392064a7d5c69f144d3ea62dc8dfc9f4f16e45ec4fa58b723a0a7d1c05901012ca61318b290c21225614582e711293e8678b86b5031207a41284f9f8b7235aa7cec6b505ce09427cdc71d14693e662db8d649f2f184c30784df09013e560d98b309f2711a47734d73818235ca7c8c28b051e38127c7c0c718f93e360608d4499ab031c66a4f8b819234627c4c0c91a393e1e2c685951bed3e164db86e31f0711743904f7d9df20f7c79a81ef0eed34965268d24937b1ddc24c89bc9ef73b9c6fd4f799a86030c6e647ed8efe1e1475886b503421fb43fd4f77800637ec7908f6f818235a27b6c74f09323d92390c6350e413d9e0608d3a94b73b7c1b888a08daf119c36b46a58d4a296c51a46a580061a927b2c0c11ac93d8e0608d629ec31264560886a8d4b043435287ed01ad3d7e0638dcc9ebb162c6d84f5b818234f27a4cf4902ba023c4044f598c8218427a8c58b1ad13d3e0638e2c9e9b031c7134f4b818e38a279dc0031e413cde79f82951e633ac44a04f2f939e0682790cf051e253c7e3358f1d866e17f278ac27b032d3c4e14589b70fda0682788c6130c1a3c3e16e8a069e1b1ccc784c64f0ea13b360638ecc9a73030469c4d6f818203246b74ad387de2b4a783c5b71cf93c0e2368a349e03043406b4eff8776289a570c3bb15c13bf60df8b30880f101c2018378943b287403044178b6a105a779c0a900fd2ab617382528da71b4c1c1875d0d4e1ad455646d789320a3c36b83a49de318dc24c86e28a1f2c9c2874ee789321d3a44ac20f1e511b8637088949dc70a3c4504edd99ce030c6584d2d877204340de803c969f2d3c06280cb1a593b3e235844a9d9b03046a54ecb9aa2030c70a4ec9818e33a275fc0c9018e3892699c0c9018234ca75ac0c11a613ace0dc8b3396660f7a757c0c919b93ab61d78d8f88d225e26b6c0c91b5132e60648d1698ff11a43a74c6988ce1d3a62fc0c9018235b25ffc0c91a1507ae0c481eb04a12d5e1d78ad4969b03245a64b55818232d25a9c9d11d992d461358250969f363c0618d3286eb0dd44ad45a188da16825a3c10b168d2d360608cb68fa70fec3e94b49962606e438f8edb16612d1e1d48062968b2b5478f8a5c967f1b943994b3988d2119c5ff4b378e021ff24eec46b14b91f160e089dd0f8928962338a24890f121c7768b12926f24dc5984b339e2e2cc61338186965f0a2c596c1b7165724dc0c34b298c6a1692590c1b9030d2c4e0dc8b12963f02a403e4b1d87f62b7a58ac0c119592c4e14581a0822f039c07582c5022d2c461468052961f042c06b4b0d818232e2585c0c119752c1e0608d368c0306fc3004b0180be01741d481b30f812bf61478b5295f31ad43f747058e0a263a57bc3b1142d2bd678b898e90970ec4233884a95e70ec4575c46910952ba60dd855695cf136c09048ad8152001400188ac95cb0ec41cc49d5925e2b7a456c8ad13aa0182272c4e500b92b8e0df86a5821a0eec51a86a500792b860df8a2695bf125c1ce4add88ce11a46824345892e0d1452e4adb88d22b661d7884b8702212c56ac4970735139608f812309ca0182569c3f706f12b460dc81b716f12b3e4f486048e5b01f4396808495970eec5654acd8b72327a565c1bf13212a6e1d78a9a959313542444a7394ba0ec45394ac78b721e82562c3af12f12b0e1568f8095833c042244abf8762264205bc3ef016e020255ec5b707bd2aee5a583a4957308b43364ab78aea12f255ac33105092ace55387a2956318dc37146678cce0c3c2b84aaf8b6e3262556c24f1557038406b4aa98ac615942444aa78ade15d42444aa58d2a19aa366c01b0d992a8e648863719192a8622b8aa108b52a6654c8c6904ce31fa550c51309111f960d2808f0fc92a760a28084840f)) (q (ReplayFast.packedGroup 6 0x13ce34484f29efb10ec1fc44f1847e0822098c131000d111e22384f08dcf0cc415e40e581ca1b9a1a6c27706993dc611f81929ecf147c24140e59eae03927adc313147d11de23b84589e970cac0ad4ab585a22ad279dc5f10a951d8e3e78eb11d76125414687630fc13cde3de81bd1ee63bfa588c495162126360db898d030d3cbe2c9859509753c8601280fe9e27032c22d8ac91d713b4600981949d73032c22c429f84de0a7c53e4eb384ee0642757c0cb13fe12cc15683171d5b29ec42381029c030a6c06180251c0203ca035c0c300d51e763e8879d0f8d1fd63fa8ddb1bbe11ac66b47f59d5a1fd466e4ead88da11a47014e01853a375616d80fe9b6f031c09d8d7386760982404c4410bf11d0e3a1880899ab009415481b098ff0014000827704ba0d361a6825e81a31b440db80d100792dae002845700022b025abc24f0e6a3aec4ad44e38c26183427182dd0bd10c662e385c3063214742b84b0788f2115a57cc51309aa14ec1bc4ac195820e3a575c2d105ae183a560c39114421162555c53d06f128ae1c7838d09aa28aa03bc0770a45143e14589cf0a1d272600d89c892a3003c700467d82ea19f2360c6af0d8123960018950816f002405b487f86da2392114c41f04511f9600480a9002e01823c7c20f0b6e3dc2166c197059a064a3a9c46918c91cde340866a8e531ef40ed8a348e0311a4672432385160c8a37fc46919b51bce0eb800b03291b4e394877c8d4b11a42338d108cc3094457c8660821f1bcc23486ff0da61a940878f6314ce3dba37fc5830de611a436986a5021e3d947b784950b6e1d3a379c10f16a91b4e08786a50b0a2d542c58f651ec60ebc2db8d8e8d4b043c757467b9c3a030c6ad463f8b86176c33545d58b6e39921a5ce0914ce383a1a2c5851bf50b2624a8736822f19cc0fb85c8821f043c164834b08d229743bf8ebb1d622d5c1a281171e9a16147a785830b123d2c7af85d50eed0d2e76482c9821e125c352863f08d22b6c5758a5d075a1dfc3c28b6b1eae1f3c35a834b051e1bfc164463f821e1a9424b87531a260a3c369863f19b6162433d46d388ba119c6898ac11a211a9608785850b261a9456d8b6b1be91a962c9863f19b519ee0878ad91a1918fe6b98117821e125c63f811685930a3c3128623049e03ac16487e50c7d0d2e6fd85891d11045e08784970ea6194c3a78edf0b02118c22f86f10f023ce443f844d15be2b54295841d076213cc3c7867b0e02023c1ac81170696056a287c28b1e7e3b44758849383de068a087cb07021e04460638e1c821f2c1c2878cd508d204440878db71cd2126414784490f0a1ad412782631b3e162430b86a4821f3354234850f160e043c734411199aa124c133811103d71c6c39d81ea8a1f124c58385931ae63792249c49319aa11a4583874f093239a2249cb070006124c28785931bc9143e79f8eb11e26367a249ccd508d2099c555411188d2099c3698b070d421c743c180d701b20e0422481110846124c070850f0de533565838cfe969729346814ac18d02184c30682630c6a093c5a58622953b1a042e447378e6e11243bf87851d621ad456087fa8ea71d4c54e8b93818235aa54ec753153a031c7174a9d953a2e4c2348b45075e2dac3a98dfd0b123a2a5c9c7531a292a763a98b07153a369c6848469000633545c98d738516273a66ac74f1e4212646f885931cf12a7658387531a1211a41338aab153a2e4e6f8858f19a92aae3d0874f136e1b9455547a585161e923a9cdd50ea63b320e6c20f03991fae0b887ea9583098c1268f2e8fd705cc06a475381823acc17385b91baa35cc23483df0d6a094413387eb1d6a1d4c7568d628fd70b9c2dc8ef91b1e35a41d785851ec51d4e00185850b12352424a84490efe1e1475d86b50e2a09443f58b928e6f12545608ee0839b073413182510e6a1cdc7588eb90ea6067a0e6c195032e06cc0fb81cd033d3ace6ea8eaf960e3a9a3f5c2630fd53a9e0608d5a9cef075c5dd4b6b88d229743c286b50efe3ac47ab8ebb092e0014001828b0736068c0d080e9049e03ac1a283a90762082c0d9810b04c6099c0aa83fb00c6065404d8b6a9c0306540cb81c503f51a965e486a51cc537566ea8d73018e16e42348e01092e1d3a700cb071c3937566b984691baa125c2dc874e9bab35cc2348b0705ce37547b08e689bab164c6c48db7960e37926c4c28b13352a761458469160e000c13386f30da6093c0fb83e50e761a8406c8a9d186935ce5aa8ec913360a3c1458cdb0b26344a6b7c3a915a932ce0608cb29a73125422446418c821832692c1d711cd34862dc8e6a99ab16e42db8e76960f11145834c5f8d02170a32fc68d0cbd2c1e06385910b2a1634583819d1c5216dc62f8ce11c59317e66a8f931ba92c563f388a0961b090c05e4b07833a3b32371c6810e0e19b450686d786be08b2132c2771525067637186d704ca06742c8858d0b0e2c1c5a48e9d19c23a62583c58d0dc61b5c0ce8591160e36ec6708db6960f1b5c371819d033216447c88f3b139f07cc0f88f288dc71b5c132819d0b2216342c389cf18be3acc37149cf8b1a16dc6b746e380060f7c6b98f351a6635bc146820f139e26da36bc265033a16441bd86d70b2a3e44702858d1c0216dc3df899b136e230c1728e0704c6380c383868109f23e5a36bc19d0b2a) (ReplayFast.packedGroup 6 0x35fa298c92f12b5139e5c68b8117050cb6297853112d90b8627382e10bd10c961968329064a25127f7c0ed01490d864528361109d2296019802f11493fb6436819099d7332c68d826919d51a4e194869280ef0c4c03b4af5818e011225bc5670aea12da3e6c26d0ea206e457a87cc8ee700443b94feb875e285a7f4c1b916553f9e23c84589fcb0ebc4ad4fe3819612c40138fe1820229027efc4a91fbb11d41bc4997932e1d424f0c46b04da27827edc20507de2a72464c8c9112d3f661558f80886310c421f80949faf0ebc1bfc37f0ec13f56376849b1fa70c3407a4fd1803e3bda5abc28f16ad0dd631b849d051e0dd20d6c3af0fc102f60d680bd1f9f10ec2e34fcd81960112253c01f02be015407f84a7024d1f4e1e587d300a93f2e14281fb1f9307440c94fc7857a070c1424fb986be0a8c0f0423b84761712111c22307393e1614d8f848f4f057c0608fb9050a14943d34fb9842602ac02b4a2d850a08045168196912f0c2444b45778a7a10bc1bc44558aee14fc2a284549e930cc40cb819505a60c2a786c26b1e1a1fea59fc24f167e3c027a1c21103611afe1fa8070882b004c36a819304c606cc7808a2708ba1afa1f3c3e7082a21aa49ac63712693cce12a87c89e370a343de403d926600f2772c3bb1dc905b609e816d02813b96146810686ff122c44e8380860b0c141bf83bb17952ad64cb86048113022409d44af895e35a42588e68895f12bc2598d5a8f8b030c55a459f848a0b4c142404782e614340678046856b0ad4019859f0f89350629c85d71e9108a6114832b1a81100620f85d304523d0c20044d185e619c419e826082bb0c9c29b815c806300c416284d10229104e29e84129d5f06dc1abc28d126d0d4e26b8378808b01143ee435186a20d4c1ab8f548af70cdc2bd467f860e19fa3cdc535083a1e6a4a6c1710a22255404545b1848a16c421e49158b3e0f02443c64306f1220e0b784210a6e013a0b6c33502d904e609c80068ddb1bb404f487d887615f206ec87d01ba221c071888281bb037406f894c90fb247443e80e112293526238837887430e8421883e092a324bc3f0480588f2254221ac43510092bf657e886a9a833b940ae4cc382be03fa63fccc3037a33325dccbb7075e2ee25c0c1b917092dae1dc83bb1c252cd60db8b80964b35046a484951a892c6635782310aad2c061d880d095f30fd41c84aef89d60502051c20f01452b5e3888d971b7211b46654ad39a22099c7154ac18a56106c1ff47899f720942204c2db023d0f1629e8408831714f42898471080e0de41e287888203040408484e103152afe00f815f02010396780810d01c92ad675784b30b7e04dc04644d3803e134a555c5410a8e0232398c7350efe1cc239fc49500061cd439d8ebb0f061cfa546c3cd071929c623c89b28ee70e341f6877294a713ac22a49b39366115a515cf33033d28861848284869b06f454a4045808a0d324f8c04518fd26ce0228ac0930f01145154555808a15524a8c04516d5248e0228af8912f011455a4877808a25423e0c04515a5101e0228406840f01141034741808a1d020fdc04503f5080602282008f6b0114510430b808a0c2a014c04500511dce02287728f3301143da4525808a14920acc04502b1028602280a0814f011405343c5808a0f122a4c0450a911aee02286ba86f301141bc4285808a0a123c9c5c30b921a2e120843c8c131e644d987768bb31a2c33845bf855a09822bec0730f2515e600981931da224b41c785bf0b66161426f860905ba17622b9c1fd048a064a2b5c1651245134e0af8055073f04040c5c2d5024d05f602280c5001a0f2425883a702fa0e3c04889f1085e11c4555417d873e0e32022c04514e1055e43b88ea808b055c02241798006062a0bbc45d168901e600584d2808b01143e085790ad605f40bb81790afa15cc1fc80790f46000c03e47c182fa05e403c808314e11e7e2c1840c8e7f1cfc3f046bf875218e21e3c0c7000d0dce22e8a4086df06dc0c343698eca0dc41d241d9884a1cd20c5c38908b105ee2338abe820f18dc4c340cd84160f1a03cc079040a29c203cc17d02f20da41b9820900f20334008807e819b01e41b98369041205f40bc807f06e60da41048009019a01141b983690b0608242b5836f02f616142c486bf1e3e076433585bd031503361b983690412002458c85790afa0f8c0668b350776294a03cc07906d20dcc083820887b709340d1407986f615f42b9807907f10d8601a8814831715e41b7857d0b0e16141ed879e80f3081403c417b912e15e42b5817706d215f41b082f9018e1e8a03cc07907ca07dc56b818b02f6005c546417b82fa05ec580418b95ae062c2ca8a53164a0ec43e081bf0b122cd20c5ca5315ae2bbc0c583bb07622cd42c38b248c7b3c6c31e49e9946a27a43a8423d847a07827e2c78314b93f0e28d84829f8322fc7904f85838a09bc7c281949f7f29242f44a0f87721694507839a9f7b09dc3084f718026073c7b880649f770ebc5304d7381960cd46b94faf8dca3c027cbc6b307353e460468eb909aa150c25e451d8a3a3ae27c6c4bd15413e2626d84e108ad3e16001825c900b090c05f455589aa14741bc44f3803203fa1dfc42f07f214842e2435589e618ea1a4c395077d054e2af8355069215542e78153100a1a42344c6810c1d))) (q (q (ReplayFast.packedGroup 6 0x10bc2bb85490e6d00c6340860d022a190c32085990b861fb42d3831105ba17ec32980dd0b0e160c2c485ab05d205d43368737005204cc371853b083210ec25e80db02a603c419a8285044200c407b8973130a25844a988d911161aa426482c512d614d402340f79a8219fc46a40318fee1fe407b882f0bd6257c44488370062253a0bac92503c5054e0a9854f02ea1eec106867912d614dc490417582ea14dc419861912d105d648f86bd1225054e0a988d312b220cc4b4896512d61444264867c82a705d40a9897f128608a44904175923624f4114897082a705d46a0863b0fe2132475e891714fe24ea06ec1150d0218342d586810fda183416e81150c8216242c182e90b32170c2d385fb0ca60bf406e84190876054c34e8175056a259c48e895d12de25ec29b832a856b0ad4297853312310ad615a8ff512d625fc4b08943072a100215ac94b123624f44b2887112e105d60b781751055054e06e8419056a04542c182fd0d021fb430682dd0c82162417485990b4e17ec329866d005204cc1928153065a1a3c19086ab06a2187446789491fe6252a1a8c8db12e9054e4b3897d12ba25bc4bd897702a614d4195c4c90c75037608a858305fa037415a86810b86190444387ed0c1a0b7432185a706f214fc336895507f10c864c2861d12a5037634087ed0c1a0b7408a86410b12160c17485c30b4e1e2c43e80dc856b04542c182fd0d02170c32088870fda183416e858905d2169c39b87071e3e0cdc2b38157040e08fc1fc878b01bb27dc06e82b485fb0454043878685d33ccc3e48331056d0ad634085a70c1a1fb416e8103056a19b4014809918e100a61998028856b1fb4340860d05ba169c34e8099020631c208ac6810b861fb430682dd056a17a427181150dad013e47f804f1421037e0b9852f0c76243428680cf06a1013e17e8b37011500be28680cf005e214c4fe8a0313e6267c49586ab0656037c441402f8d5e00bc41f884d105a107c195885102e614bc06f804e805f08c4165802f085a3d52170c81f11f223cc47b88fb05c223d208ac2f702290b86216852f1fe9045634085c30b4e1fb42a8860d056a3c3c2f082dd0d6e17a426085750ada138c17085fb0229077e45580cf13f5045603d824b0d3a0c443298f81067a3ccc35d8207050a17342c783f909e2088415e837b00ca036c08a846f02ea077c46988d111aa235c43788d883bf142c0a383070cfe1fc43fc8745105e0ba40ef80cf11110ba64ab893d06420ba2285c97312f625ac4bf850d0d8111be40e880d106a20e4067846e822b139c2858173022a0bec35783bd1042207c4148823104a14bc40143bd819e217442c8861109e14bc6b842fb904e033c42f4115859600bc08a86f70df21bf43a2820d0ee220bc0ef82fb08560ef42f388ff072a24222f3c08b019e286217dc9eb133e0bec47c450b900e179c45280331156229c45488a30a161b0629786c0900f205c40588131022355c40d45e78bce22cc45d8879116222bc45486ab0a16022c297820d1201179e21685e70f721f0c3a286b9122a227c447887305f70c8417d82e88bc31adc34082b509c61fb430682dd0bd2170c40386d70bc21f247c046d78fda169c18886810c1a0b7436b8cbd040a09f2403c6b70d0218343f682dd056a17a42b283370bc217f235bc6810c1a1fb416e82b50bd2138c35b85c2900710747fa46b78d0219b43f685a70622183416e82f70a4a1b5c0ff8cbc8c4f02645f942b58d021fb42d383110c1a0b7431382850d2e0bd4336423384660ad2347c68f12de252c48d80e318fd1a3e46d868f1006201c10686b71a8225ec4a9892112d6038c0ae48db92fa26144b6898111b6130c355841f129931fe4ba891b127a25144b2474389fe1cda273c4e70e8631fa313c6810c1a3fc4313866c9feb130c31d4ff18b4e07f4340860d0fda0c4416e8ff09fe713244a64ff185ee09f26a0c50b0cf118ee355850b0c7532f62b6857507f1288612085f892ab0c44102820705e609f231dc63b041a19e2480c175098a2402443c5630a2a3c7a438c0e304511a761a08028856b0b0c0cd82b48be71a041208525050a19bc336869b0d3a1a5c27c88710aea17cc2f44871910e17e2437c6ab0a1619e4297841d12a91e1e340866d026e1cda371c5150a760de20abc7370e0e1a7451040e182ae21c407180e110dd11be285846f0f0e19e236bc63904f917d636b85f88b4f1a042e2860d0b4e17d4337866d0c4e1b8a2fac2f7153a1fb4340860d0b8a17d418485a705ba09f465e8a491a8217c42924d71883a25326abc52f083a1aac4a64d418a2a10e42fc824511ce0fe265eca9d0a2a1a042e28439147b13fc1bc45f585ba1cdc383833706120a142fa85f10c4e17a42b28f1e8dc71a042e28a3d0bb61b8a5e1c92f178606e45d64cb184e209d414249e180123b1a41ec501124a1b6417b883c93a7278408b89d31ed12e361e483849703260c0c345b185163cda2bcc8e707ea0e1410285b10b8d11460eb83d50af1088e11184508d171a041c68a9d0d16170a483c6810b891d0e0db81bf19bd1a4e3498cbd1aae11a46b846938d2632dc2368d528d2711ac2338cb08533187419482c501c21a4c3a182988d2718743494901885618ea474c8e912021874483466585de19b2314c6290cca09824a2c32b1a8124be5cf8d99037a) (ReplayFast.packedGroup 6 0xd640638b02829337740638dc9051e16146f040398efe3aec01c8ade828f1df4372877f1d623d5c328810d01aa3c043f580e705fe056c3868ebd1e8e05242ac85570376067c11380368073051c24b877f1eae3aec01c839b076a054c1488157021a039c29b89e682af1dfc24b8ebb0736054c1458ec882a73ac47ab80e9006a068201cc49719b61dfc7ab8651021a03a4073853702a60ffc1da84210071054e19389e4828f0fec3bf8ebb0efa1b9400183fd15aa0ea41c7845d028e054c66d8f0104ce3d7a0a9c77f1d6206dc4b1414780061dfc75d8ad507520e3c22e84970eb61df43728eb11eae051c0a9810d01aa3c043f580e901ce0b0417f829102b61c3475e8f470292258c2ac8ae882a7332476487850d6a1dfc75880030f49051e0a38003071a1df4372877f0ca200b4002809510fa336c20a8d82828f325c2c48c768263043c67b411582de14e437040f1867e0ce407f40a585060292018c681006103b61f7808081c71ab416740e18636172206fc54306f2129420640dd88823f3a027c0950816013a067c20f194d02ee2348a78814b077417140a188da3a6a045c2471011021e0de8dbe80f70d9c10d4061964a01846f784971c09018624c849d1bcd013e202837880630d04199866c805f169c01787ed06221a0430682dd0be500be340860d022a19043218587009e19b40ba86810fda183416e81150c8216242c182e90b860374321804f01ee0de43378f81083219b4116831d0b4e0c44023869d0176021c2d585870b5a00c42cc8653005e0c4416e827d119a27dc0c78f2c805f02642fd8065020600ac050806102e60b2c03d808b043e05ac17e80cf005e078c01a886701be288a045c6ab060e022c3fc87fd105e133c0ab8225045e210203dc0e1028d0186030807a814301dc098406180c208bc05287f91a8219fc43a407b843e220445d889b116a224c071853704510186403881709862052027c6810fda183416e81150c8216242c182e90b56161c2e1864301ba011c2d385ad0062166418885fb0ca600a405d80f100f6077c0308087066e19a44188201050a149c387822104b202844668065009e03b40a9882f014a055c40c41538ff21e3416288b902d622d42828446814b1b2441780a502ae00cc45440ed809e02640b9815d01da2db40a981570466066c0b841539fde1f0a076c2fb02ae1eec10682c502a6087a027c55f0aba156c0768807077a0574027882281db10ac216842113e501860ef87ed0d02183416e85a701e2170c18881150c86190406e8047005202ec2c4858305d216ac2d680310b3217ec39b806101da106451e404f8abe033c1708429083a013a0aec361006a033c17040ed80f60b74014865302ba08c4076415d82ba08bc11282fb101d018646689f700320184001813701410576119815d02e305c446f415d8586066c0ae890911fe243c43c85d7053105760ae87f70ad207041b080cf116622ec457852f056908ce44c89d9019e23b20efc6810c1a045432186410b06161c19283210e6d05c64d480cf112105762f3867f117503b635780ed02ae05c43e187bb041a19fc10f816b03be0bf4067850d0f3623020a3c14702ba23ec414890d11c208cc47743258a8a3c72078c1150b061a0432080f1064a0ca639b85451e3d0c9607886810c1a045432186410b0e0c8629d892509690bf626684c9115505ae4fd8a1913b6218411989aa81db17ac3dc87c30f761ffc076820d05fa35040b5821e85fb208c1b080a482d7244447783290a6a173c348415d8cf235042a7890511fa237411488c6828f1fc43fc8ebd105e051c0abc2310bd5051e47f88ed02ba232a078c6810c1a1fb416e85a70622170c08a86430c8203740238029017616242c182e90b3217ec32980f102ae10642b383ef1e3e19a4099816b028e23a46a087f9105e149411085eb121e23b430e8908828f1a042e1860d022a190c32080dd008e1fb416e85a7062200a405d80f10bf6051a0b5c6810b86183408a86430c82037402387ed05ba169c18880bb0b060bf431341578d02170c0ab81150c82037430686431479055e34085c30c1a0454321864101ba011c3f682dd0b4e0c4401480bb06f205ac07885890b060ba42d585ad006217ec0ab81ff03fa0fe41c7878b0002000c03b89f702120c840a380e0864332bc59a8cac858b14246a0867f12050ad60b886ab129a3fd426289f882d7160c04385410e6d02ee21d823f0afa01cc05d8379050a05ac00b809a81e31fb4340860d05ba169c01481150c8216242c182e90b56170c32180dd008e16b4018821f056a0de429380f0856b1a042e1860d022a190c32080dd008e1fb42d385ad006216ac16e85890b060ba4014821f0b0e166420c85671e3e0bf4334809903c6288c4da89e3126228c4071861d1289078e11881530bd61f0c35c81e2843f27d44eb89a510b608cc50840f1822a1a0430685ab0b86190c32080dd008e16b4018859901e2280c4338a231432132420e8033045e0d2410f80a481e31a043f6860d05ba045432085890b060ba42d585870b86190c06e80470b5a00c42cc80f102a5078e0f185d318cd054e42a88651092210c1ca819b0ba637aa078c23101e21f0c35c87b90ef2107c0a981e3935626bc4d084c300660d220a9c41f0ba60ffa07bc66f0a7e19b2078c41f0bd503762c18886808f)) (q (ReplayFast.packedGroup 6 0x1ac23cdc8051e451e5e0628fd0899f031426746f9851e1be23c6c00d0c351e1e0088af88dd31274374477b851e26da3b8c3f5098d1d860108ef68eab17b42e24745837e2cca395c28f0e1709a44db4395872a1c2a393c46914691c861d8853085330d8c14c470f85120c02360c2890d811c361f6838c8e0b005c77b46fd9266289a37cc267136d1bde133824e8deb06e47a046e7841e076a371c4950d5d1b86146878e8daf0ea43f246d383720c02364c1b706011b061318b2c8d7b08042a586d48d770ee44a846b98f0234e2334cf850cd11ade7d7877c8d67125c35744f5892a13d2357c01107ea1d32293c52711411ab61ef87a112f23c5c326845d1652061a355c4950e291aa6658825e8d3b125c14580528d23099c0778b328d1f125c14586f48c33125c30c467f89320a547bb8f3d116d19f600e80068cf326e43d888448cd308047594667851a22f475889cf1e7d197e1d88a388c9306dc79f87a11d623b6c0d0898306dd190e77687bc8c831d5457b463d893a256c3598f76820b0064082463b8b72102a313c3610e420ef2310c013000d177642285dd030d187622e89788053071c00d8993005206c230dc8050df51866086803c8c13083c4c646058016006437d447f8e2a11fc1b7460187160fac37145f39f561c922f7c01d00161bea0edca3503b627122f5c407074d0c3e53e8f490f8d09f613b87dd04fa05f41548225061e097a1e7c3d3079d179e0d083af1495178627084dd00bd177e77a81a08b7f0a341458d68806f14ec01b43538a760d4a2d6c5750245169e54381428afb22545ee4577893e101a0d2c77b011e06922b9c3b91e4e27122b5c499000a3aec7ab8eb1073a0fec304456987961e5c265454988ce2ad2097cf89024102e605c812f138e15222afc5911c95150610288688787009c06284b1074e02441e185411fba115a2aec3cd0715156e2c98e3e8ab3137426b8a408907158c2b28482873f0e7c08444138b1a104c0484557818a007c08044cb803e132a2a8c08d148213f46a4454f801a26c2025c243087601b402580be8a9300741d3454385162cfa29cc5951be514de26a8fdc8a170a3c28545219e22148428b81728a67359c5ea810d1a2114be1bc83f388ea0fca293c7d50d463dda28ac3910f6a0e3a1e7c3cf06f111be107846e8a2306e41ab40e18b2a376203ac07501c114361f583cf1e49142e55d872e8a1314141aa44f58e9e1db44a844e388f200ba1f8c3f108ea13d43d544d388da2312267c3790f3212b422d44cd82fa0af2261c6d3089511865e1892f08c206fc6ee44c18a36120225bc28704b91296130830904b911be14a87770fce1892232c46d124d11860db892e88a73f2414244478386071414244418386071443b827b050910fe13b8fbd0fba097c7ac86450dcd10b61f68011010110ae1c78fc3071910a656a876d14b910961b682868843127442b441f875e254220cc54301290da614a849d06d21d8220ac64d1db60eec0df86011529102e3d083df1db63cd40c381a104c610161448a7c8803097c130879d05a20d6c14343bd844e0e5623f875a86e7122c1b94361837e283a1a4c1a307f60d221a8c48b0ec10d2610583ca868311a41338990867f2b2428f8140865b122c02a41cb839605c2195ceb901921f1c7ad8140864f125c075431f876226e2163c605063e0b1c31e43218d561ab4301407380e61f6218ec2db024d0136026843f017d01fe16982d914f9000604b8099000204ac03f43078c6e188217fc6870b890bb6176825d05360a1217ec6a305f71cc407442e1837a258a16ec6a11e010b3e0648d1a85970f7c077c1f303da03ba15ac28d05690b160608d58858716e472642c18e0a3b3a15acee90edd0ace1468b2c853309a4113427d8c1e184c26f864884b300743624233877206f432b861a846303a479e81a2845f0acc229422d86f212041f585ef0b8508a612f8f4904b9089e0df8186822b1aa408a422585a63f1a110c46b1e19087e5b58bb8841b030426941e38ace15aa0efc00b139107062ef86d4837716d432f417d86ba3ee20bac2f11b6d05ce23c87aa82e300847a1416f81822afa0b5c01d02f90576009857282af14542bb41538a2e199a0a4c0c30b7d051e2a68b0a80b310fc02c8b0c807b0ee40de803d0eb5035606180250552041201cc4b7124500de26c8378806700dc3bf8f57092e00cc0aa80e7021a2fea01bc77f1eae125c019815501ce04340878cf10efe125c75d839b07520e12019c4970efe3aec3938147007205240198037070a051a01bc003071a00b40028c650136025421d890a80671dfc24b80db0efa1b947ab84450006043407480e705120c9c21283a9071e0e341c2845d01aa3c0416082ff02de3aec3ad8651000a163c2c48f2f073a14dc0ad8ebd006600dc04e809517e100ce01681b300662c640d881531216284c4314153887210ec43141498efe3aec58e414780721dfc75d84970eb63d5c0878147021a03a42c485931cae0a3c3954147821e33c201cc0390efe3aec24b810f028e335c1cd81530516031c673414780721dfc75d84970eb63d5c087810d01d2051c232846102921dfc7ab8497021a03a4073832702de3aec087839b05160e741da853702b63af40ab41478efe3d5c08680e901ce0c9c75d875b0efa1b9478082c102920e7429b814682af) (ReplayFast.packedGroup 6 0x12bc3f840af815e015a257c7ab068201c4333867b0372144459887170fee1fe44158eb11d7624dc4ca828904161f4c257887a8ff33ac46b4858b103d1fde78b8abc8fe3199c68547ab8a1e19ea385cc2102962eda384c3f50fed0dbe280887b124a122c1b746c182962eea358c501057e24921bfc3af0f563ce438e837e8d1f2f7c0a58c568ccf19ec333868f0a1e06e45aa8357166616dc7b7858b1ec91a3e33d8667021e000c0388e451ec60a2c6868267049e1cec62086a107ea0e4422e868f1e02206233dca4d0cce01c47a64667949a01c41a081eb0c1331040a58bd08ad730dc2c68c548567052c615422b88ba11ac0178e4883cf34040ce8cf281a31ff445640b1875220ba038c0710162034406480c1106901c6058807101a2079c2c380c1056615ac2c58e931ede08ac689456b8b0a3a4c7db85bf0e15079e058824b00e203440f3858705661cfc4168a6b15a50ace2878ea683cf0a340878e4904d226dc2db88128163034430480d11d7e03440f385870c2a0d04159856b0b0602c22b5c78b08ba34e43bf856b1d990ace33d858319c239920f3c0d11d7e043c765858319c2391a038c0d100e2079c4288bfe83cf0acc0688071018207ac0f342b381a201c415986670b061e2c1ea845d08f61ac42c2800500060d0462380a914391ac6416828d1a72099c3bf8f311a1d199e08785831c8e16dc35887088567160c15985870ccd0ace2c285830566161c3c58e651cd2117410789bd1d4d01c606880711d7d18262c28f4e80e301c4360860901a2160c2c280b183d6000c5e987f117ad01c636080d10b0600140018341033201c43c583d50a3611ec50e80b1015e1d0427f8165008e1c1c04d82f504351b06068810f018e3852304c0d10b0e0442159c10f103903460688925107214041a082b307ba3f9c2c1871b0c121b040f381b7126e0a2c3ec8d648e373f4415f46c197161f64687466797921f64732460999d22eec7158e2904da1822159c0d110720d0443d892508ba122c33386c10566214438d47ad8b0a2f5a38dccf114ca2e2a159c81b04ce21ec1598b2f10450ace41182b3095d1b06492845d10f6122c70a8bbb0b0e299470e4667924a14040a582bf184a143c603436f803e057c04f86ed057e01a404987f901290afe376851f1fa9079e2878b9681a3079c1a080d107ba07ac2878b5f1fa22e5a0f3c0d106820dec0f381f183d6199a0f3c1991061034641980d103ce2f3c685826705662634107882a83cf03444198bcf0d823892068c83301a22efc67881b703ce385449b828d0e11079e3608bbe81a320cc1b7865301a2079c0f5c1b714ae07c40f687ac83cf2e2c52a8a5103d5034638d8469106e06dc1d880d1057e1c7c0f3483783322eec418c6d91f020bdc16885830b0a0ba441f88368e372e2c3608ce886df20cc329836f0b0e2f2467f8b27164606dc234871b16610dbe1b7883090b7258c714436f8b0e1b641318653179233fc5938b2306de11a438d485989fe059409e48358a1e3582419c8351066342c712885184ce0b2a419c341002e214441a8653068220cc234885904ce2c1458485830896154c71448598596005c42ac6c518490b2e7d082ca90a7161c61a4835906a0d02428c6c5185520d600b86c50606301c4088ce10e0920ce00b86c517f50c0e17b86d902be2a2418983028f4f3e0436c82d1054a1e9a36bc1b30dad209e33583250cdd045e1f281168e13161472547058b0a311a37ec709098d199e70a8c250e0a2eea23fc6fd15a90d061a080c70182209c1a080c9192a0d047c7858710a232221b5c38507ea11fa1a0c8350682325c0dc87ed1932199c4194341868220d42c18c990fb2143c5ba836b18e1214640a828d139e1ac624a828d1df23b7c17286b0909f164464e447f879a27ba1a0c83519060d046448851192a21ec2458bed18ca099c23f8b75128e213a428ca8f1516194c63281eb84ce11a47d0844b03d60f7a1a0cc830b0e325c1a08c950a020244427434183722fb412c8b7518ca0eec1a0484f8a1e31c238dc44b0e3521362c28e44905720ac740444b8e3a1e0c1c183810892112c2948507098a2126211835490873ccc420c681106d20d641a8c7d1f020a2436c82631fd2325a41fc6810b0a1f2241cc501107a1b647c082f70cde0b4441bc687050d20d663e8f810b060a2464c820f03463cd455e8c989067162c64e48318b0e3872417c45d138120b639f87fa9057162c73e43618c6e0d82414c49d14d9133e006850d07e226cc23884ce904f31946388c97169231f2412cf390eb5208e2c38bc89043040422b481f9aca2c4c742481d8b0e38d240dc58719fd20666208e631c8a2e345e847ab83721c6c39287aa902f0a9414248158b0a3272409c5831c8d20462c18c42901f161473447e383721f8a406c51118c9202e2c38c40901300bc7334185901206120f3c1e7033d1b0636c86c11f0120260f38994900f03041b5480388ba00bc56b47ff996217c448347fd815217823fcc3fb041628aa384c3a903ee1c243f247f7840e0202051c585189500ee2d180a300751db679c87831a721db43f047f18b6e13d23dac2e50f691fb610785b71e811f9e134846715951f662db820f0ecd1f0e00c86c48f7706e41dc83bd1306014a3dcc29d04b91ed60dc870f04c11ec61fa868a8f572e0477d46b18f02))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf416b8fbd08ba11cc20381e30632122c2bb8b970e52358a2bbc83308de310a254c58d1045127e03680270046029406585950cea3062221c0a500da009c01180cb0cea30aa219c027014a032c036800b1d8d0c66520808d004e008c13b84730f8e101c1bc813708620e9a11ac58d0ff104ae3248b96810f3cdc687406d8b0e1634221812b0b3a208c0368087174101b6095859d104602940658649088604ac0cc859d014a032c0138023093e122c0468a410a263dac00a82350802122417882eb026e156425b83a706da10cc10d809300da0c6224fcb97052a1052043c3df010e3cd469a82e11a6d021e14a8ce1010e0c02095c587025510565ec8a5b17a505460a88140825704ac3da43c58b6e36b2095c4430b3a03842ca8fa9078a16347d487a1093e04ac60e8415183504ae7d485810e3a029409584a9148104ae7d485810e3a029409584f71d7212a622e8a351be9127e3d08bb3176a16845c243c581c21654221802700463dac23b8015046a163423b812a846b02940138023011a29041e2847306f2101c05680951ae604dc3ce412b804e0294011849f095215dc1bc80ad012e02546b9879d043604dc09582351d7218ec041459d90720292243c5b71f0d110e2c3844288df1a3423744438886121c2ce80a48bb316dc406459d8196009c4f0858d180233846084487814a032c01389e1090e01c42b5c5b91891121e60383df1e6a0e4c14a8ce11df615aa221c595014a032c01389e1183110d60de8f40874720bc6c14387886a024a0c5c0c9074502962c380a482f316e471740b38b723a5a052c58d0b2a009c011818b0166032477b8f6b014a208c79f8eb1182630a40bc87cb1a9905e667086e11c6502ce0c58595004e008c05980c91ed6153c05283a30026208c0bc850f1af235d45cc82991a6d05e610781791e7e0e1c6bb8b9b1d6227121c3c28d10b905e644a84871b6502ce0c58595004e008c0648ef71831029601380231ed6004c064854f1dee0aec43d8501124a127c57387ab02f23f9c23a83870b3a101c0528075028214942fb80b30885062e2ca80270046062c2ec8d4f1a7e353406487cb957a3cd41708b950d8a300a2ecc18b1c52062c01380231ed617642db8ce11c663c14370c2e115022ef40058d908bb316546e6818b8b2a009c011818b0bb235546a38d7b1aea3dac3708d791dca2e640058cbb0a2234da370cd7b051a0ca44cd8d7c8bb3062c6b486e10bb11efe43d8501124a2b2434288268bdf032419fc87b0a020cfc49245d9831616546a1418b8b2a062c2878df6831716542878dfb0bb221ec280848b0b6e062a2eccce1051e266c6fe42dd839e3caa0c5c28f0f7e3b7c17283710bb105ae4c78ce681231a3457e40278122213c0658027002605ac2c889b30c360c3c6388c65193a161c22e8c9b04c6325c3a8867d0f960b745ba40278b0e009a097c0cb025d009e42780910b2232742f78c71004e062c7e645ef992e1f4c566884f01220f7c79a859518ee0a543de85ef16e91f4e2c887d30b2a31dc6388c9d0b1a338464c484f909e31f442f8c710b2a31dc3e98c9f05ce2b3477c485f8b1a32642ca8ce118ed21766b388c3196920fe0058fcc904716e42db8e90865321ec2808328901b16346d645c3824a170a1d1c479160e148424f84a907461fdc1bc448780e23a2c71784871d291ed62ca8d828cf70b9c2dc8ed88c770f9433d40cf85860c02048c58d18ea20342ca8587012237dc7428071037218ec7484091901a033c04884eb0b2a161c3e280cb193a208c63b8c9f192e060c2da87b4819f31d4067884e906f16446fd40cf8b2a203441c8c9918e231dc64f85b50b0e033a41ac71d142e336a419cbd90e523a2a406cc7d18ea164464e85870b2a325c4068c76882f0fec20b483185ce1efa417c26719b5208e63b881f80e231d240ecd3100e2350a40dc261143604fa25bc2bd096d1006065840090330a34166407380e60b320c5c2770016062c3e34777851a266a209c2e71df108f60ca823d032d062e04881371fc5009e06584b1004e29045508aa709ba104c1d3416b804e0314258801302d6116c0c589b2819f0a5479f83011d6206e4067877690273e6c2c042ed85360a8c1768285062a3cca3fec8e7152609cc22347f98a0221ec17b8f8114d219c23fbc3eb07150f0e0df83bb0d59062e0c5847107860e7a3f8c45d14a509f60e4827c82db158c0b6470980221c223d8c0110f61148623c85208b4309b42d045178ac6145a267c0c5099d1eae2388fde85db3d4c17643c58a760f1201cc44f007101c60bf8070839b16dc0e646f188d6274a174c2d105d105b606584f702da3ae228bc5170aaa3ae223bc0c908ed05b628f816c88ef13dc23b467b88ba249a333c0c90ac6053c27b816c807706f41dd803b13890406080802e81631e0c56a80b114b918661fa838507220ea422e8748895f01c475a80711b5212bc664810f1b2a18646cf866717421e542c8845d1b6216344de820f1b59199e0de867f0b2236c230cc28b01b601c4664810f1b2a125c30c8c7505f62e8456a83a91382034460744af80e2031c6c640d1800a000c06842fb8eca3aec37882fa86df16345d2434188ba2c3a038c071068219ec4288d0c868312bc3f8866703720dbc1a044af895e1eac65a47f18f5612bc3338cb519fe1f4e28080908ccf) (ReplayFast.packedGroup 6 0x8c46c1830d1b1a1f146d8801f174216dc41c815f1b661a3466486411b5e0f142458fe0861b083c5d083b1061a11246d9430d85ce3ca477782891b6212cc02a4231874e007c0978ba1076202fc6c682310b26001c6d8830d089321ec492848b08ba2982186cd8d0b6e36cc173868d00d213ac33187e90fde3aec35a8715065a094a034c15f09361bb4186806905f20ccc02b42319742164c6d882310d6236ca118c3b10b6e0b9c3ba89790306122c3f8412f8462365205fc12f017d1066658825c869f057c08d422f89161d2a08dc01909e629ec08d8049083212d205fcdad046236546d48ba118ea08bc69880bf14e508be1188d9517420ec46d4822f17420ec4224422f82be122c24a822f00aa36c46c182890562083c1a783fb0ad111261cd87650f0202fc224422f891612541178db08abf0b9c04845479e72154a25cc3b11b1d0cb6144832c893f10ec0ab84ca868f0f3429b42319b5a127c11883470196363225bc4b308b500e601c84bd0a8e04f21a3c231093e0e4c6c684b71b0601cc25c8db1181e00441f98385068e0f342a884ab06f112e641c8db3080212a469844b798ea008425c43a78552057c02a8e011f8108c624f8d8d1b5208c406383a68463127c6c680c71742127c1c984a91a62125c63a8c0f1dee00846c18073041e34c4664810d04620a5428e44a98a3631d224fc49f088a12a46c184b71a620a2c44a89411b6635b439185010e7233247f3872f1b5d12a663a802109523daa24fcda9096e34c424b849e8a7336ac28ec5851b61146e00f84b99dee303a25bcc750963027c254c011181d127e3578c0e890f16246d544079f3a0f7a201c28b15aa125c17d4177875205da200c49d08dd0f161e282890c4a1f543eb8f391e6a0d241ce43c5803e057c06380f300aa03fc13888be80e7367c0398d8d080610046d583c50b7236cc6d48d95075e200c3a48f5c8807363403983c50b1636c42008da90dc6303a200c5b9107236ca1f1c47304e2191c30842e1875e11a43a440e194ce334a068c5b90b6e3712039cd9f00e636346d580e11b5203446ca83af12a23d72068cda91eba16046c18dab01a22e84006876c81c336ac17080e11b290b866c18dab05c236c466487c51a62160434f80cb1a5a0f8a170cd831b5603445d080cb025f088463a40e1875e038442b40739b0601cc6cf8d8d1b5a36ac1708d9518ea215c522878f091604bc69842e1818e36ac17083e397420e9e1ee8c7485c30ee4170872518ea3ce43f0875b15aa0dce6d8848b031634c21a8c90b0995062e156805480e7360c6d48d9f1b1a36ac6d68c7500e63654064818b046b2e84110c14b181d062e10781db05c211743928a411e720d42039c0c907ba2e840de83b9041e0b842b9872507f61a7c6648a271eea01cc69840e186e625e2068c2331e7d01ce04e84ca8083009c0208e250b2a37340688ecd021e38541e489c10b2211742c68e2d00e638a2068c041003a2152039c20f1379010600e82210016161c07083c90b2a18e4496859108ba146c2c68403080e08d4060840107c616fc039804101a20e9c623818b041e26f460344078016163401385911d0239f420380c1086733846b04407804e3b0464a440381c20f24110863908ba009c2c885951be637ec24382351dce3ec2070c02701c208d40ce80c10747143c6a8423587b20882070c221001600740038027033a0382110c027046a0f242c383a3044236a46d58407138216442578eb508ba36c46d982e71ec108861d18235001a161c33e80c10b2216fc4cd8220874708d41e48403080e270406083a2880f003433e43a38b22165422e8dfb0746361c6a14235846a365400e8027033a1b146074235880e00740138235033a1b1421984438b22311a219c615051a266c2c38220846b157c20381990c2a161c11a4407803a009c2ca8dd9033a1b1460c422b845633c2201c0270a7110062f08a1c874f11ec3a0840702ca0e9c04d84b904360d6c1998a3f027d0f8e2ba843b14390c6613387fa856f12bc6d9422180e208820c5ce8503163a32110c2b71d2d062e1108d0e82a716e474a40bf88d23322036c2671da501460dc86ac804f01b405f802702a601b405f84b1011a29042898050817f062c2ca80be85ab38a43ec8bba856f34542888e8a8317009c03684b10b2216540c542359c9637647228e151b2a1444678405180da12c40138023013e05bc08d80510bd507762888ba8817f009c011806d0b2212c40af809f02de015416a82b706be0ce4198809b00ae239420180be8317057c04f816f00aa046402482b70672015a0a9c15f1fc504be1448054814b3a1c74686e717a901b62c8806c810f19245af406d814a01b42c380870026009c01186fa825734c40958d42810f16542c680a50196009c011806d1dee20e40c5840105d60bc425b836d041228342b881530a3901b62c380a500da032c0138023010e19d4623408780da35a403680a5010e16546fd80cb1c96077409780270046344c5eb8db11d1206dc1dd8ae3021a3cdc442845d051215641f184311d7204dc130408780da0294065802713c2311a036c5870866127c22180a5046a01b425487a11d8a021c5cb8d63196a3c0c6b34087852a16346708e85010e2f4a036c43300da009c01180a5019619d411a849f0332110c13b87dd08ee16343e382890662)) (q (ReplayFast.packedGroup 6 0x11e401084a30b1214840af837908621fda0c4c15f0275054643d89250a02057c35884ad09461c6c55940158b2a005209ec0671b85022e27c852502a101d60338dac808f24fc31240158b1e011c00a85930aed011e0c48e250b1e062403a81e31cc2164c0238e81058a39f413380c10b6e1dec6b04047802a00842c48047018239f42db813c808f00bc00187b10d1611ec23e83eb06f2011c07b816505de0254278808b120d0b167c58b4d059e16dc39541898b1e062470e818900ea043c21e82c51c2910f62db8e28858b164c00184f51c59062603a810f09620b1471a80c10b2606247328cff1cd216dc37c418999663e6413387a1166626dc6028edb0b1206cc144838507ea06240b8843d1f690b1603a84b1021e0054329844b058a1124243c5b71c8d0b1600a8593021e0b1406084951f321d3c22e802f0d25112e2c9844b073e3edc2db828f0e7e1bdc687444b802a164c0608f990b021e0c7b78b5514f21c4c22e802f1acd03de017868101ee1d02224c4970b0227543a78f390f062b5422684c9083a14ac58d8b170a110e7e24b85810e9e3ce424340758b1e01d41cf8e6088431f240d8439f80ea005473e84211c86154c38e839f1cfe30fc0a58bcf15ee342a1cfce7d0b6e00bc22e8ac5073d10863b08c3e8713162471340758b1e005403a8e650b6e2c8c5938653084238d42c0844b08ba119c40440758b1e01d2048c6870cc901d62c980150ca601d42c4822b01223edc2db8e4714ce3a12115c45d005e1a94115409194f22cec59e8e4b1d1e112c2a9407580421d840038075010716dc62140758b021e0c03a802f188e2fec3898c4480eb16043c1845d071234e47858a5d00ea13ac3768d6880db022c04140158b2a0054063858f00da389400a806d1d06164c7d280c1012235744188e6e812303041738e7d1ac20244740406d8b2a01b21b1c363044d05de29980d68163019c6e2406d802a031c00a810f00da38d42c78015021e385400a810f1c9a391c06082e71aa202442c98e4a80db163c036844903b6005470e80c105ce000c67f8d5b04ce094461a873b07ea1a841c8845d1e0203645e481451de501b6224882303b600540368ecd000630941fa838502ee0e42036c01500da0b9c24b800301621d341fa8bfa8163099c12887350e763aec058448788ba35bc4e0406d802a0304173806d19691126735801518921acc5c941e3825e368208dc53d03c502be24c855e802b16542c980af1cc20054057811b19fe34847348d5b1dce11a471a84218ec230d200ac0af19fe00540578d2103b6121c70e4015815e34840ed8d091cf2388c13389b7051e30f46af814b0029076e2c784b0815f163c057413d9ac2390c74084211cf502be41180af027a076c2c98448890f0b9c036444987ba35847218e81093a215c1cfc5891cf5076e09e80af10462f3c6b081db0b263a020edcc3f0ec21c84721413d815e15b42c9811b1cfa3a0c6858e2504ce0b9c3c440af8b26162441180af073e0f740ed8497027a112452282b2889339147c98d0c873f208c1cf8487092e04f42248a450a620ee45df44499c8a34345798bd0873f208c3b08c07092e2d7c620834f87721dd20edcd63196a35a41708d50827b3a2442b8e4a815f046c0af8015015e3b041a782a1035e04f402b844909e502be10880ae802b057c01080f1073e076c3b080148ae731246238a5b1885121e6b48cb5172e354402ec495090d0026054800900b915b62c7812e82372bec154815f02360e9a2b1cf971eed155e0e582848953266c68f446f875e0ec45e8421988de267c4d185cf043111be10582190bae174c50244178402171a09ec1430afe04f208ec2a1023a3c821cfc4490a06159410641db82be126c7e9813c81e3158c2b684b5073d034658a81a280cf019c01385cd0961019e07885cd01a217340ed85b7041e019c7c040f18b9a1ed425840d19b5231d425885571b6603442c88d831b62126423740d1896216446d88d310962155c6d980d1095233246c18d95041e11a42b98023082e03c22b9cba10b0e15ca254c1db018e12a22bbcf8105ee1b6414d88410f9115a600d86c4896f031425b41db8ad212c40208c7503b612c42bb85b70b0e2e8440185728aef2e842ab84b103b636a42c88587199236ac6c18db1037a12bc33f851b103915ce6ca88131b5515c6234881283b7076c2b4c027096304bc6cf41db98ea04bc25885571b3e36a46648d831b2a0104234820f1742076c11cc5871b5503c6060809f0796132c11c804901e2086a258c5571b1a36cc6c18895096234c21a8c3510795155e09785951b3d14761ae851c8a8f1274771452f8192052c1f6c4b313fe057c2ab4347802203244d98471068e116c27e852f07da2a321a3c4ab068e1dca29cc4fd081914761b6829d083113ce024816e890f0ec4234874a889314ec281856d096904be05f80c9017e04bc0878da88123127404843c586521efa11ac3af00d102fe05f8dac84430ec4034cf3f1d7611241cd4015813e01a400a40bf817e04bc1108d3118ea0f1411a83b110f6122c2a3839a878b0f146d985b70726121c6c1807308021472243c5931b62127442b8486878b08d41d88db30b6e0f14224c48b0c3a115a1e2c5b70abe215c29c430d9d7228bc0464231893a157a110cc75044208c215fc2bf08b108c663a812f017e) (ReplayFast.packedGroup 6 0x9bc38185410e561c8426883f309f61e641e7870c8e57003c0cc867a8e1f1c3c3e846f9804e3dac17886f900551c8e6b980cb05e213f40a14721850a07ec16e471b95462ad237cc2a50fa11bb6178826089bf3094247c0830082020c26f800b0bb6123a323c0c90f3508be11780548c87130454e44df89be020c00585da8c6726c45f845db93622fb2221c4431d51137e6158083001630fc087850f1d82001c00c8be68887162c755408396be110c6128bed0106137c2ed8c2b17f6004c04f848f188a301c492826b0516117459f460f896620822edc6331849137e26f8443810630ac00980270d5e30fc5fd85870182310460381bd0cfe110a09fc671028e04fa247c01317da30d45fd8c3f013e301c145849705f6123c323456f8d3208b226fcc25010618cc61584e3002600bc22e8c3517da30fc04f8c071f8a191a0c7c681005e130454e8c5f031e183c26f84810ade144c51085db0e6d18ce0418c2b002631245f682e7013e073460388110c863102051c01314e1020e5af80a30c662fec234858d0106204c4054633804e30fa051c0a31869130665e84c08877160c61b41018b723452051cb5f0876028c61283b117da2fec43d86b109160404603443b88762d7a2b5cac708da267221dc0a30ad60e06064822082030a2c2b140a38146043c61f40a396be30fc051863307622fec2348af30e960e04245875d0d6a07cc6128b51020110d614689ce82032fb46038c4502be007c08040a38dda309c37680a30b72314a051c6ed16c2314c1738bef014610ec62840a38b1631341078435014510ee1d8828d1dc2076439a834918110d461a8843b09951bb62b58b5f0c670ec46c78bfa86933aec758834915c917fe25989ff0bfe18ca2efc28b0bbd1b9e7a4825e8dc3081454985ed0a951b6e644814b17911ace3048c968d5f3b1c5f646ad83f6064a349c201032519f60af801f01fd0b2664a8c9d19360b2464a8467190519ee1fa820511ce28ec2e3815d03c115062a085788ccb09140f0454187ea1502331c5b71d09114e10084528cc33b1c0a583e08c870a2c32182528cbf0b9c0e644299e7e3b7c3c08ebb0851191e392873b0f49022e1b2808a857f030415f427d838e09f20c4c0c1031105460608150893f15d424f430d804e0c321d3c0c1074d18ee0138f9083bf077c0234009802e002228bc56f0a2d189643f80468c3b00546c241e383c6011a089c113008d0676013819c802b005402345eb804e173e12583ac8b3b367c2b6c58d00e9123e3c1842887fb15b403943ad8b0601ca1d5c581093a20920bdc0671a6d011e2c9817b008e0eac41c8c8306aa2b34065859c8757163c0bd804707560eb21dec36d014d0eb60658c71004a3bdc5f643ab87562abc64e85cf0a610eae0238355804e32220b6c16d1e2501ae15487d1011a04dc0354047808e325208ac94716e9011e2bf84f3008e0ef4566875314f1011e0bd80470dd631c2023c57f09e6125c06d817b077a043c7a986530726185425d83550b9a3e0417b828905360ff44a88a791e7e011c1d683ab08c63d5c08a832687fb2fb40f981ed040e26221aaca8b151e2abc64c895114f2275424783ad0756118c1fe83548bc311a467f43bd877a320a2ebc5831c89174e2db8bd28b9f0ea41c28bec83b312740ec886a8b6b1d743b48fd68adb160c09744f194ce36c218fc5b91b6505ee279856d09e60c7c278817b19062b34064859d8b1208d464b417b8b1e13cc0bd831f09e21674492845d155e16245628c968b3b1b345f4457784ce3e82278cc9509e205ec087801b0d8a2fb2278c31f19050dae24b84951ad10c7e0bd831f001a006c7b5431f992a05ec2798bed128e0daa0bdc17b18f90b1e2c784f082f705ec2bb80c909e62dd41638c83076216746328267063d16760348c9f0b6a163c64c42c789e6032458384790916189c163457782f613cc1de8b75192a320c1d8859d08ba00bc56685768b3b0ec453a84950aff164c64e45778ea625e21dec4f3192a2fb4008850906d71acc638417b82f613cc5ba8c9b04d20c7c33d8c9e863f21ec24583bd058f162464b417b89e606645ba8c9b192a09a40bd8c8317da00442848c71092e0ef41b58c9682f70ec4134817b063e119c425865f14ee06fc3ae8759091a1ad433b8ed5058e1dba2afcbd90762393202cc0590101151e2dc84068a7b16e41ef453383ce043c6774509804a23c2279c59519110f460088a7086d700441c283f506d60f447b3839089e3164c194444b8b1e1752224c58f191d0b3e13586da8533019c66742318b12398a0f1c5930227005406480150226163c013887b124a1404194882709aa0544342803909121d8418d4113802a03242c78015022638a471785b5184a009c70e814b0ec22eec1108e148227163c41181e3002a009c258823102960f7c35a802705320b9c0898cf11716088467f4299804e39ac726822117b108c64118015004e078c2c48f3f0f9e160479c829904620b146038c43186a151c62342c59d2e39ac7458fe51ad50a6600a88231d6e3d1415f84eb18920b9c3318c430d1a311a118ce4d1c9638d472382311aa1078e00a80270962078c41187610b12310414c83dd16bd078e00a81e30ec231120f1c761004e3f9c23c8b0709d614ec0f184bd09b2184430682630ce6208c62482e70cc1078e7f38b070a76))) (q (q (ReplayFast.packedGroup 6 0x2d42c58199018e02e61c68bec80bf0b14009802b03320cec228850d04c215e42cb82570f2a0f2400e84831f86138402f89871ee204cc05c426184c202d219dc0c7033202d4162806500261fcc026833a871b0bdc3f98a8905490cee17b8bed03120a92130c0c7031a163400987f300f20bcc34d84d104c219b419c8a9f0a1a0f7427f840f079e178c2dd838c866309bc25f825c858b031c05a829f002608a41378201138606cc162858b0af20a5e7c082f7051218bc0d086710e4a31145fd84eb052d0b760c687f3053e01e2162c58b0af2023215ec00f0d590a963f98f810db20bdc2d3826f06760af2072cc2b17f62ce460380e516bd0a7e17982a704c105b60b680b50056033c7c082a7050a07440c981fb187d09de0a58c6484cb3a042198e7c84bf3a346708d6683830bcc15286c6821322fc084418b88d20b120b1c38d14de0e42096c1610b4d02d6096802b02c6062c05a8d0b021e01140078bfa816b04b40b1818b016a003c022810f038102d60968163031609dc046810f08d201143ee825f05120cc41328eb305a6002c5af8729016a3102132c16304ee04b40c5810f04be1f741988289008a002c5af872918820994603851d04010996087804500162d7c53988528383092c75f80448317099461541638382058c14f800f0316043c7638c9b0316058c14f800f0382043c7638c6503160a7c0e086a5077e160476f8f0b18d2249c4bc86a10cee141c29482dc83170a7c0b1812d001e04cc641416383820a7c0b186a5031633fc68881010b021c744bc8a2507520ec46868b8b03ae1f94632418b8382058c352818b1a42399c5918b271cd631a478c856b12f20c8629484c509da108c1f4418b82c6070414f86a5077e0c8453c874f1d26122c24b8c9b0316359a190c2c516862d0419043bf8332208c4738a93040a1b8479d827304de0a140f0801715990c866348f1912f2249c248848d0a0e2122162c5b90ad62b1c6348f1912f21b943278491091a13b421182c482c704b40e082c31c6a33c4724846b14f21d3c725848b092e320c0c58d50802f02a400b821702c50a7e5fd8c4503820a7c3528c490b7211945638f0b0e9e25e4372864f09de13b416ec423098a0b163f5832107d10a7e0968c2a838300ac0e0808d001e04cc64a41d5818e1b120e0c02b1f4a04b40468e431cc239fc685846d0c8225e45e783a9075e39ec0eb87e5192906361378a3682c7058c049416d84de07540ca412d8e0604b4009815d818e1aba096c703025a30d2099c023078d04b6381801315ea004c0968bed002e0f1a096cbfb018e02340098bed1d862d7c603822904c63114076c46b0d6e2772046c02b187d013651f8523072100ae015804d00df0bdc280832a809b0134013802b186901a600f8a8902be238a026c04d00260c3c13780cf0056032c4d98a3f08ea01a4037854f0a1a1544227881b05e201e2037c013061e033c01580cb136628fc423808d00260c3c13780cb136611d4076855107d60704037820081db004c04f830f04de032c4d9847108ea113c256881b06f20bc41f5820103810236067802b0026032c4d98a3f061e09bc23a808d0aa20fac0e0817504010236067802b0026032c4d98a3f08e2009c01c406f9ae60a940814069809a004c187826f1f9a033c07e828502ba1af2026c027033204cc07680690b2e09dc3e382f1019e00ac23b80f501960664096804d0a3a01bc142404d84ee1f1c1788fcd01961f744f880cf004e089415e843f1d660db4575864507c616f410d80390b6602340268137012504b60158bec80d304b407682770f8e0bc406587dd051211dc41f8133019e00ac2c1816d0a3a01a42dc810101663e9c237863d1ad505b614282010be23acc20b823707f20efc2b3857b0bc503b601580ed188904ce096858b1046161403440ed8266208c0768069025904ce2c580ed025a01a42dc8101016611b47458369069a35ac3028fa680d300ac0658133001601a41d78632826711bc034412d805630aa076c02b01da002c2c18823019630ac1108b5e81db033c01580cb061e09bc2298d7305e2169a067c273111902d60c681d1111a0a1203cc28504020b72037c1d103fa3aca032c00f0a8219ea015c00f1f9a032c01384fb0056052c4a386671e26140427e80b501da15647c4806511ce2a4c0d981cf03a609cc14282f10fa20a240d087251e6a3ce4067853d0589019637981d700f209bc03281fb00de05d205ac00f1f9a251c065814b0cce3c4c14f80fd03f602d43e382730e4102d61758133050a02d403e40fd81960a9c376402b89f6003c7e6802b1f021fe47b589250a0221ec2c580fd155224e40b6402b801e00ac187827304de3f2c0158585001e066437c8d73005605d417887230fa2160c1448339104604b2387ce4b1c8e1004726414f9d722aa4186412d8196003c7e684fb1d8603b40158575001e009c18081b3032601bc3cf809881db009c7c6402b805613ec0078fcd004e0c3c139826f0e1e07ec142819301561ea411b814f1e7603b4789812d0a720262387c00f061e09bc0cc835f03c2239a386cc81191a204c5b9402b804e13ec0078fcd03320c3c13988e7040a06cc3ef824504863cec411870d1d722904494853b0b961f047b584a300551c3609285cb00fa0fdc564808d02661c3a27dc00f019626cc187847104e6) (ReplayFast.packedGroup 6 0x12c2000c3f507220e1426e81990df6032c1ee838507ea0d1c07e83e1074202b4216870903fe109c10d8000816f176c05ac01709622d7c3ec8c42813b293404e40a5802e3652050ca4d1c8902763248608810b005c6078a4d1881020e0988d18807f1cdc19b87068033002c04480a0802f005c0cc801919d200fc041800f00fa33c40468c64807f005c00c8ce9033233fc01f848f001e01f454988e7040a28ec67882630366075c5c583b1010a342c0878eeb0d3a2c441448cb51a26129c6324085803233fc0cc801719d2123c03e8cf1007e239c0eb8b8b076206cc102800f088a160c687820f12c63dd43928bff013a3ce438e80810e2a0f94245889d06f900fe00c801719d200fc0cc8083152605b41318d150202101a02fc263080d0066042801900be0c8c36580190332017c03e800f07460234638408580be005c00c819900fa003c01380851d8e31f202fc0170032010402f4019802e020c0078205003238740528819101d02960cc80171c3a2a4c131803f02da39ac69084068033020c4738205033201f400780a5103202d400c81d701be02dc7258e8117ae0b3423483b1193a0a2411740df8106003c10280a5103202dc1918d68816f161400cc083001e081405288191526098c0cc803f02da006405984071d2d0066041800f014a081401f819902da0b3414480e5152609e413d81cd0e42162c0ce8019098e02a40b380b707ee037c04a41cd810602940728199007e05b44738a9304f2003c0f082370486162c3a3819d993e197c64c40e5833200fc072816d82da0672072ca9304c60c8c6b58f9f080d02d6041800f040a029440c803f01ca160c0e98c9d016a0ca40e641d38b0a03920e6c0e50b06020c47381d7014a06cc0cc807d001e074c1738323039a35920e9c55f17b23a446b585f312c50396041800f040a029440c819900fa074c7258e89193a02d40728d690b622f5a0e9c0a5010608145498199001e00fc2c5819d03a612cc25b89ff018a0b3414485ff1d5a14fc1a1859a83a7020c05281d301ca0c8c63841d3833200fc041819d014a01f41228199010601f4052800f0cbe074a052c08311ce066403e80171c2a029412b8e25092a11a43a58fbb076239dc7134257833201f400b8e1511ce06cc12f8e2703ae2eec548825684bf005c1d789bf04af352c05a8c7c814b005c7168585002e020c0cc807d1c2a095c63e8e25010a389c56d80a51a95095e00b8e2d0332020c03e8e1511ce06cc222858b1c52258c79a8ebf0b6a161471342459d0a391c5e985b11ac9074e0418e4d1d162f6464f85b1016a35aa0b6c6811526239c0b6827b04f2073c390869b0a4a19b20cec6811526239c10281770b8a09e433241778d02239c1028fdb0b8a073c2fc416d8d022a4c47382050b8a09e42f881e0828b1a04102875481bf037c02a412d9d760d24196871481cb003c4d840d98a4a04b2050c2011e2a01e2044c1d30fb501f603e8059801e239c10283f500b20e12042ce15021e389203ec2050ee2019201fc083001e005c0508a9311ce081443682d905020c4c18a807d010a1cb40eb803f008217242e283ef0bf2020c0078c890b160b2201fc07d040a005c549886d11ce0b641408313001e00fc3964085802e31f203eca93002e239c16c8281062a0c2418981b310da08140078199163e01f404287df07ca0364044832301ca06246b08d67021e2bbc52740e583123542044cf6b0192022206cc01719d238ac70a846d07061d5c2e28eb10bda216a05cceb11d760e6436b819e816b0314052c01f0ce90286041800f0332239c102806507ea3e8c1c2408d833a3b1a01fcf6b007e01f2041c01709bd017e0418017816a1b7c00b402b8186098200bc08d031a017c05a80c7019e3e0436c82f705ba01e4144833d04c6070433686730056005c05088e7036602e40d0871f0c9e200412f8e92802f02d4063808d031a033c03c84d109fe0bdc7c0833d0cda0ce4005858d002e028605a80a1011900ae05a80c7011a0634067807903820b740158265016a031c0c680cf00f2134427f82f71f020cf4336833900161634052801791ce081400b80b7081e178c2dd883b0101029605a80a1831a033c03c81c10332031c16e82a4811b028404688e703662a4c137827304c6003c12b805f016a031c7c08289014a114c0e0829f1e66068433987250e3e1a8432780b9100208ac0bb8d108173121c18040a584ae023447380a11526098c102800f00be06643ef82450486171403e8673028a02d47c0828903660684392871f0c9e02e4400822b014902e6350822b01b233c2050c08d152609bc13988e7001e095c05a81991f02028405c85870d96133205cc02b016a06642cb845303820992050c0b51f020a24063802b00be023447381b3152609cc102800f0b2205b4561829f0342167c39285c70d3e1c741f280b9060a0e0c0508d1681732f047278cf31c6e34b46a9408d811a02d414b80030fe6017c0cc82f70b4e055405c86d904c63e041448ac301c90a5e05a8199018e0cc404680b9016a3e041538201032606cc14b42c5818e0e3212bc05f04ae160c47381b31526098c102800f016a06643ef8243058a162c7c0807d051205140d087250d4208ac06c8cf11716343468889e91a250b16473858b036600ac7218e81179e39fc73d8a971a15098613787b884af)) (q (ReplayFast.packedGroup 6 0x16342c585830b1e06d46dd8db51e1a01ca0dac58d0b16160c0da8c4a83a716e401141b584da11b43e68a331cdd067e62785831d0e16342c58c39030b11a41d787491d2505762c6858b0b0605740b5cd231a0a34a468d8cd1075e01c44a885b91a5505762c6858b0b06057468b81679996347468081b90c6e0ebc41485a50bba32dc3d9826319d63cd43f180f282bb16342c5858308ce057466380e1199905762c18bfd08ce16342c581b902ba341c5198ad90bce098c1348cbf051203cc676415d8372163433c83af17f104f65fb8c33024630b4606858b0b0630bc099c26d00e211ac0dc87cd131e0b0472f87191db619dc3d086590c0d048e2c6858b0b06163c3fa8de5024635fc6ef8de119ae376c6ee812b84da277c38941238b1e160c2c5858d1bca048c2c785830b1616346f287f50256382470782e11c0504ae2c585830b1e04ac702861d1bfe18dc1368acf1fd504ae2c1858f1836162c2c783af1472307a091cce319ba337c52c8ce48233299c6724117804e37ca072c4291a85038e06482351be9037e0178df8816f3c5c0724023816e008c00080df00822eea011c0b701c6000401181170246037c08782590b1a2dec3f6858715a1045e01180b70002009c2c68ca30fb2031c5bb825917dd008e05b80e3022e008c06f810f029601c45ec810f02962e2c2c087830d4211a43f5832f14aa249c4bc83210e9d008e0008117016e008c01380df179d008e01181d4822f00042c3808481c7038c00080b70b0e293471340e3800202dc08b811901c6161c00b819908c2295a071c0e3023300740ea40e381c6295c0db8b74822f000405b811702321634618820f0b0e1bd461741238b0e29345f84119801a057208bca4d01be161c5b140e3802204ca05bc0b7002e01d205cc017027902c600b80b0816f1634000c00100123872054c7c3029631ba000c00102ce00240548e61021e19245e48c89186a17841ef8f17124e25e41f286fc8153032c32486db1869002600480b701c631f46128f3f03d638945dd8a57033e02a40b58d4b0336132c1fd80b881c7002463e80b7001211140f58c251d7e1b02066c1b9030902de00b819907f900260008119001202dc3d08edb0b023ce4087864901ca295c0d980cd18ca2e2c054819f0fca32d41d489d1099503362c0878308d234e44bc83a9019a1f943d6846e819b205464b40b797f616043c18469010a34e438240098002046475f80b70f423b6c6858c3f16022f3c79f80e5192a39ec0b580a90512097452b81b303361f9400480b907ae0b6c1fd84cb024502de03881cd0442102c0da80b703ae1acc2c180e30b0a03340a5894718e2327c0e98c9881c73cfc75887a11db616043508071022e052c4a38c9b18e2327c64c8f6904da11b4200894103f22ad406b829101c5045e3d08edb17b2045c5ea40b78442073479f8eb100e204ac4a08c490d662fb414485850fa2311c1728401030602dc603412b90221aca08bcf6904da134c08b856a819b005c0cc8bd716ea0334095849d052a160c20a41d784ee2e2a0e9c40119390736065837e8233005c0008119002e04bc0cc85ea823336a466485810f0631d4234874f1a7229741b940d18f4e0c0a000c00101a231f2072c1b917021b4a068c001190602860638001002e31d45f68649149a2dd435f86b2810f0fac2ae4001814238540508e1d0002028404380c1073e352a000c0a100023892050c0c7010f021c0f880171b1a021e00080e5014238d403881991c86021c7268e4b092a30ac08c8e470e1e354410780d1003e088c14483fb1986015426583cb09b602ac25a821b0a760bc424d41199856052c0438e4b1c862efc35d85d6810f07340438e47041e1bd44264087862e052418482ad1856046404341cd9c8635440438c2b033f295c79f81b31d7635bc3f24119815204620b5cf3f06023aec75881b303461f9410583a916a5028607280a08233067c00f8cc3023205aa0cfc217066a015a0b5c28504261d1a072c00101ca059c0b5819f02963f440e68bc9036e39a467f867f1ab507360f586e317ad067e0a581eb179d05ae1ee8bfb187e01c46238b5f02d606dc33f8c0682d7007c0af80f11faa046c28140e5800203940b58fd1029607342c583850752074c7328d5b19fe067c5e441d380220fd41c8845d070a0ea45a28a4d0b0a358a0e6c615070a0ea44158bcf1ac2342c0cfc20f036e289c7b9819e82d71614042409d802e34c2000c0c9013a000470a83d11849033623b814b0a3a007c0af8821091612b4251812706f2330c05682890996033402b40b789d60afa050c0170332173c05a404f803e052c23b815f104212b42518379015a013a04ec017000202746c58e1907be3c5c38581b702d50276000809d001a052c2ed409d813a07ac5dd409d802e3632000c00105660294043c087016e160c0504087841e1d9c5df40018002073432480870f2e0f7400b8839013a2f5c5e98bd9172e10045e4409d839a160c04e4087839a0f7404341cd802e06642f584b0833b0f7400f82bf02be046c27b8821089e128c1bc849f08620e2a0b3c017033201cc098c583096103f603880e5802e162c25840018002385406582b3002e162c0008e15019602d45df80df836e295a05bc649178902d605f8d928003162c0008011001a02d2000c58b016e00044d8801705aa) (ReplayFast.packedGroup 6 0x29602d8051011200ac2c6858b00e202940bc8008814b029405b80c700e212543dd8fa7001a0f7430c8bec816f13d41ef8003016d029603880b30011028602d80170b1a162c6648071020205ac689408980b6005c2c6858301122d2c663408980b616342c580891cd216342c180a10a22398a050c58d00e2074c735408980b6005c2c68d9e80b7163c02d8d830112029204fcdf51bf211ac0954089813e0224028802b0b1e02842758c1900220fd40b186850c7d028660c83f50de237e204fc089005600bc23e868108f608b42b78742811316342c78de500b60144015858b0b06163c04f800d1bf637d40448d82813f0144015858b0b1e37ec60c83f5072211747d48a78811312545d883610eb637e43b287910c4d016e2c7802b00b60144070801318ee3ea4214809f1a85016e07080510b16163c6fd80a500b634e4389845d01bd016e052805101c2162c2c78dfb092a00ac2c18df501421e1435a80bb1bf204cc6e6813d04c6094412782e505120a3c6a1805b138607f413d801301120a1434d8a6280b709ec0098089039e0a14341869b0cda182c1c783910a2a0f4c0ac805b02d2040a09ec02b0b06162c00980a10b1e01446fd8df501c2125405280bb1bf202247df8688826700ac2c1858b0142163c0288dfb1bea038424a80a501761b7c6fc40bb8efa193c3bf87cf08d60b3c1d287511b9a0a24131818d1da21b5409e825a814b163c66d40a181c200ac00980510b1a162c2c1858f1bf637d45d884950eb61d943c08d3908ba0e3c1c8843707c2292466d84950eb61d943c080a11b9a004c69c845d0e721c4c6fc861104c609440f984f4814334e422e8fbd19b61c4c6fc40518b1e37cc2c58e810b06028402881ad0a22342a050c0171b5216340158e2506f601c47d280a0805700ac05d8a4d026500ae01580a5017504ce01580bb002e162c2c18e571b3201c40cf8e58805702ec2c58583005604cc038818b1d3e067c74e41ad80e23a7c0cfc5b90826074a0c5c133149a02ea099c02b0176014600b8da8805704cc05d858b0056005c6d8402b831604cc05d802b0b16160c03880b31d120ebc028418b826602ec00b858d0b16160c6d28a4d1ce504ce05d858d0b0604cc0b3816b0b72061652680cc82d73b7c79f80010e723ac414684931dc1059e00b8d9e826702ec00b802b0b1a160c2c7849502660ebc0d6874b0ebe1d9422e8edb0c9a1ce41b8816702d6098c3fd807282d7005c30886350c460a340394167964206e45944133826602ec2c1815d002e01c46d5415d8b723a2a099c0bb1e7e3ac4011828d09263be2091cd2101e701c46cf40cd802e368c0388e748177163c6ec80e1019a160c2c785cd01e616e409184950b0202ec53c8f390f06118c22f844d09de337c1d7864b072e106c560877915da2bc41ac41238b16163c2dc85831c160ebc380897881e70384066858b0b06163c0798fa91c22107c70640f381c203342c585830b1e37ec6fa822b14cd03862c6858f1bc903362c78df2805716342c585830b1e00ac08c80cd01e6048c686801702ce005c233813301c2331a099c0710372057468381331a1105760dc8467021e0ebc51985e71472098c134828904ba33b2091c01702d503ce00b858b0b0603cc74381231d4636e4288807103a63a92091c58d0b16061473340f38b0603cc0918e7b0b1a160c73180710b06062c7454123802e160c6d540f388da005c2c6858b01e631d40918dbb1b420d34786836917462d3c0a54123802e075a079c46d04da1f345198e68819b160c2c7858b0b1a00ac08c8017019a365c7278e5119e601c428881d31ca503362c1858f0b1616340158119002e03340ae8d92819b160c2c5858f0b1a00ac08c80f3002e03343888071024633d467c8cfd037204ce15a81d2824701c42c1846b1caa397428881d281e7005c67d8d9d1cb604cc72b40cd802e12540668cc519ea33e40dc836114da0ad45c38edd02963182066c0171a721dfc3be8eb11db603cc6cd80cd1ca903ce7228d390efa193c3bf87cf092a005c09987630ea20e946c5826305120a540798d2e82331fd408c8ddf1bc2335c6eb8ddb1bba067c3898d7f0efa09b478441198232379c7028dff19ba380c1d78feb0eae1d6432b8677108a1d440d9826d11ce187208ccde502320d2c08781231c161c4c3bf8ebb0d562ecc0a58c7882473fac3ac87811a7237ea08cc11919bd00ae2c6858b0b06163c09180170fea067c0158ce319ba336466f8ce5144a1ae43ac402b8b1e160c2c5858d0246067c00b87f5005638247078e0314ce37b2015c58f0b06162c2c68123033e005c3fa81b51bce38146ff8637075e3fac3ab87591d76195c33b895b0b4a1d446a281b304c609ac0c88dcf040607f4015881701e506d62c785830b161634091819f002e1fd40da8c1683c31b9c07941b5802e160c2c78c1b0b16163c00b8a250eb21e0469c8c1e833f005c3fa8ddf1bc2335c6eb8ddb1bba18dc38984950efe1df43a78ebb0f9e193c3ad83a50c3e1d441678603175a0a241318dc90caa002c51b825b1bc6065c0ca813d85e60c2a091c1230279057671c8cef026638f2091c12302ba067c0da81e103e201c4236858d0b1607e42d087cd0f4216e473c41f98b1a10ea0f8c1e104da11b42c18a33188107862c18dab03af11b42c6858b09e2367a0dac19f08da)))) (q (q (q (ReplayFast.packedGroup 6 0x5b464d8f85004e035401482a3088e08044e140d580121c6a014c04700d6004c18787d11f0a00a4004804700d6004c18780cb1366211c22e826302da326c3d08c970012193c372875116fa31ac1a78f0109160354639406b830e31dc0238f8502da326c0c480ef14fa1f44014806b15360024065822112f211b45b3406b830e31dc07787d1008e3e1453e802903122dc42c9806a81df00240c4818718ee05b464d828905520aac0778c8518da1ba464340ef8012061c63b82ab004e3cfc75d804705460aa40c480cb0442040c07741898012061c63b816d193603840138c81192632340c4828905563244183868d089106260b68c9b008e3e140138a7d0fa200a41318b7318c611b44f485931921061e00481798496008a0b6c009049605ac0118c7682d7032c0a2804682c3005c63b80c9000e2fb40d588e682bb0ec41dc8c8482a712741478562828b1f741558123854609f4334411d851e1b3a08bcf85038e006c099899282130ee423f4107818e1bb2035cc87001232141dc834f0a62122c0358c6c81df2da45be8b731fca2de2076c0090e1903861aa80d9811a164c64e808d008e036406fc8e717d90366004808d0b12325c02381b3038e2dd41dc8935193600bc271845d1026320a05cc00910ad023602d8c768117002411a405b802e207a016cf850b12038434940098012016c06c8fa88013022c2c78fb3005a022c2ca85890b1e002405c8f810ff23f642ea866301be0a24783836b0772158a045c02d00b6002405c8d4319b602347b6858d01de1b7c36c808b1bf2098c0768df2811b023441c802c81bf00247cc408d80b606d2016c02d0b2a023205dc195032e080c223408d805a02ec046844a817700b4004858f1f310236046802d0b26163c7db408d817202341dc83b501760a3c24e85b703e621ac1f38afd0e6a14d47ab83ff034a03aa05dc38900590236016895b0eca1ce40f9886b0b1e10f2045c05b1eda3ea400480b9004e21ec492858b0b0603bc26a8df5097a0ee405d402d80b600b46c181ed011500b602d8009017200b46e68d431eda30640f98065001e31dc6ec808d01de0ec40ec80de80b7005c02d80671b5a016c08380170332143c2c683ac820f005c0048d3081f3117401787f481e337cc00b80711b5103be6f280170246379206cc58f104503463438280816703c40f1408b811602947b6408b9eda3ea405c81171be6379443d858309160e546fa40098116002412581e30166360c0778cda816702cc038808b18ea030428d808b016601c463a80b90b6e36b40278da90b1a367c6ca822b076204b4521404f8182013a059c0b9011607ac18f404f8d62013c0a8405b83d602e2004c08b0012208c21e86d91f022b0c14e88428013022c06c800918ea034418f400981160364004807100b500262c6808b01b2348400480b9005a022c0788fa9036e03042c187c502ba02cc0e687bb077208cc161848b0e2e2c1c0c3815304c6101408340f1874e011a02dc08b1072016a06cc1791b1a01c42c78dcc811703e401280f10182051404580d9000d022e08e80f90dd603c405c802d011604240e188e70326164c4e18fed078a16240c74109804a030414282af02c20424790408b81f20094060836701161a1c2e285c9087223c4009800f07f10516411811d8b1e03e60788017018202e40168fa901f2047410280651526239c00786cb03a214940b5814d08a605840e08143050213ac280802f153a37cc22e83e5028a02e42438de50762130a0b5c1890e5903e600b80f9001e306206cc00f018207f410180d9040103e60d680171f5203c406080b9005a001c11e81b50a0221ec49284a3095a05ac07c87a302da2a9a0dac03d1ed906b600b80b9005a062e0328c1882d721ec49280f91eb6272a07bc68b07d603da0b4c58f141503c600b80f1038a0b4c16f8c77018219f2078c8e701e2047600b8c1882370b446ea40f191ce0db41ae80c1017200b401282a10b2616540d8858f10460874358815f00aa047407884b502363f520acc00f0e7a110415e413d827a2a9c22c413d88b2116c5548554817302e409e815900e2005c2db85831b5905660ac80b9027a005c03885d91b3d056605c813d002e01c40cc839300e602e409e8071002e04bc2c584351b6104f605c8017063e208c2c18a4d02b903be13380ee8267139454185ad04fd0406312828081c3070c10084470d0e283205cc0b90b26040407041039f0a08044c941018202163c081412b912e00a2081c5b7038e239c62141018b1e208c00a87f90225038605c858f0ba502e67b68bb1007a02e47d440df8b1637ea05cc5831bea02e46ec887b0916249422e80271f76379205dc87b0a02160c6fa80271bca12b425586991a8637ec39b86711bf20bdc1ba8dcc817321ec24589250a02160c6fa84e30a1a133c29b858b1bf2350c66d86991bf619c417b850b1b990296222803c8143004c39e820113861b5413d84468113164405c405180e2005c258403d8b06162c015805100b602240508009007a029405bca4d1d11029613383570a221fec0db873b0eda00345e8403d80b6005c2c18dab00b6002405b828d00a2022424a801718ea02840158763014a1cc401e8ba107ba0b9c15b40b780b6005c7ae40a58ec60dda004c05b002e16342c1858f00e6016c044858d0b0601c4052815d0011) (ReplayFast.packedGroup 6 0x32427e8165028500060048000835700241a741a58012204a0cbc0090ef50636004839e831700242984189801208820bcc0090da505de004854882c30024364413380121922095c00914ad048e0048ab0822f00244ea410780122542082c009158903960048ef081c700244db40d780121d3a040c0091dbd019600481f48087002477c401d808637640bc801d1be6009c6f2804302c23762021c0431b9a00746f980451b06336c41c8dfd001200746f980271bca306403283f300220e141fa8df907522b1c79f8edb1d763da41cd81f70916020463b80ad0aa1010e0218dd919b601146c180651bf2030e0048ed90f423b6c04fc1e91ed1011603e8c188087002400e8df3004e379412581171b060114071401d803a37640618cdb0012010c6e687a10c9e0f7c35a826b137611ac303825109d619cc172865b0cde37f2021c009003a376466d809f1b060114009804300ca350c6fc846b032637943a78499106d027e00e8dd900ca002404f8df501ca379466d8df908d629e41a2409f801203946f28cdb049616640838df9013e11ac1368dfb07be1d3c3538f170916125c06b82271a863de40858bb1055a0412083c01d00ca3762072c01d1bb2336c072826d0185039600485871bea00746ec81071bf203941b18bb0820f00242c38df519b611ac0c540c380ca37e200ec01d0b0e37940c48160803b002400e8d831bea160438e8cdb08d21c9c0618bb11bca010402185911ef6350a061c009158a37d200ec0091bea00746e6817917621f9c1e18df8803b007409980c31a8500760048df5003a379437f8ac4803b00740ea8c188187030c0bb8bb08187002479f865707be3c5c6fa83bb020e06fc40982270b4a3e0c6fc4045983215046ec812b1bf2030c6f9810f008a052c63b4045821e003c09180451bc9030e60c800f034a37640138de501860582095c18d025637ca0c6c4450b0e37946f9818d183104ae0138de50256349460c4193801210a20c6c5411a4a048c6ec4065983201940c681971bc9063603281a51be61e1c22e8385075200445a28d431d8631da032c1a51be61e1c22e8385075201940c98de5168a350c7e88c7680cb00246e68cdb01ca01946c18bb1031a161c3a28df4834b11e43c3418d9bca0024008818c832f031c0c9c0110089039660c80e5171a37920c6c18d1be610a47d8418d8f6e0fd460c40e58c8e37cc60c8009001a251c072418b8b22265c6fd41078bf600246fc8467020d04ce06d818b024604ca0c5c0091a8637ec7c98cda82f305e46f98189821e06220bccc77019205e20c4cc7702f3052c60c4177928e30620b6c0091dad05860b081231be5045e6e681170595048e0918bb082c300241c08bb082bb00241ef412b80122ec43208cda8187306463b814b136204aa022cec718ed010e02280130086062a022c009018637d46ec815d1bf201140058cdb176205842b88df282c300246ec8027044237920aec0091bb237d40ae8df3004e37942c083af106905760048dd9018637d4233815d10262ec400581e082bb002413189971bf616445628de4820f204c6fa405f820e031c007822904de07ec00780c7045209bc0678107050a017c0c981d1048602041f280091bea01946ec864b026716446f24107854e041a095c10f1be5048e00484b919b5045e4178dcc820300243ba40ed80120c0203dc33300f60be205ec2070b8d017e0c680cf0e41017619c810680b300241d5401b808e040464d859500be016400d805d15ea31ea02ec59500be01642c7801900ba324a02fc04702c205e4023405d80360164023805d040a2faa02ec00900be065a00dc0590036011c00985950b1203b202cc059017a164c023800f0026006c5ac8bf317d201745f240df82461f7205ec047034a016600d804701be070c0e48bed00b20814641811707ca02f404041178012192c64b40df81be011a00dc1011936011c005801b038e264c3ed88e7141204ca080c0470bf6045c014812b038e185c51488e7020104ae08b80e10052163c0958b7b16fe2dbc1738abd0d6a09441358b668257045c023812b004a031431084f30b1205740238593192e2fb447381b302ed04ae2798589008e05b40ae812b18e105e60078bec825700242c08f3909e6256c2bf4117808e05b42c7804702f2002c2c481c70c2e264c51488e703fa1894516812b0312011c00582a30d8e045a0c4c5fb050105e627980090b021c746418c951372162454d4177801224d464e4103838a111c10082fe81db322c6318c8108d203b206aca9b02ba2dc2018c0091e7d00662c98031008e322c00c8c8100b22faa00cc37b020600642c480ec8033011c2c486170032098c06a8c9a8063164c0bc8189006205dc1d78589195105de004810312f100c608181aa8033011c2c4868102ee006400d81c70c2e18941af8031025610820d5c00914f1040e22e8467020506260c48ca4834b003c5f741898012069465083af0f4219340c481b3126a168c64d85e50c960f9462f41898312011a0d2c047039206264738bee82f332540bc8c87008e01645f941798b12002424a804702f232141a78b71038e239c5f44179808e05b602c8bec820700bc64d40ef80121e82035c0090b01008e0048022805300a40c38c7680531624004802902f231da014c593008e01ac009830f04e6098c06589b308ba)) (q (ReplayFast.packedGroup 6 0x1c401e84b0808b00b400c803983c60072008c02d0032078c013808d002203f400e4011806e00640168283124a11c41f8887b0192009c0f1854f02a2014c25e812100720aec17782f50ace03d41fa8011070a19842d785a90b560b8c05e4019802e00740258019002e011200cc58f003101366228c41188e309460380e5187d00660098595009a2bec00c404d805a164c2c4801300a20bd407b835f06ba0d6c2ca8579050201340438617032a04fc1f58a47035213fc09a840d01320062028c5890af2164c009802d014202ec4368a2d06ca07141688a3b009a07dc02882e500de017c00281b104160574361806480df1a142e0816280bf162402f87931259017e00985790b1200b405080bb10da28b41b2804d05b616542c983eb00be19ac2fe856510b210ac0ef83e080bf004c2c980a10b1200b405d886d145a28ec2bc8365009a014409c805d80422fb2028c087027e170455c402d818e0174028858f1ea61fe400a80130059017603786d91f020b4417b805d00fa2104336833d00be01e418880a704820a1c62f84c1005d01e62e485c50872287a02fcf8105ee1b64168805d108219b419e806f002a017c01e82e880bf1b647c082d1040e017402f86950ffe0244143405f85ee1b647c082d100de017400a805f050a0c5404a405f85a20d9c14386810129017602e801700be3f6400e405f80de1b7c24280c70fe61b647c082d105ee017c030858f0b123d4c17685950f92174403c8201088e12ec342831b0812069c09f84e909fe0de40d785f701ba0922030c0170039017e00b86eb0039017606387f30dbe005c03786d91f020b44007805f00ba1bac36581c108a6046202ec8e700de1b7c24280c70fe6005c17b8f81044a3d4c02e80f900c2161c12c817c80c3081400b80610976269c4f681e51315017e00b8fd900bd01f603786d91f020b4417b80c70e0e19c433784d1090a1a14343828700f201f407a800f11ce050c229859f0a9a105c3e080a3029218a431885910812069c27440a3807a051a03ec2f7018e0502037c2f7018e20f419f405180a220e403e806e80a31b647c082d105ee00f404a86810d0e028c028828700fa0b1463b40a3802e0a1a028c03d0b22014400e409585d218bc336408782c60e4428987ae810b125c06b4073893a048a029c027124a21ec00484710979012e025802101c1012e0098f6a806f009c23c804b00a6021c042803700e6008c6e640858c8e014c0258479004e0214043c017002618e426b81b50039021640281ad00a6012c04280c509463f9c0ab835117d9021603980b105ce303c60c8c0716be06dc2ef4077804e30d2039c03703c5014e01b84790dba078c0258479071605cc3db801108ee0d4c1e680851831012e0648b06806f014c23c8eb901960f4401b82750a32290429d848b01461e340588805004e01a42c980470b1e02cc0ba84bd196215d4108840d013604dc3e882890096356c6238e650a4e2f22025c0b10f1a032c1e884791482122c75c84eb006e012c40280690b263c44339865304ea163c01380a308aa02cc29d84bd0ab2011c28c8175196208442ba840d071616ec04d8155026e1f4414480771aca01cc10c407781d61bbc6238f450376310a039cd6307722e5a034c24b0399012e23c8eb901960f4401b82750a32186c520853b100a009c03485750ab213641c5860d0b0616ec20681750b6632c40258237012e2fb2034c585006e09c423c8eb9148214ec065878d100a009c25e812700e601a43e84073806e11e452085851d7214ec01384bd01960f4413a85190146232407d813a80a700dc131805300e500de23c8eb91482184c3088a7d0a2e136401b82d70c56021c2f440738f1a032c1e88b5a80a7032c051824b004e014c03b809501fe01cc23c8a410916092c313802319bd03fe0658027198e04cc66c409581960f4401381bf17f101de2c482890fa2032c12e84791d7229043c6880500ee128c18e8069826e03fa029c0cb07a2009c5fc84791d72290429d848b0196028c1e8878d012a27fc28e84a3024e07242908a0706f2184413a83eb071602cc03483a909ce31d4029862719bd072623c8eb91482128c0e483cd09ee0d4a0e6c0230039072623c8eb90c02290204ac1c90b1201de23c8eb9148214ec0138585097a160c23c8eb9148214ec30d8805004e15d42ac84a109b210341c586110c1a01dc2dd81750b661e740258137012a00a20e4c4791482122c06580a30f1a092c01381bf09ce01cc3138b2b19bd06fe23c8a410916032c05180270b1e12c43138d0c8163138c064879b07a22d9427180c907a202c4051847908ae009c2c781bf0b1212c4245862718b106fe0138e6a836b10dc2c4873d07c2264c2c985c11f7e1832058c0b10039033666c82671b9502c62718023004e005c0588da71a1211e40da80cd0f162f342c28eaf1cf106d601380171b4e14445a48e7913fe357a058c805016206b60088f6a8163057435a8647036a06b401181bf0392160c05841c99e6a06dc45e8c5a837f005c5c78be306322ea20d6c1b50c8e11e40118017035a349c7558dc11d5e2f820d6cf35002e06b40628457091606fc5c781dd17c506fe00b8f1b0c4e371a0dac58508f227fc3238c59004606b600b81ad171e2ea45a48b9c835b3cd478b80170f7a0a2c6608efd1a7905960118dca8013) (ReplayFast.packedGroup 6 0xa3c67d404d80560e4c0d380110076111400a80030e7a043c06d88e7032a164c797811f04c600fc5ae803b0022125c022810f0772229c5ab810d19f500fe0158011021e3912015c5890056007201ac0a5002100ae026802b007e011401d828b0346083c002804500221114299858d01050016022803b051601340d181a100d606cc105803b0022125c022828b021e00140018f390d460e6c56f832701d20ea41fd8155021600d404d806316e101367588030807f011401d828b002200fc24b804d0e4a3ac417e404d802e00fc2cc8051007600440228c750516125c17d839d07f6031c22280db00de0e4c2c480050346082c04d858502520aec25d804d01a623aa028c045002200ec201828b092e0bec1ce841d00de132408786f700a61cd439d83c11eae3ac43c1876b064e068c2268ebd0a5a3d2a01fc02b008a00ec14580170b3200fc0284053808a099c597803a80a3004408782391b2500ae01580450076014c028402b802e00aa028c0510b0e005c040805f198d0206008803b092e040202fc05f08ba1e2c01d8587008a0a2c0b08b8880bf161c0b6803b00de017c022828b155901461d4803b138211740378587008a0a2c00b8cff1b3e1bdc133873b0e66150c3508edb17923e54028406f80760214008405f802e331c0388d08808b008c02f80c700de374402285951c41011601d8011031a0112037c03b0022031c2c480450006161c0c98164808b017c008810f088a031c70b80230b12011202fc0c70022111402f810f0046011403785951c2501be01d8011092e0e4c08780c700be2bfc581806f1b1611140118045006201ac08b80d71d763d5c3c18ad5089a0ea410f83b3076e141429589990ac2042c2c9808f01d2039c70d829302b501f601d818d0021017e008805f004600742ca811080df0044222802302fe005400e405f831a00ea02dc03b000a000c24e8b57168e0472008c0c900b6008c02f805b00760a2c00880f10951017e01d805b051600fc008803b00de016c078805e80b70064037861d002233740638dcf04ce016a037c061002301bc008801480df00542c4803b018e390c037859300fa38c474e849d01020ea41d88bdb0c2e2664131810b0239020606380150b1238c401d8b5704c6185c65c815317b501f62c9806f1c8600ec05c849d1d0101be2c9806f002a000c2c485951cda390c0638e1f007639bc2a981970d3e098c0ca861703662f2c77f81e680df165401d80c70b2601bc70f8e6f051e266c00c8e7080df390c2c985890076163c74c8ea1093a02e2008c0110e0630fa02fcd891b79016e2a38e0680a70a2c01f4051800a000c1ea878b0682018a027c267009b00ec14580e28077030401d8d51021e03246b0404b82fe078a01dc03b0096350c2ca8d5a809700ec025801700a205ea01dc0c7009a078c025812f002200ec6b28d6b003a083c1738f29009e16142df404d809615e4603404b8096005c2c7801c809701346a1809d009601346a180519ab6161c027ca4d1ac50136063858b0225012e06381e31a86301c025804d0b1634ea026c0030c3234ca025c0c7196a352c13380c91ac220b47a8403f84ce038a01dc0231a7d00b609289291d71006600c8589003a005c03880190057161c09840198056012c0388dab007e0064013804b01e2013c0268071005600b4020801100762e7c040850f0e721e045c88591174e3b84172849b09d60cbc5c1403b802200ac02580711b2a012c01886511d62195c01d404f8046012e00c802d0082009c1c9803f0022012c6e78dc91ba22eac0d2845d08ce00bc6e9404d80b600fc63b402b802e00641c9804b007e00b46e88027002201146e483d9175603e40d24019807e007401580c9002e01c402d8167017e013c607887b124a135406485010022006409e8aa9154a12f2015c03f0056007400b80f2805700fc00e8011002e01c4015812e808b373c0878dc8807f00440168051019203040f18593008a00fc0264051802200b40f1804500a20b1c01fc03f00a501462ca802d03c60114028820300be185c03e828080bf017c2c9802d03c601140cc806e80fb002c760862480df004403e808680a300b40f18045011a014403782e50a4a07140c8826301021ce41288c24811b011400882c700a5021e016804b184501be00885ef0b2600b40f1899300de00b40f18045002201f66238c3f185611bc083406f805a078c022819900961654611405183fa0142036c021008d01460e18fec808b00b4102800f11ce2a4c0228fad1476070c292805105020d6c0b4810280a3239c0e1800f040a3eb40284019805e21ec23980188097012c2ca801c8097004400e805f009600fc67f8e6704d616242c9806c809730d402f8011008a38d40258e6080db38d47338e631cd2398431b8176807f00b40f185890d0200bc16381fd040a0044260818f18be1cf41008525007e19b427c86970d3617d42ba848080bf00442c785930789014e321802e80970f940168445002a003c4738a9314763eb40e18525009601463408159120e19b434d8a0a8097043c56e8281142a05345774045953a00440168045002a044c06489250a0221ec2c484a1027a12242e58aa50a3e01b2022ca9d001e2a4c2e48a3b01a1006634087070e6e151431683250f8218fa008c04500220064038859c8023004400c8393008a))) (q (q (ReplayFast.packedGroup 6 0x960008011008e01b4001801f0b26009c1428095004a1f1c018809b012618ec11f84fd0b1e03742064031955604dc186402580020044023806d004a1624001859300320954195800909ee163c0188097047e091c2e3854b006e3df2018c0010032009c208840d007610bc2e18a408057000400c8027007610bc52081250b95009600185930fa2072c0b882430132025c09b863a8007007c54282a9074e057c00180410aad0046000801f00323e1406780850402111c142801103223354016823a803f0bc404540118032000404280cf1f0a164c10084470322270c0168079029d001e0138de48003007c0308001003e00440138025000e38e46c98a4d1bad001e0128001003e023400c8027000e00cc018802b1be100c60c282e7149a010c7394007804e00940008d9f0002007c046800713fe11740138031006a37a463b8027005e2ebc0668aca806b00040138a4d1cc500c660b8a4d186d00962c28025006100ce6c08da70eee3692018c0270002007c60b8001003e023400c8027187a1ddc61d40258002007c0468007004e009401783ed003a39a40488bc91d5e367a012c03118ea009c000801f0b060092018c001003e023400380db004e01f45b9402598ee1f64647401f83c6007c000802700be308a00fc001000e009401980768003004400f81e30002003e00d808f18550006000801f03c6001c018800f0a1100c60cc80a1014d007e000801f0022018400e8d95006231d40038c0f005e04b45d04001804e000400e81e30036023c612401f806a008c00f8035007201160ae8f351f4207bc1ed40398086160c01c85cd0032293422140398b16160c1738a4d008607ac026401f806a293400f80a5000e2fc40f58114806b05fc01c40118092007401a8011004500d60258045009200d4039801c80970114024802318ed011602481cd006a001c02283ed0096311c5fd8eaf16bd012e00e8049809600d602480550b2600d202ac0490146078a01ac055006a162402440558092078c0128088809300740138017000231d40038045010100ee2b38ab6806b009c01d80588017002c01a401f814a007c00b812f00e201241468179033e3a2a024c017016e04ba00fc0a9002e04bc03880070b2612cc00f824b0a5e3dac0af805502de01ac158804900ae01ec10d8367151102a600384b313fe02bc05484710a9e0832057c0a5000e164c4ff845d020a14bc60d40a9800e164c2978c14814b028400b812f02ba04ac1658f350d8606040548585014902a61078941049a0192052c0711d1e067c74840a18b120072039c071049600dc64d8a99018607ac2a38b8e8023201c003c24b0022078c003805f811e006a01dc0a90076004402f824b03c6001c0528589051e023c0508037193601cc4cd8caa814300ec008805f0496078c00380a50b12028404780d5031502a6008805f0496078c003808f01b10296125801103c6001c0478c9c80bb008404440078022029402e8006814b092c00881e3002630ac052805f014f021c62040a58b120042051c01300690286007803480bf004402f8027186a02760478c8880bf017c008802703b502661c3809a812b084410a82848123009c67f405f8022092c0254011803a004401dc03b172e017c030801d03d634c202fcc710496078c0108033180d00ee04a800b0076025400b8c77012202542c780171a8e017c60540958132025463a4099805e301a048c091004e01f460240918122026400b801b18ed02662e6812f012b0b2c1338c5c81231734017803b001604bc4288bf4811f0084019408d804e0592026c04d1951022e1518f7e8113004c00340599a962eec7138e2d00b23872001c0030235021e001808a810b000c0a240838006037a040c003033901f600180a880df000c05a406b8006183a031c0030d65017e001856880b7000c354405380061062028c0030ec1013e0018188809b000c347404580063f42020c003094900fe00189b28077000c7604035800626b2019c0030ce900be001814a800f000c00340118a1e008a002cec7000700142ca802f0022000c087803300323902019c035000600440878005005e38ec008810f0006011401d80af0ab500be0088445000a005401a8579000630d2002c005003900ae0668546800b001401d804500562d24001802f002e004422284af1b12369a015c045000a000c015802f002e013c6d1402f800a00ac0178033007e01c40298be1008a00ec002803f00a600cc017802b0b1a15f201fc033002e08e2019c02f000a011401d80171692019c01981bd06dd00ce00b8005007601145a48067005e00442c68ba50cfe0222002c005008a00ec14580ec805f031c0204005818e005c0cc80030056139c00281b90082340a002c0170006331c2c682988007000c00e807d0009000e03e80110076125c015810f000600bc01f8033009a39544ee8cf4809b00ec0088497035500fe008810f178e035c2358b86805f00442228015008a043c01740038022111400a8045021e000c017c617038e164c131805b1c95000e0358783007e004401d8a5d08ba00bc24b844d072600ac08781a7009a06cc5df8011088a0054001873d0b2600ec00884970eb61d9439c810907720e4c022810f088a036c06384bb00a20a2415c833d04a6280432e8cfc80a300ec0088497008a043c1dc8109139a) (ReplayFast.packedGroup 4 0x52004c0090046005c63a815d0aee318a004c02f1869001e02e80148007066c0324001806a001c000801f00060db40154003800600d40038001004a09d400c4003806a00042c98007010605ac01780310042163c001801f0011001e00080070b2601a2003c027000e30ac01380010052163c019800d05522a14020802d04de0092006c0270052004400080290b1e00cc013802d0536003400cc001111a0092006c0010052009c2c78033005a0a6c1438367001a00640928311141900b60008a7d00821f4401282f1077a00b2006c0010052163c0198027003200fc5208013001a297c5738037004a0db403f829b05c60824016403789160104144857280671624014c001030e3064013c001030e00640138703003a014402340278002061c00e80071c9603bc76d8001005200bc00c80270b1e023c03780b3029e13ac7248e4d1c8e33c404f8182800f001c04380330b1200d603480008067001c02780628063011c1d38000800f00040c38001004e001c03b858f0d9a007c7328bc919fe1ff40338047016603bc0288d5b0da238d4570823080130bac018800904220254015c29b00a500260138093013602b429c863a80070004001801f0b1e164c01387c7084e002402d8207015616241088097081a1044015402d8032000401684251419)) (q (ReplayFast.packedGroup 2 0x31da006c011001604bc03080078002001c00d400b803e006c00f8019001e1624000808f00162d7c6208c3f001a2fea007c01f001e006200fc061003301d4008c0010079003623481a4801300040068015003a0004004800d002a367c5e481cd036e1a4467f400d986a005c04e801c80130024000801d0016) (q (ReplayFast.packedGroup 1 0x4ac00380050002057436186b5008a0b2c12981810005001e0118001803a001c0008014800f05fc002c00d001215b4006800b002e00240038013000a) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29336 : (runProg 6 (evenMask 217) (s29336,get4 s29336 0) p29336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h57 h74 h77 h85 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29336 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z5778,Z1138,Z1138⟩,⟨(R Z2002 u7 7),(R Z6918 u6 6),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2962,Z7614,Z2962,Z2962⟩⟩,⟨⟨(R Z296 u69 69),Z4935,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1356 u74 74),(R Z6114 u7 7),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2184 u74 74),(R Z7128 u7 7),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u118 Z3189 118),(R (R Z7801 u37 37) u101 101),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z560,Z5172,Z560,Z560⟩,⟨(R u32 Z1532 32),Z6494,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2340 77),(R Z7258 u74 74),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3439⟩,⟨⟨Z894,Z5414,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6748 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7492,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5857,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z6982 u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7699,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z375 u6 6) u7 7),Z5012,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,⟨Z1394,(R Z6182 u74 74),Z1394,Z1394⟩,⟨Z2218,(R Z7152 u7 7),Z2218,Z2218⟩,⟨Z3260,Z7828,Z3260,Z3260⟩⟩,⟨⟨(R Z613 u74 74),Z5206,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1574 32),Z6564,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),(R Z7279 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3500⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5549,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1798,(R (R Z6798 u37 37) u101 101),Z1798,Z1798⟩,⟨Z2648,Z7532,Z2648,Z2648⟩,Z3765⟩⟩,⟨⟨⟨Z174,Z4822,Z174,Z174⟩,⟨(R u96 Z1242 96),Z5966,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z7010 u6 6) u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3080,Z7740,Z3080,Z3080⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5056,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u32 Z1414 32),Z6252,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,(R Z7187 u74 74),Z2242,Z2242⟩,Z3326⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5337,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1607 96),(R (R Z6625 u37 37) u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z7323,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3578⟩,⟨⟨Z1014,Z5642,Z1014,Z1014⟩,⟨Z1844,Z6841,Z1844,Z1844⟩,⟨(R u118 Z2780 118),Z7556,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3830⟩⟩,⟨⟨⟨Z190,Z4887,Z190,Z190⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6034 u6 6) u74 74),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2140,(R (R Z7043 u7 7) u74 74),Z2140,Z2140⟩,⟨(R Z3130 u57 57),(R (R Z7769 u37 37) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z522,Z5113,Z522,Z522⟩,⟨(R u96 Z1458 96),Z6396,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R Z7223 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3397⟩,⟨⟨(R u77 Z762 77),Z5380,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1646 96),(R Z6724 u6 6),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z7370 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3644⟩,⟨⟨Z1040,Z5702,Z1040,Z1040⟩,⟨Z1869,Z6873,Z1869,Z1869⟩,⟨(R u115 Z2830 115),Z7595,(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u85 85),Z5788,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2022,(R Z6925 u6 6),Z2022,Z2022⟩,⟨Z2988,Z7620,Z2988,Z2988⟩⟩,⟨⟨Z331,Z4948,Z331,Z331⟩,⟨Z1360,(R Z6132 u7 7),Z1360,Z1360⟩,⟨(R Z2188 u74 74),(R (R (R Z7137 u7 7) u37 37) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3207,(R (R Z7806 u37 37) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z564,Z5179,Z564,Z564⟩,⟨(R u96 Z1546 96),(R (R Z6503 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R Z7264 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3456⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5458,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1756,(R Z6755 u74 74),Z1756,Z1756⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7499,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4766,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1210 32),Z5862,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R Z6988 u6 6),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,(R (R Z7708 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z380,Z5017,Z380,Z380⟩,⟨Z1400,(R Z6196 u74 74),Z1400,Z1400⟩,⟨Z2226,(R Z7161 u7 7),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7839,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z645 77),Z5246,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1579 32),(R (R Z6572 u37 37) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z7290 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3510⟩,⟨⟨(R u115 Z969 115),Z5568,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1818,Z6805,Z1818,Z1818⟩,⟨(R u115 Z2660 115),(R (R Z7539 u37 37) u101 101),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3773⟩⟩,⟨⟨⟨Z178,Z4847,Z178,Z178⟩,⟨Z1250,Z5988,Z1250,Z1250⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7015 u6 6) u37 37) u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3099,(R (R Z7745 u37 37) u101 101),Z3099,Z3099⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5067,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1426 32),Z6270,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z7207 u37 37) u74 74) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3335⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5353,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u32 Z1630 32),Z6640,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2435 112),Z7330,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3614⟩,⟨⟨Z1019,Z5658,Z1019,Z1019⟩,⟨Z1848,(R (R Z6848 u37 37) u101 101),Z1848,Z1848⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7578,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3847⟩⟩,⟨⟨⟨Z284,Z4900,Z284,Z284⟩,⟨Z1316,(R Z6048 u6 6),Z1316,Z1316⟩,⟨Z2145,(R (R Z7050 u7 7) u74 74),Z2145,Z2145⟩,⟨Z3147,(R (R Z7774 u37 37) u101 101),Z3147,Z3147⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5131,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1489 u13 13),Z6410,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2292,(R (R (R Z7240 u37 37) u74 74) u101 101),Z2292,Z2292⟩,Z3418⟩,⟨⟨Z769,Z5393,Z769,Z769⟩,⟨(R u96 Z1650 96),(R Z6732 u7 7),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R (R Z7375 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3651⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5707,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨(R (R (R Z1948 u6 6) u37 37) u54 54),(R (R Z6891 u6 6) u7 7),(R (R (R Z1948 u6 6) u37 37) u54 54),(R (R (R Z1948 u6 6) u37 37) u54 54)⟩,⟨Z2865,Z7599,Z2865,Z2865⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,Z5833,Z1180,Z1180⟩,⟨(R Z2026 u101 101),(R Z6955 u6 6),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7632,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z335,Z4975,Z335,Z335⟩,⟨Z1377,(R (R (R Z6140 u7 7) u37 37) u101 101),Z1377,Z1377⟩,⟨Z2200,(R Z7143 u7 7),Z2200,Z2200⟩,⟨Z3235,(R (R Z7814 u37 37) u101 101),Z3235,Z3235⟩⟩,⟨⟨Z569,Z5192,Z569,Z569⟩,⟨(R u96 Z1556 96),Z6524,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3465⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5520,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6765,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7520,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4789,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5871,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R Z6997 u6 6),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,Z7712,Z3044,Z3044⟩⟩,⟨⟨Z386,Z5038,Z386,Z386⟩,⟨Z1405,(R Z6210 u74 74),Z1405,Z1405⟩,⟨Z2230,(R Z7178 u74 74),Z2230,Z2230⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 Z651 77),Z5308,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1599 96),(R (R Z6602 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R Z7312 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3525⟩,⟨⟨(R Z983 u81 81),Z5576,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1822,(R (R Z6810 u37 37) u101 101),Z1822,Z1822⟩,⟨Z2673,(R (R Z7544 u37 37) u101 101),Z2673,Z2673⟩,Z3799⟩⟩,⟨⟨⟨Z182,Z4862,Z182,Z182⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z5997 u37 37) u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R Z7020 u6 6),Z2113,Z2113⟩,⟨Z3104,Z7752,Z3104,Z3104⟩⟩,⟨⟨Z475,Z5078,Z475,Z475⟩,⟨(R u96 Z1440 96),Z6288,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z7212 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3351⟩,⟨⟨(R u77 Z707 77),Z5360,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1636 32),Z6668,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2457 48),(R (R Z7354 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩,⟨⟨Z1028,Z5669,Z1028,Z1028⟩,⟨Z1858,(R (R Z6857 u37 37) u101 101),Z1858,Z1858⟩,⟨Z2796,Z7582,Z2796,Z2796⟩,Z3854⟩⟩,⟨⟨⟨Z288,Z4909,Z288,Z288⟩,⟨Z1337,(R (R (R Z6070 u6 6) u37 37) u101 101),Z1337,Z1337⟩,⟨Z2164,(R (R (R Z7060 u7 7) u37 37) u101 101),Z2164,Z2164⟩,⟨(R (R Z3157 u117 117) u121 121),Z7781,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z545,Z5137,Z545,Z545⟩,⟨(R u77 Z1504 77),(R (R Z6419 u37 37) u101 101),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R Z2318 u13 13),(R (R (R Z7249 u37 37) u74 74) u101 101),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5399,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),(R Z6738 u7 7),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z7380,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3656⟩,⟨⟨(R u21 (R u5 Z1058 5) 21),Z5752,(R u21 (R u5 Z1058 5) 21),(R u21 (R u5 Z1058 5) 21)⟩,⟨(R u118 Z1967 118),(R (R Z6895 u6 6) u7 7),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2870 118),Z7604,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4747,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),Z5848,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,(R (R (R Z6963 u6 6) u37 37) u101 101),Z2030,Z2030⟩,⟨Z3006,Z7694,Z3006,Z3006⟩⟩,⟨⟨(R Z350 u69 69),Z4998,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1385,(R Z6170 u74 74),Z1385,Z1385⟩,⟨Z2205,(R (R (R Z7148 u7 7) u37 37) u101 101),Z2205,Z2205⟩,⟨Z3251,Z7819,Z3251,Z3251⟩⟩,⟨⟨Z599,Z5200,Z599,Z599⟩,⟨(R u96 Z1560 96),(R (R Z6538 u37 37) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z7274 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3493⟩,⟨⟨Z936,Z5531,Z936,Z936⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6775,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2628,Z7525,Z2628,Z2628⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4797,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),(R Z5958 u7 7),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R Z7006 u6 6),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3074,Z7735,Z3074,Z3074⟩⟩,⟨⟨Z400,Z5049,Z400,Z400⟩,⟨Z1409,Z6238,Z1409,Z1409⟩,⟨Z2238,(R Z7182 u74 74),Z2238,Z2238⟩,Z3318⟩,⟨⟨(R u77 Z663 77),Z5328,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1603 96),(R (R Z6616 u37 37) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z7317,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3559⟩,⟨⟨Z993,Z5585,Z993,Z993⟩,⟨Z1828,Z6830,Z1828,Z1828⟩,⟨(R u49 (R u21 Z2699 21) 49),Z7549,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3826⟩⟩,⟨⟨⟨Z186,Z4876,Z186,Z186⟩,⟨Z1286,Z6004,Z1286,Z1286⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7026 u6 6),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3113,Z7758,Z3113,Z3113⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5086,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),(R (R Z6372 u37 37) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z7218 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3392⟩,⟨⟨(R Z747 u13 13),Z5374,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1642 32),(R (R Z6713 u6 6) u7 7),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2463 48),Z7360,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3637⟩,⟨⟨Z1036,Z5689,Z1036,Z1036⟩,⟨Z1865,(R (R Z6862 u37 37) u101 101),Z1865,Z1865⟩,⟨(R Z2813 u51 51),(R (R Z7589 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3858⟩⟩,⟨⟨⟨Z292,Z4917,Z292,Z292⟩,⟨Z1348,(R (R Z6102 u7 7) u74 74),Z1348,Z1348⟩,⟨Z2170,(R Z7101 u7 7),Z2170,Z2170⟩,⟨(R Z3179 u54 54),Z7796,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z556,Z5153,Z556,Z556⟩,⟨(R Z1514 u85 85),Z6436,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u77 Z2331 77),(R Z7254 u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5405,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6742 u7 7),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z7392,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3680⟩,⟨⟨(R u21 Z1100 21),Z5770,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1972 u101 101),(R (R Z6908 u6 6) u74 74),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2891,(R (R Z7609 u37 37) u101 101),Z2891,Z2891⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1139 118),Z5784,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2010,(R Z6921 u6 6),Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),Z7615,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4940,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1357 u74 74),(R Z6120 u7 7),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2185 u74 74),(R (R (R Z7129 u7 7) u37 37) u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3191,(R (R Z7802 u37 37) u101 101),Z3191,Z3191⟩⟩,⟨⟨Z561,Z5173,Z561,Z561⟩,⟨(R u32 Z1533 32),Z6495,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2342 u101 101),(R Z7259 u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3451⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5416,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6750 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z7493 u37 37) u101 101),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1203 32),Z5858,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),(R Z6983 u6 6),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7704,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z5013,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨Z1397,(R Z6184 u74 74),Z1397,Z1397⟩,⟨Z2219,(R Z7154 u7 7),Z2219,Z2219⟩,⟨Z3261,Z7830,Z3261,Z3261⟩⟩,⟨⟨(R Z614 u74 74),Z5207,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1575 32),(R (R Z6569 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z7280 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3503⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5550,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u115 Z1799 115),Z6799,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7533,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3767⟩⟩,⟨⟨⟨Z175,Z4824,Z175,Z175⟩,⟨(R u96 Z1244 96),Z5968,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,(R (R (R Z7012 u6 6) u37 37) u101 101),Z2079,Z2079⟩,⟨Z3092,(R (R Z7741 u37 37) u101 101),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z5061,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1418 32),Z6254,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),(R Z7202 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3328⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5338,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1608 96),(R (R Z6627 u37 37) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),(R (R Z7324 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3579⟩,⟨⟨Z1016,Z5649,Z1016,Z1016⟩,⟨Z1845,Z6842,Z1845,Z1845⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7562,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3831⟩⟩,⟨⟨⟨Z191,Z4890,Z191,Z191⟩,⟨Z1307,(R (R Z6036 u6 6) u74 74),Z1307,Z1307⟩,⟨Z2141,(R (R Z7044 u7 7) u74 74),Z2141,Z2141⟩,⟨(R Z3131 u57 57),(R (R Z7770 u37 37) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z531,Z5117,Z531,Z531⟩,⟨Z1463,Z6398,Z1463,Z1463⟩,⟨(R u112 Z2285 112),(R Z7224 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3399⟩,⟨⟨(R u77 Z764 77),Z5381,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1647 96),(R Z6725 u6 6),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R (R Z7371 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3645⟩,⟨⟨Z1041,Z5703,Z1041,Z1041⟩,⟨Z1870,Z6883,Z1870,Z1870⟩,⟨(R Z2837 u117 117),Z7596,(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5816,Z1148,Z1148⟩,⟨Z2023,(R Z6928 u6 6),Z2023,Z2023⟩,⟨Z2991,Z7621,Z2991,Z2991⟩⟩,⟨⟨Z332,Z4950,Z332,Z332⟩,⟨Z1374,(R (R (R Z6137 u7 7) u37 37) u101 101),Z1374,Z1374⟩,⟨Z2189,(R Z7138 u7 7),Z2189,Z2189⟩,⟨Z3211,(R (R Z7807 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z565,Z5182,Z565,Z565⟩,⟨(R u96 Z1547 96),(R (R Z6504 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460⟩,⟨⟨Z920,Z5488,Z920,Z920⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7512,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4768,Z139,Z139⟩,⟨(R u32 Z1215 32),Z5865,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R (R (R Z6993 u6 6) u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,(R (R Z7709 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z382,Z5019,Z382,Z382⟩,⟨Z1401,(R Z6200 u74 74),Z1401,Z1401⟩,⟨Z2227,(R Z7162 u7 7),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7842,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z647 77),Z5273,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1580 32),Z6580,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z7291 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3515⟩,⟨⟨(R u115 Z972 115),Z5570,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1819,Z6807,Z1819,Z1819⟩,⟨(R u115 Z2662 115),(R (R Z7540 u37 37) u101 101),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3774⟩⟩,⟨⟨⟨Z179,Z4848,Z179,Z179⟩,⟨Z1254,Z5990,Z1254,Z1254⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7016 u6 6),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3100,(R (R Z7746 u37 37) u101 101),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z452 65),Z5069,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1430 32),Z6272,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z7208 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3337⟩,⟨⟨(R Z697 u6 6),Z5356,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1631 32),Z6644,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2436 112),(R (R Z7345 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3615⟩,⟨⟨Z1021,Z5661,Z1021,Z1021⟩,⟨Z1854,Z6849,Z1854,Z1854⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7579,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3848⟩⟩,⟨⟨⟨Z285,Z4902,Z285,Z285⟩,⟨Z1317,(R Z6050 u6 6),Z1317,Z1317⟩,⟨Z2146,(R (R Z7051 u7 7) u74 74),Z2146,Z2146⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7775 u37 37) u101 101),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5132,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u77 Z1498 77),Z6412,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2295,(R Z7241 u74 74),Z2295,Z2295⟩,Z3420⟩,⟨⟨Z770,Z5395,Z770,Z770⟩,⟨(R u96 Z1651 96),(R Z6734 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R (R Z7376 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3652⟩,⟨⟨(R u21 Z1051 21),Z5713,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u118 Z1962 118),(R (R Z6892 u6 6) u7 7),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2866 u54 54),Z7601,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4743,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z5834,Z1184,Z1184⟩,⟨(R Z2027 u101 101),(R Z6960 u6 6),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7688,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4977,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1379,(R Z6148 u7 7),Z1379,Z1379⟩,⟨Z2202,(R Z7144 u7 7),Z2202,Z2202⟩,⟨Z3236,(R (R Z7815 u37 37) u101 101),Z3236,Z3236⟩⟩,⟨⟨Z588,Z5194,Z588,Z588⟩,⟨(R u96 Z1557 96),Z6528,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3467⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5521,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1765,Z6766,Z1765,Z1765⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7522,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4791,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5872,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z6998 u6 6),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3048 u121 121),Z7721,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z389,Z5043,Z389,Z389⟩,⟨Z1406,(R Z6212 u74 74),Z1406,Z1406⟩,⟨Z2231,(R Z7179 u74 74),Z2231,Z2231⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 Z654 77),Z5309,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1600 96),(R (R Z6604 u37 37) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z7313,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3553⟩,⟨⟨Z989,Z5580,Z989,Z989⟩,⟨Z1824,Z6812,Z1824,Z1824⟩,⟨(R Z2680 u114 114),(R (R Z7545 u37 37) u101 101),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3800⟩⟩,⟨⟨⟨Z183,Z4864,Z183,Z183⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z5998 u37 37) u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2116,(R Z7021 u6 6),Z2116,Z2116⟩,⟨Z3105,Z7753,Z3105,Z3105⟩⟩,⟨⟨Z478,Z5080,Z478,Z478⟩,⟨(R u96 Z1444 96),Z6352,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z7213 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3352⟩,⟨⟨(R Z723 u74 74),Z5361,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1638 32),Z6692,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2458 48),Z7355,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3620⟩,⟨⟨Z1029,Z5671,Z1029,Z1029⟩,⟨Z1859,(R (R Z6859 u37 37) u101 101),Z1859,Z1859⟩,⟨Z2797,Z7585,Z2797,Z2797⟩,Z3855⟩⟩,⟨⟨⟨Z289,Z4911,Z289,Z289⟩,⟨Z1338,(R Z6076 u6 6),Z1338,Z1338⟩,⟨Z2165,(R Z7066 u7 7),Z2165,Z2165⟩,⟨Z3158,Z7785,Z3158,Z3158⟩⟩,⟨⟨Z548,Z5149,Z548,Z548⟩,⟨Z1505,(R (R Z6420 u37 37) u101 101),Z1505,Z1505⟩,⟨(R (R Z2319 u13 13) u37 37),(R Z7250 u74 74),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3428⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5401,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),(R Z6739 u7 7),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z7381,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3658⟩,⟨⟨(R u21 (R u5 Z1062 5) 21),Z5764,(R u21 (R u5 Z1062 5) 21),(R u21 (R u5 Z1062 5) 21)⟩,⟨Z1968,(R (R Z6899 u6 6) u7 7),Z1968,Z1968⟩,⟨(R u118 Z2878 118),(R (R Z7605 u37 37) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),Z5849,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6965 u6 6),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,Z7695,Z3009,Z3009⟩⟩,⟨⟨(R Z352 u69 69),Z5000,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1388,(R Z6172 u74 74),Z1388,Z1388⟩,⟨Z2208,(R (R (R Z7149 u7 7) u37 37) u101 101),Z2208,Z2208⟩,⟨Z3252,Z7820,Z3252,Z3252⟩⟩,⟨⟨Z600,Z5201,Z600,Z600⟩,⟨(R u96 Z1561 96),(R (R Z6539 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R Z7275 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3495⟩,⟨⟨Z941,Z5541,Z941,Z941⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6777,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z7528,Z2645,Z2645⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4798,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z5960 u7 7),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z7007 u6 6),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3075,Z7737,Z3075,Z3075⟩⟩,⟨⟨Z403,Z5052,Z403,Z403⟩,⟨Z1410,Z6242,Z1410,Z1410⟩,⟨Z2239,(R Z7184 u74 74),Z2239,Z2239⟩,Z3320⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5330,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1604 96),(R (R Z6621 u37 37) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z7318,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3560⟩,⟨⟨Z995,Z5586,Z995,Z995⟩,⟨Z1834,(R (R Z6831 u37 37) u101 101),Z1834,Z1834⟩,⟨(R u118 Z2774 118),Z7550,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3827⟩⟩,⟨⟨⟨Z187,Z4881,Z187,Z187⟩,⟨(R (R Z1302 u81 81) u121 121),Z6008,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7036 u6 6),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3115,Z7766,Z3115,Z3115⟩⟩,⟨⟨Z512,Z5087,Z512,Z512⟩,⟨(R u96 Z1451 96),Z6380,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7219 u37 37) u74 74) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3393⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5375,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1643 96),(R (R Z6714 u6 6) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),(R (R Z7362 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3639⟩,⟨⟨Z1037,Z5691,Z1037,Z1037⟩,⟨Z1866,Z6863,Z1866,Z1866⟩,⟨(R u115 Z2818 115),Z7590,(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z4920,Z293,Z293⟩,⟨Z1351,(R (R Z6104 u7 7) u74 74),Z1351,Z1351⟩,⟨Z2176,(R Z7119 u7 7),Z2176,Z2176⟩,⟨Z3181,(R (R Z7797 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z557,Z5155,Z557,Z557⟩,⟨(R u32 Z1522 32),Z6440,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,(R Z7255 u74 74),Z2333,Z2333⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5406,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,(R Z6744 u7 7),Z1712,Z1712⟩,⟨(R u112 Z2484 112),Z7393,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3688⟩,⟨⟨Z1133,Z5772,Z1133,Z1133⟩,⟨Z1977,(R (R (R (R Z6909 u6 6) u37 37) u74 74) u101 101),Z1977,Z1977⟩,⟨Z2946,(R (R Z7610 u37 37) u101 101),Z2946,Z2946⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u118 Z1140 118),Z5785,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2013,(R Z6923 u6 6),Z2013,Z2013⟩,⟨(R (R Z2970 u50 50) u57 57),Z7616,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4942,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1358 u74 74),(R Z6126 u7 7),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2186 u74 74),(R Z7131 u7 7),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u118 Z3192 118),(R (R Z7804 u37 37) u101 101),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z562,Z5174,Z562,Z562⟩,⟨(R u32 Z1534 32),(R (R Z6501 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R Z7262 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5417,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1749,(R Z6751 u74 74),Z1749,Z1749⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7494,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1206 32),Z5859,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z6984 u6 6) u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7705 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z378 u7 7),Z5014,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1398,(R Z6192 u74 74),Z1398,Z1398⟩,⟨Z2223,(R Z7156 u7 7),Z2223,Z2223⟩,⟨Z3262,Z7831,Z3262,Z3262⟩⟩,⟨⟨Z616,Z5221,Z616,Z616⟩,⟨(R u32 Z1577 32),(R (R Z6570 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R Z7281 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3505⟩,⟨⟨Z967,Z5564,Z967,Z967⟩,⟨(R u115 Z1808 115),Z6802,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7537,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3769⟩⟩,⟨⟨⟨Z176,Z4837,Z176,Z176⟩,⟨(R u96 Z1245 96),Z5974,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R (R (R Z7013 u6 6) u37 37) u101 101),Z2083,Z2083⟩,⟨Z3093,(R (R Z7742 u37 37) u101 101),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),Z5063,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1419 32),Z6260,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R Z7205 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3331⟩,⟨⟨Z671,Z5339,Z671,Z671⟩,⟨(R u32 Z1627 32),(R (R Z6628 u37 37) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),Z7325,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3589⟩,⟨⟨Z1017,Z5651,Z1017,Z1017⟩,⟨Z1846,Z6844,Z1846,Z1846⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7563,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3832⟩⟩,⟨⟨⟨Z192,Z4892,Z192,Z192⟩,⟨Z1313,(R Z6038 u6 6),Z1313,Z1313⟩,⟨Z2143,(R (R (R (R Z7045 u7 7) u37 37) u74 74) u101 101),Z2143,Z2143⟩,⟨Z3135,(R (R Z7772 u37 37) u101 101),Z3135,Z3135⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5126,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1466,Z6400,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z7225 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3412⟩,⟨⟨(R u77 Z765 77),Z5390,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1648 96),(R Z6730 u6 6),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R (R Z7373 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3647⟩,⟨⟨(R u21 Z1044 21),Z5704,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1924,(R (R (R Z6884 u6 6) u7 7) u74 74),Z1924,Z1924⟩,⟨Z2840,(R (R Z7597 u37 37) u101 101),Z2840,Z2840⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z5825,Z1155,Z1155⟩,⟨(R Z2024 u101 101),(R Z6949 u6 6),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7622,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z333,Z4956,Z333,Z333⟩,⟨Z1375,(R (R (R Z6138 u7 7) u37 37) u101 101),Z1375,Z1375⟩,⟨Z2191,(R Z7139 u7 7),Z2191,Z2191⟩,⟨Z3222,(R (R Z7812 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z567,Z5188,Z567,Z567⟩,⟨(R u96 Z1548 96),Z6512,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3462⟩,⟨⟨Z923,Z5505,Z923,Z923⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6758 u74 74),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z7514 u37 37) u101 101),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4774,Z141,Z141⟩,⟨(R u32 Z1216 32),Z5868,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R Z6994 u6 6),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z3042 115),(R (R Z7710 u37 37) u101 101),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z383,Z5020,Z383,Z383⟩,⟨Z1402,(R (R (R Z6202 u37 37) u74 74) u101 101),Z1402,Z1402⟩,⟨Z2228,(R Z7174 u74 74),Z2228,Z2228⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z648 77),Z5297,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1581 32),Z6588,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z7309,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3519⟩,⟨⟨Z979,Z5574,Z979,Z979⟩,⟨Z1820,Z6808,Z1820,Z1820⟩,⟨(R u115 Z2663 115),(R (R Z7542 u37 37) u101 101),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3793⟩⟩,⟨⟨⟨Z180,Z4860,Z180,Z180⟩,⟨Z1255,Z5992,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7018 u6 6),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3101,(R (R Z7747 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨Z471,Z5072,Z471,Z471⟩,⟨(R u32 Z1431 32),Z6280,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z7209 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3339⟩,⟨⟨(R u77 Z705 77),Z5357,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1632 32),Z6660,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),Z7347,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3616⟩,⟨⟨Z1025,Z5666,Z1025,Z1025⟩,⟨Z1856,Z6855,Z1856,Z1856⟩,⟨Z2787,(R (R Z7580 u37 37) u101 101),Z2787,Z2787⟩,Z3849⟩⟩,⟨⟨⟨Z286,Z4903,Z286,Z286⟩,⟨Z1327,(R Z6062 u6 6),Z1327,Z1327⟩,⟨Z2156,(R Z7058 u7 7),Z2156,Z2156⟩,⟨(R (R Z3153 u117 117) u121 121),Z7776,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z541,Z5134,Z541,Z541⟩,⟨Z1499,(R (R Z6417 u37 37) u101 101),Z1499,Z1499⟩,⟨Z2301,(R Z7246 u74 74),Z2301,Z2301⟩,Z3424⟩,⟨⟨Z775,Z5396,Z775,Z775⟩,⟨(R u96 Z1652 96),(R Z6735 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z7377,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3653⟩,⟨⟨(R u21 (R u5 Z1052 5) 21),Z5732,(R u21 (R u5 Z1052 5) 21),(R u21 (R u5 Z1052 5) 21)⟩,⟨Z1963,(R (R (R (R Z6893 u6 6) u7 7) u37 37) u101 101),Z1963,Z1963⟩,⟨(R u118 Z2867 118),Z7602,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4744,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1191,Z5837,Z1191,Z1191⟩,⟨Z2028,(R Z6961 u6 6),Z2028,Z2028⟩,⟨Z2999,(R (R Z7689 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u69 69),Z4981,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1380,(R Z6156 u7 7),Z1380,Z1380⟩,⟨Z2203,(R (R (R Z7145 u7 7) u37 37) u101 101),Z2203,Z2203⟩,⟨Z3248,(R (R Z7816 u37 37) u101 101),Z3248,Z3248⟩⟩,⟨⟨Z590,Z5196,Z590,Z590⟩,⟨(R u96 Z1558 96),Z6536,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5526,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1770,Z6768,Z1770,Z1770⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R Z7523 u37 37) u101 101),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3759⟩⟩,⟨⟨⟨Z161,Z4792,Z161,Z161⟩,⟨(R u96 Z1229 96),(R Z5954 u6 6),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R (R (R Z7001 u6 6) u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,(R (R Z7733 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z391,Z5045,Z391,Z391⟩,⟨Z1407,(R Z6224 u74 74),Z1407,Z1407⟩,⟨Z2236,(R (R (R Z7180 u37 37) u74 74) u101 101),Z2236,Z2236⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 Z657 77),Z5311,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1601 96),(R (R Z6606 u37 37) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z7314,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3555⟩,⟨⟨Z990,Z5582,Z990,Z990⟩,⟨Z1825,Z6815,Z1825,Z1825⟩,⟨(R u49 Z2692 49),Z7546,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3821⟩⟩,⟨⟨⟨Z184,Z4866,Z184,Z184⟩,⟨Z1281,(R (R Z5999 u37 37) u101 101),Z1281,Z1281⟩,⟨(R Z2131 u97 97),(R Z7023 u6 6),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3107,Z7756,Z3107,Z3107⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5081,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z6362,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z7216 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3357⟩,⟨⟨Z724,Z5362,Z724,Z724⟩,⟨(R u32 Z1639 32),Z6696,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2460 48),Z7358,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3632⟩,⟨⟨Z1030,Z5683,Z1030,Z1030⟩,⟨Z1860,(R (R Z6860 u37 37) u101 101),Z1860,Z1860⟩,⟨Z2803,Z7586,Z2803,Z2803⟩,Z3856⟩⟩,⟨⟨⟨Z290,Z4914,Z290,Z290⟩,⟨Z1340,(R Z6080 u6 6),Z1340,Z1340⟩,⟨Z2167,(R (R (R Z7087 u7 7) u37 37) u101 101),Z2167,Z2167⟩,⟨Z3165,Z7786,Z3165,Z3165⟩⟩,⟨⟨Z550,Z5150,Z550,Z550⟩,⟨(R u77 Z1508 77),Z6426,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2327,(R Z7251 u74 74),Z2327,Z2327⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5402,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),(R (R (R Z6740 u7 7) u37 37) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z7384,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3660⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5766,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u118 Z1969 118),(R (R Z6901 u6 6) u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2879 118),(R (R Z7606 u37 37) u101 101),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4752,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u85 85),Z5851,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6968 u6 6),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,(R (R Z7697 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z353,Z5001,Z353,Z353⟩,⟨Z1389,(R Z6178 u74 74),Z1389,Z1389⟩,⟨Z2209,(R (R (R Z7150 u7 7) u37 37) u101 101),Z2209,Z2209⟩,⟨Z3253,Z7821,Z3253,Z3253⟩⟩,⟨⟨Z601,Z5202,Z601,Z601⟩,⟨Z1572,Z6548,Z1572,Z1572⟩,⟨(R u112 Z2386 112),(R Z7276 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3496⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5543,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6778,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,Z7529,Z2646,Z2646⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4812,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R Z5962 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z7008 u6 6),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3077,Z7738,Z3077,Z3077⟩⟩,⟨⟨Z404,Z5053,Z404,Z404⟩,⟨Z1411,Z6244,Z1411,Z1411⟩,⟨Z2240,(R Z7185 u74 74),Z2240,Z2240⟩,Z3322⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5333,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1605 96),(R (R Z6623 u37 37) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z7319,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3561⟩,⟨⟨Z999,Z5597,Z999,Z999⟩,⟨Z1840,Z6837,Z1840,Z1840⟩,⟨(R u118 Z2775 118),Z7551,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3828⟩⟩,⟨⟨⟨Z188,Z4883,Z188,Z188⟩,⟨(R (R Z1304 u81 81) u121 121),Z6020,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2136,(R (R Z7037 u7 7) u74 74),Z2136,Z2136⟩,⟨Z3121,Z7767,Z3121,Z3121⟩⟩,⟨⟨Z518,Z5108,Z518,Z518⟩,⟨(R u96 Z1452 96),Z6388,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z7220 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3394⟩,⟨⟨(R Z749 u7 7),Z5376,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1644 96),(R Z6721 u6 6),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),Z7363,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3641⟩,⟨⟨Z1038,Z5692,Z1038,Z1038⟩,⟨Z1867,Z6870,Z1867,Z1867⟩,⟨(R u115 Z2819 115),Z7591,(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3860⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4921,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1354 u74 74),(R Z6106 u7 7),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2179,(R (R (R Z7120 u7 7) u37 37) u101 101),Z2179,Z2179⟩,⟨(R Z3182 u54 54),(R (R Z7799 u37 37) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z558,Z5165,Z558,Z558⟩,⟨(R u32 Z1523 32),Z6444,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2334 77),(R Z7256 u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5407,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6746 u7 7),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2485 112),Z7394,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3697⟩,⟨⟨(R u118 Z1134 118),Z5775,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1994,(R (R Z6911 u6 6) u74 74),Z1994,Z1994⟩,⟨Z2958,(R (R Z7611 u37 37) u101 101),Z2958,Z2958⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3885,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u118 Z1141 118),Z5787,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2021,(R (R (R Z6924 u6 6) u37 37) u101 101),Z2021,Z2021⟩,⟨(R (R Z2971 u50 50) u57 57),Z7617,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z299,Z4946,Z299,Z299⟩,⟨(R Z1359 u74 74),(R Z6130 u7 7),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2187 u74 74),(R Z7135 u7 7),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u118 Z3193 118),(R (R Z7805 u37 37) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z563,Z5177,Z563,Z563⟩,⟨(R u32 Z1535 32),(R (R Z6502 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R Z7263 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3455⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5430,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1753,(R Z6754 u74 74),Z1753,Z1753⟩,⟨(R u115 (R u113 Z2604 113) 115),Z7497,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1209 32),Z5861,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R Z6985 u6 6),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u115 Z3030 115),(R (R Z7706 u37 37) u101 101),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R Z379 u6 6),Z5015,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1399,(R Z6194 u74 74),Z1399,Z1399⟩,⟨Z2225,(R Z7159 u7 7),Z2225,Z2225⟩,⟨Z3264,Z7838,Z3264,Z3264⟩⟩,⟨⟨(R Z617 u74 74),Z5234,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),(R (R Z6571 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,(R Z7282 u74 74),Z2401,Z2401⟩,Z3506⟩,⟨⟨Z968,Z5566,Z968,Z968⟩,⟨(R Z1813 u97 97),Z6804,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u115 Z2659 115),Z7538,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3771⟩⟩,⟨⟨⟨Z177,Z4839,Z177,Z177⟩,⟨(R u96 Z1247 96),Z5980,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,(R (R (R Z7014 u6 6) u37 37) u101 101),Z2084,Z2084⟩,⟨Z3094,(R (R Z7744 u37 37) u101 101),Z3094,Z3094⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5066,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u32 Z1420 32),(R (R Z6264 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),(R Z7206 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3333⟩,⟨⟨(R Z694 u13 13),Z5342,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1628 32),Z6632,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z7328,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3613⟩,⟨⟨Z1018,Z5652,Z1018,Z1018⟩,⟨Z1847,Z6845,Z1847,Z1847⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7566,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3842⟩⟩,⟨⟨⟨Z193,Z4899,Z193,Z193⟩,⟨Z1315,(R Z6046 u6 6),Z1315,Z1315⟩,⟨Z2144,(R (R Z7049 u7 7) u74 74),Z2144,Z2144⟩,⟨Z3141,(R (R Z7773 u37 37) u101 101),Z3141,Z3141⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5128,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1484 21),Z6408,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2287 112),(R Z7238 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3413⟩,⟨⟨Z767,Z5391,Z767,Z767⟩,⟨(R u96 Z1649 96),(R (R Z6731 u7 7) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z7374 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3649⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5706,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨(R (R Z1946 u6 6) u37 37),(R (R Z6885 u6 6) u7 7),(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,⟨(R Z2864 u54 54),Z7598,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1161 21),Z5827,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2025 u101 101),(R (R (R Z6951 u6 6) u37 37) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7630,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z334,Z4969,Z334,Z334⟩,⟨Z1376,(R (R (R Z6139 u7 7) u37 37) u101 101),Z1376,Z1376⟩,⟨Z2193,(R Z7141 u7 7),Z2193,Z2193⟩,⟨Z3234,(R (R Z7813 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z568,Z5189,Z568,Z568⟩,⟨(R u96 Z1549 96),Z6520,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3463⟩,⟨⟨Z926,Z5508,Z926,Z926⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6763 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7515,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3741⟩⟩,⟨⟨⟨Z158,Z4783,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5870,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R Z6995 u6 6),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z3043 115),(R (R Z7711 u37 37) u101 101),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z385,Z5032,Z385,Z385⟩,⟨Z1403,(R Z6208 u74 74),Z1403,Z1403⟩,⟨Z2229,(R Z7175 u74 74),Z2229,Z2229⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z650 77),Z5302,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1582 32),Z6592,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z7310,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3521⟩,⟨⟨(R u115 Z980 115),Z5575,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1821,Z6809,Z1821,Z1821⟩,⟨(R u115 Z2664 115),(R (R Z7543 u37 37) u101 101),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3794⟩⟩,⟨⟨⟨Z181,Z4861,Z181,Z181⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5996,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z7019 u6 6),Z2110,Z2110⟩,⟨Z3103,Z7748,Z3103,Z3103⟩⟩,⟨⟨Z472,Z5076,Z472,Z472⟩,⟨(R u32 Z1432 32),Z6284,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R Z7211 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3341⟩,⟨⟨(R u77 Z706 77),Z5359,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1633 32),Z6664,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),Z7349,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3618⟩,⟨⟨Z1027,Z5668,Z1027,Z1027⟩,⟨Z1857,(R (R Z6856 u37 37) u101 101),Z1857,Z1857⟩,⟨Z2795,Z7581,Z2795,Z2795⟩,Z3852⟩⟩,⟨⟨⟨Z287,Z4904,Z287,Z287⟩,⟨Z1335,(R Z6064 u6 6),Z1335,Z1335⟩,⟨Z2162,(R Z7059 u7 7),Z2162,Z2162⟩,⟨(R (R Z3156 u117 117) u121 121),Z7780,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z542,Z5136,Z542,Z542⟩,⟨(R u77 Z1502 77),(R (R Z6418 u37 37) u101 101),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2307,(R Z7248 u74 74),Z2307,Z2307⟩,Z3425⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5397,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),(R Z6737 u7 7),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),Z7379,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3654⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z5749,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨(R u118 Z1966 118),(R (R Z6894 u6 6) u7 7),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2869 118),Z7603,(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z5842,Z1194,Z1194⟩,⟨(R Z2029 u101 101),(R Z6962 u6 6),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3005,Z7691,Z3005,Z3005⟩⟩,⟨⟨(R Z349 u69 69),Z4992,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1381,(R Z6160 u7 7),Z1381,Z1381⟩,⟨Z2204,(R (R (R Z7146 u7 7) u37 37) u101 101),Z2204,Z2204⟩,⟨Z3250,(R (R Z7817 u37 37) u101 101),Z3250,Z3250⟩⟩,⟨⟨Z591,Z5198,Z591,Z591⟩,⟨(R u96 Z1559 96),(R (R Z6537 u37 37) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z7272 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3489⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5529,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6771 u37 37) u101 101),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u115 Z2626 115),Z7524,(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4795,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),(R Z5956 u6 6),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R Z7003 u6 6),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3054,Z7734,Z3054,Z3054⟩⟩,⟨⟨Z392,Z5046,Z392,Z392⟩,⟨Z1408,(R Z6228 u74 74),Z1408,Z1408⟩,⟨Z2237,(R Z7181 u74 74),Z2237,Z2237⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z660 77),Z5312,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1602 96),(R (R Z6608 u37 37) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z7316,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3557⟩,⟨⟨Z992,Z5583,Z992,Z992⟩,⟨Z1826,Z6829,Z1826,Z1826⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7548,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3823⟩⟩,⟨⟨⟨Z185,Z4867,Z185,Z185⟩,⟨Z1283,(R (R Z6000 u37 37) u101 101),Z1283,Z1283⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7025 u6 6),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3108,Z7757,Z3108,Z3108⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5082,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),(R (R Z6370 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z7217 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3359⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z5366,(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,⟨(R u32 Z1640 32),Z6704,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2462 48),Z7359,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3633⟩,⟨⟨Z1031,Z5685,Z1031,Z1031⟩,⟨Z1864,(R (R Z6861 u37 37) u101 101),Z1864,Z1864⟩,⟨Z2807,Z7588,Z2807,Z2807⟩,Z3857⟩⟩,⟨⟨⟨Z291,Z4915,Z291,Z291⟩,⟨Z1342,(R Z6092 u6 6),Z1342,Z1342⟩,⟨Z2168,(R (R (R Z7099 u7 7) u37 37) u101 101),Z2168,Z2168⟩,⟨Z3177,Z7793,Z3177,Z3177⟩⟩,⟨⟨Z551,Z5151,Z551,Z551⟩,⟨(R u77 Z1511 77),Z6428,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2328 77),(R Z7253 u74 74),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5404,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6741 u7 7),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),Z7386,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩,⟨⟨Z1095,Z5767,Z1095,Z1095⟩,⟨(R u118 Z1970 118),(R (R Z6907 u6 6) u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2882 118),(R (R Z7608 u37 37) u101 101),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,Z5852,Z1199,Z1199⟩,⟨(R u48 Z2038 48),(R Z6969 u6 6),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7698,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z374 u6 6) u7 7),Z5002,(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,⟨Z1390,(R Z6180 u74 74),Z1390,Z1390⟩,⟨Z2217,(R (R (R Z7151 u7 7) u37 37) u101 101),Z2217,Z2217⟩,⟨Z3258,Z7822,Z3258,Z3258⟩⟩,⟨⟨(R Z612 u74 74),Z5204,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1573 32),Z6560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z7277 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3498⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5547,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u115 Z1797 115),Z6796,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2647,(R (R Z7531 u37 37) u101 101),Z2647,Z2647⟩,Z3764⟩⟩,⟨⟨⟨Z173,Z4816,Z173,Z173⟩,⟨(R u96 Z1241 96),(R Z5964 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R (R (R Z7009 u6 6) u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3078,Z7739,Z3078,Z3078⟩⟩,⟨⟨Z405,Z5055,Z405,Z405⟩,⟨Z1412,Z6250,Z1412,Z1412⟩,⟨Z2241,(R Z7186 u74 74),Z2241,Z2241⟩,Z3324⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5336,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1606 96),(R (R Z6624 u37 37) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z7321,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3572⟩,⟨⟨Z1005,Z5637,Z1005,Z1005⟩,⟨Z1843,(R (R Z6840 u37 37) u101 101),Z1843,Z1843⟩,⟨(R u118 Z2776 118),Z7553,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3829⟩⟩,⟨⟨⟨Z189,Z4885,Z189,Z189⟩,⟨(R (R Z1305 u81 81) u121 121),Z6024,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2138,(R (R Z7042 u7 7) u74 74),Z2138,Z2138⟩,⟨(R Z3126 u57 57),Z7768,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z519,Z5111,Z519,Z519⟩,⟨(R u96 Z1456 96),Z6392,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z7221 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3395⟩,⟨⟨(R u77 Z761 77),Z5378,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1645 96),(R (R (R Z6723 u6 6) u37 37) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),Z7369,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3642⟩,⟨⟨Z1039,Z5697,Z1039,Z1039⟩,⟨Z1868,Z6872,Z1868,Z1868⟩,⟨Z2823,Z7594,Z2823,Z2823⟩,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4927,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1355,(R Z6108 u7 7),Z1355,Z1355⟩,⟨Z2183,(R Z7125 u7 7),Z2183,Z2183⟩,⟨(R Z3184 u54 54),(R (R Z7800 u37 37) u101 101),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z559,Z5168,Z559,Z559⟩,⟨(R u32 Z1531 32),Z6493,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2337 77),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3437⟩,⟨⟨Z883,Z5413,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6747 u7 7),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7491,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3699⟩,⟨⟨(R u118 Z1137 118),Z5776,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2001 u7 7) u37 37),(R (R Z6914 u6 6) u74 74),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨Z2959,Z7612,Z2959,Z2959⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29336 ok29336)
