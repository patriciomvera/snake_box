import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s20549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371765731446508404766) (lf 90117) (lf 90117)) (node (lf 16040452239) (lf 15972966510) (lf 16040452239) (lf 16040452239)) (lf 999917878962176198) (lf 3195163)) (node (node (lf 95117487743109) (lf 8855364992568851546158) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622839) (lf 76968230043660) (lf 16711622839) (lf 16711622839)) (lf 14967070935) (lf 3408207)) (node (node (lf 30238650343447) (lf 9372062998708729348180) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548465) (lf 13288128534) (lf 1548465) (lf 1548465)) (lf 139654084813006) (lf 3539327)) (node (node (lf 1319069) (lf 141304022384662) (lf 1319069) (lf 1319069)) (node (lf 12322920488879407095822) (lf 16509747250) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 114852675792889672658288700) (lf 7526983236581629083676))) (node (node (node (lf 1122437) (lf 9150566932148176764958) (lf 1122437) (lf 1122437)) (node (lf 16174686383) (lf 17247928424) (lf 16174686383) (lf 16174686383)) (lf 16711885015) (lf 3211559)) (node (node (lf 9961448981879765196810) (lf 9297996782744185028662) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685107355) (lf 9076545758776975998988) (lf 12685107355) (lf 12685107355)) (lf 1827037) (lf 3473761)) (node (node (lf 32437673631771) (lf 17247830049) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953832472922519257092) (lf 91269800181786) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1675407239156768852) (lf 7895891089861657165840)) (node (node (lf 1324087980348203042) (lf 135250735710244) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436448785) (lf 130855172161606) (lf 5436448785) (lf 5436448785)) (lf 1056893) (lf 6863008536317934354460))) (node (node (node (lf 9740205152083120300036) (lf 9297969753449839362088) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11363716799950966136868) (lf 9126985736) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 122610245066907) (lf 3391797)) (node (node (lf 9346855575561) (lf 8043681238323460374586) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 9529638926) (lf 12685107381) (lf 12685107381)) (lf 66528037642313) (lf 3506539)) (node (node (lf 981886983952629915) (lf 88520081571852) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 44535120453701) (lf 108856349327396) (lf 44535120453701) (lf 44535120453701)) (lf 140204310192311) (lf 9372026932528314974224)) (node (node (lf 97318121824393) (lf 1157562554328760358) (lf 97318121824393) (lf 97318121824393)) (node (lf 1522266157712302146) (lf 15972860014) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3350935) (lf 8043735265026314502172))) (node (node (node (lf 7379454317793767399556) (lf 9372026945722454507560) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1107989974287311014) (lf 891787497708224520) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8389369885) (lf 3293509)) (node (node (lf 12147990675) (lf 9372062992111659581512) (lf 12147990675) (lf 12147990675)) (node (lf 12819325087) (lf 135249460641806) (lf 12819325087) (lf 12819325087)) (lf 2072749) (lf 3375481)) (node (node (lf 52228882915343) (lf 91270269943830) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679437) (lf 108862791794726) (lf 1679437) (lf 1679437)) (lf 69827377979499) (lf 7379517368183718068248)) (node (node (lf 11879686285) (lf 10805379140) (lf 11879686285) (lf 11879686285)) (lf 120960776315090) (lf 3293455) (lf 8855193846986918133790)))) (node (node (node (node (lf 1106053) (lf 7896044219945569435678) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 1056884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1108007568553951430) (lf 3391773)) (node (node (lf 774704907479523460) (lf 8855256909476329340980) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416524441) (lf 9395421196) (lf 12416524441) (lf 12416524441)) (lf 17114587351) (lf 3195219)) (node (node (lf 1252030385236410391) (lf 9372081014206750490710) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1515681) (lf 851990) (lf 1515681) (lf 1515681)) (lf 1974385) (lf 1116985074618228776)) (node (node (lf 319523) (lf 141297579786266) (lf 319523) (lf 319523)) (node (lf 122609439662223) (lf 13288128580) (lf 122609439662223) (lf 122609439662223)) (lf 1153060609606779068) (lf 8855148809891132719132))) (node (node (node (lf 13355786375) (lf 9298275992726942973982) (lf 13355786375) (lf 13355786375)) (node (lf 16174686377) (lf 630578716099051528) (lf 16174686377) (lf 16174686377)) (lf 14564368537) (lf 3326247)) (node (node (lf 87420906365063) (lf 7896134305132256542774) (lf 87420906365063) (lf 87420906365063)) (node (lf 16845856923) (lf 9395798028) (lf 16845856923) (lf 16845856923)) (lf 1826977) (lf 3162467)) (node (node (lf 50029859659787) (lf 88519813398536) (lf 50029859659787) (lf 50029859659787)) (node (lf 1468216364308684866) (lf 10335322138) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2023543) (lf 8043483056850111528976)) (node (node (lf 100067236446375) (lf 91270270189606) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027448525) (lf 1071965570348154950) (lf 14027448525) (lf 14027448525)) (lf 2105597) (lf 7379535384781250838556))) (node (node (node (lf 92919001325703) (lf 9150404808059149271080) (lf 92919001325703) (lf 92919001325703)) (node (lf 65424767508503) (lf 747672307484622856) (lf 65424767508503) (lf 65424767508503)) (lf 999920078253867162) (lf 3506491)) (node (node (lf 82209907429036952849072136) (lf 9150566947541339553850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 9529753614) (lf 12685058205) (lf 12685058205)) (lf 1621361844068098120) (lf 3482023)) (node (node (lf 33537051025421) (lf 141296774184974) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259986953) (lf 13288128548) (lf 57729259986953) (lf 57729259986953)) (lf 136356019486902) (lf 6715317487938654404632)) (node (node (lf 96768366002312) (lf 2105394) (lf 96768366002312) (lf 96768366002312)) (node (lf 119860996235410) (lf 16778215540) (lf 119860996235410) (lf 119860996235410)) (lf 3514795) (lf 9298140883638609985564))) (node (node (node (lf 1197971795471335435) (lf 8043618180232095678508) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 3825655849) (lf 1071931485487398920) (lf 3825655849) (lf 3825655849)) (lf 14832853149) (lf 3227975)) (node (node (lf 12147990681) (lf 9372062994310682837068) (lf 12147990681) (lf 12147990681)) (node (lf 17114325167) (lf 945840589646282774) (lf 17114325167) (lf 17114325167)) (lf 69826572574827) (lf 3539321)) (node (node (lf 86441664369572614550798350) (lf 10805084182) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1495245659191222284) (lf 11141021734) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 68727731871803) (lf 9371846792941266337816)) (node (node (lf 1417357) (lf 137449758998596) (lf 1417357) (lf 1417357)) (lf 65426781003847) (lf 3490065) (lf 8043555122140730982430)))) (node (node (node (node (lf 1089541) (lf 9297996769550045495326) (lf 1089541) (lf 1089541)) (node (lf 3288703017) (lf 16509837430) (lf 3288703017) (lf 3288703017)) (lf 5973385289) (lf 3359007)) (node (node (lf 1171471) (lf 9371864822732938641460) (lf 1171471) (lf 1171471)) (node (lf 33539064487963) (lf 747674506507878412) (lf 33539064487963) (lf 33539064487963)) (lf 778329) (lf 3342675)) (node (node (lf 1253401) (lf 9298276025712291807322) (lf 1253401) (lf 1253401)) (node (lf 2105505) (lf 16778215446) (lf 2105505) (lf 2105505)) (lf 111225898279995991730552880) (lf 1117002666804314179)) (node (node (lf 10773132750418941878306) (lf 91270269943844) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1071978771065200782) (lf 15972810820) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 115457138711704186097745982) (lf 6862945485923151052828))) (node (node (node (lf 1122313) (lf 9297933724652820332584) (lf 1122313) (lf 1122313)) (node (lf 1378131176279400482) (lf 7305541231908302716936) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 67626206978131) (lf 3506477)) (node (node (lf 113811198713999) (lf 9371909859828724056118) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 115458116829196) (lf 4094124061) (lf 4094124061)) (lf 1810593) (lf 3309923)) (node (node (lf 10404369013426501148682) (lf 9127075848) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 113812943986823) (lf 10335617050) (lf 113812943986823) (lf 113812943986823)) (lf 69826975031351) (lf 7895918111459421437968)) (node (node (lf 1384489) (lf 17248337958) (lf 1384489) (lf 1384489)) (node (lf 14027432137) (lf 130855977467986) (lf 14027432137) (lf 14027432137)) (lf 3187075) (lf 8855274910680699322396))) (node (node (node (lf 110512261111941) (lf 9371783751342576058408) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424633258007) (lf 747672309497905160) (lf 65424633258007) (lf 65424633258007)) (lf 6241869901) (lf 3440961)) (node (node (lf 7674638256168252850312) (lf 9372026955618059157562) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341791) (lf 9530015758) (lf 4228341791) (lf 4228341791)) (lf 8255299691) (lf 3277173)) (node (node (lf 10537361549) (lf 17248141326) (lf 10537361549) (lf 10537361549)) (node (lf 99135754527527676485861384) (lf 950308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528440393817) (lf 6715326495137909162008)) (node (node (lf 12550791341) (lf 141303753916466) (lf 12550791341) (lf 12550791341)) (lf 64327403610195) (lf 3293449) (lf 9298275991627431346204))) (node (node (node (lf 24740152582149) (lf 9372026947921477763116) (lf 24740152582149) (lf 24740152582149)) (node (lf 3825639449) (lf 115457848393736) (lf 3825639449) (lf 3825639449)) (lf 6376087631) (lf 3408201)) (node (node (lf 14295670941) (lf 9372026966613175435342) (lf 14295670941) (lf 14295670941)) (node (lf 499769) (lf 11140382742) (lf 499769) (lf 499769)) (lf 62129856700463) (lf 3391869)) (node (node (lf 8191210140627843104910) (lf 115459526115350) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1695823) (lf 557106) (lf 1695823) (lf 1695823)) (lf 140204578660539) (lf 9372026936926361485336)) (node (node (lf 11142112670088899641358) (lf 141300532576326) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 65427317907479) (lf 3293463) (lf 8043564129339985739806)))) (node (node (node (node (lf 2483134469) (lf 9371846796239801221150) (lf 2483134469) (lf 2483134469)) (node (lf 7583703081) (lf 17249026170) (lf 7583703081) (lf 7583703081)) (lf 5973286937) (lf 3260709)) (node (node (lf 25840603750411) (lf 9298276004821570879540) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624193450035) (lf 747674508521160716) (lf 67624193450035) (lf 67624193450035)) (lf 729169) (lf 3318163)) (node (node (lf 12416393353) (lf 9372081028500401651824) (lf 12416393353) (lf 12416393353)) (node (lf 680003) (lf 10335059994) (lf 680003) (lf 680003)) (lf 68727597867093) (lf 1117005965339246659)) (node (node (lf 1368103) (lf 2105380) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 115456506216516) (lf 7583965263) (lf 7583965263)) (lf 9445881521099197104318) (lf 8043555121041219354652))) (node (node (node (lf 22541666230281) (lf 9150368779262130241576) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 78074452492296) (lf 31339638579237) (lf 31339638579237)) (lf 67626341195803) (lf 3195187)) (node (node (lf 927837190414786694) (lf 9298239977124063477814) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8389107765) (lf 135249326424076) (lf 8389107765) (lf 8389107765)) (lf 2105553) (lf 3309929)) (node (node (lf 120409073885339) (lf 1157540562082611208) (lf 120409073885339) (lf 120409073885339)) (node (lf 113263121064070) (lf 11140382756) (lf 113263121064070) (lf 113263121064070)) (lf 1684415537855774774) (lf 7379517363785671557136)) (node (node (lf 57727112241161) (lf 1071947981584711718) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 15972810856) (lf 16174948497) (lf 16174948497)) (lf 3260675) (lf 8043681221830785957916))) (node (node (node (lf 110512261243017) (lf 9150566937645734903848) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407757334) (lf 9127215112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8389369941) (lf 3547567)) (node (node (lf 14161240211) (lf 9371900862525073948744) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 115458251046926) (lf 8523341871) (lf 8523341871)) (lf 16980517069) (lf 3252619)) (node (node (lf 1302559) (lf 141296774578190) (lf 1302559) (lf 1302559)) (node (lf 114362699792520) (lf 11140481062) (lf 114362699792520) (lf 114362699792520)) (lf 140754200477912) (lf 7379454317788934766616)) (node (node (lf 1523886) (lf 557089) (lf 1523886) (lf 1523886)) (lf 12544308438262711230546) (lf 3293453) (lf 6862945487022662680606))) (node (node (node (lf 42334217805837) (lf 7600959373956556062766) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639513) (lf 135249057988616) (lf 8120639513) (lf 8120639513)) (lf 8523604055) (lf 3457357)) (node (node (lf 954862087519273106) (lf 9150566961834990714964) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564849) (lf 108856349327382) (lf 1564849) (lf 1564849)) (lf 140203907735759) (lf 3506557)) (node (node (lf 270365) (lf 17247928342) (lf 270365) (lf 270365)) (node (lf 52232104501263) (lf 14093533234) (lf 52232104501263) (lf 52232104501263)) (lf 138555311210682) (lf 6420178592157042720796)) (node (node (lf 12819226791) (lf 852001) (lf 12819226791) (lf 12819226791)) (lf 122609976631495) (lf 3424537) (lf 7600878300367170224158))))) (node (node (node (node (node (lf 548869) (lf 7379535385880762466334) (lf 548869) (lf 548869)) (node (lf 105015105872015) (lf 17248927854) (lf 105015105872015) (lf 105015105872015)) (lf 1108007568621101266) (lf 3244315)) (node (node (lf 112710479126669) (lf 9150512897748741242926) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622761) (lf 747674506507763724) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 3457359)) (node (node (lf 47830836387863) (lf 9372081013107238862932) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548449) (lf 108858631045142) (lf 1548449) (lf 1548449)) (lf 139654084812974) (lf 1116971880478695440)) (node (node (lf 1319065) (lf 747686059164614682) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929432590) (lf 16778215474) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 14020102025499227422780) (lf 7600770212876601507868))) (node (node (node (lf 1155205) (lf 9298140884738121613342) (lf 1155205) (lf 1155205)) (node (lf 11879686313) (lf 141303753916520) (lf 11879686313) (lf 11879686313)) (lf 14564384921) (lf 3227943)) (node (node (lf 9961593097067841052682) (lf 8855337975369133785142) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16845873339) (lf 9395650572) (lf 16845873339) (lf 16845873339)) (lf 1827033) (lf 3490145)) (node (node (lf 50029859676187) (lf 17247928353) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953868501719538221060) (lf 7748380193164053757978) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1675407239156768820) (lf 5829873768000938803216)) (node (node (lf 100617059377319) (lf 141303753916452) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965257) (lf 13288505414) (lf 7583965257) (lf 7583965257)) (lf 1056889) (lf 7896026204447548293148))) (node (node (node (lf 9740205152083657170948) (lf 7379517376979811090472) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12617973941) (lf 945830694041600008) (lf 12617973941) (lf 12617973941)) (lf 138003676356763) (lf 3359031)) (node (node (lf 26939175854093) (lf 9150485882748046737466) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107373) (lf 78072305074190) (lf 12685107373) (lf 12685107373)) (lf 66528037642281) (lf 3244399)) (node (node (lf 981886983818403986) (lf 10805673996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933166964805) (lf 557092) (lf 48933166964805) (lf 48933166964805)) (lf 139654621749462) (lf 9372062961325334003728)) (node (node (lf 101716168335497) (lf 409633) (lf 101716168335497) (lf 101716168335497)) (node (lf 1522266157846519874) (lf 135255903092846) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3416479) (lf 8043744272225569259548))) (node (node (node (lf 1006739467) (lf 9298275998224501112872) (lf 1006739467) (lf 1006739467)) (node (lf 135252682408119) (lf 9127362568) (lf 135252682408119) (lf 135252682408119)) (lf 14832853205) (lf 3342661)) (node (node (lf 14295474323) (lf 9372081006510169096264) (lf 14295474323) (lf 14295474323)) (node (lf 17114325179) (lf 137448483930126) (lf 17114325179) (lf 17114325179)) (lf 16980222125) (lf 3408249)) (node (node (lf 52231030431771) (lf 141298384551958) (lf 52231030431771) (lf 52231030431771)) (node (lf 44535388872717) (lf 115459861659686) (lf 44535388872717) (lf 44535388872717)) (lf 69827377979483) (lf 7896026202248525037592)) (node (node (lf 1450157) (lf 17247830084) (lf 1450157) (lf 1450157)) (lf 1761367) (lf 3375377) (lf 9150341752166807830558)))) (node (node (node (node (lf 1204357) (lf 8043618172535514284062) (lf 1204357) (lf 1204357)) (node (lf 3288719401) (lf 2105460) (lf 3288719401) (lf 3288719401)) (lf 5973401685) (lf 3440925)) (node (node (lf 918820095555379332) (lf 9371765743541136310324) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622825) (lf 945832893064855564) (lf 16711622825) (lf 16711622825)) (lf 14967038111) (lf 3227987)) (node (node (lf 1252047977422454807) (lf 9150666044325327929434) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 2105529) (lf 15972810774) (lf 2105529) (lf 2105529)) (lf 62129856913489) (lf 1116988373153112110)) (node (node (lf 417827) (lf 141297579884570) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 108859436351556) (lf 131405532684431) (lf 131405532684431)) (lf 69827243729007) (lf 9150296715071022415900))) (node (node (node (lf 11208351879) (lf 9372062969021915398174) (lf 11208351879) (lf 11208351879)) (node (lf 16174686353) (lf 630578717038575624) (lf 16174686353) (lf 16174686353)) (lf 16711885001) (lf 3408169)) (node (node (lf 96216999387271) (lf 9150512902146787754038) (lf 96216999387271) (lf 96216999387271)) (node (lf 1126004373065261210) (lf 76973599129612) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1810649) (lf 3195235)) (node (node (lf 50031738740763) (lf 141296371531784) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468220762355195970) (lf 84670180524058) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 69827109511255) (lf 6715326490739862650896)) (node (node (lf 95668787273862) (lf 11140382753) (lf 95668787273862) (lf 95668787273862)) (node (lf 14027448521) (lf 108859436630086) (lf 14027448521) (lf 14027448521)) (lf 2105593) (lf 7527109337371195686940))) (node (node (node (lf 110511187370119) (lf 9371765736944066543656) (lf 110511187370119) (lf 110511187370119)) (node (lf 34638307680279) (lf 74770146426888) (lf 34638307680279) (lf 34638307680279)) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 9298140900131284402234) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 91268994875406) (lf 16980091037) (lf 16980091037)) (lf 1621361844068098088) (lf 3506545)) (node (node (lf 10478020867438799962124) (lf 9529729038) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57729796874309) (lf 14093533220) (lf 57729796874309) (lf 57729796874309)) (lf 139654554370230) (lf 6862891440528599253016)) (node (node (lf 101166412513416) (lf 17247830066) (lf 101166412513416) (lf 101166412513416)) (node (lf 119861130453138) (lf 137455463252086) (lf 119861130453138) (lf 119861130453138)) (lf 3547567) (lf 9371927859933582409756))) (node (node (node (lf 1155085) (lf 8855419034664868462636) (lf 1155085) (lf 1155085)) (node (lf 3825655833) (lf 74774575874056) (lf 3825655833) (lf 3825655833)) (lf 14832804045) (lf 3260743)) (node (node (lf 12147957893) (lf 9372081008709192351820) (lf 12147957893) (lf 12147957893)) (node (lf 516157) (lf 4563697686) (lf 516157) (lf 516157)) (lf 62129856929871) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 1318934) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027432077) (lf 135251071254566) (lf 14027432077) (lf 14027432077)) (lf 69827243630651) (lf 8855419023669752184856)) (node (node (lf 11879686285) (lf 13288874054) (lf 11879686285) (lf 11879686285)) (lf 47834326425623) (lf 3522833) (lf 8855211861385427648542)))) (node (node (node (node (lf 872488965) (lf 9371783745845017919518) (lf 872488965) (lf 872488965)) (node (lf 3288702993) (lf 17248993398) (lf 3288702993) (lf 3288702993)) (lf 8120901717) (lf 3490079)) (node (node (lf 25840603766799) (lf 9150566944242804670516) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232307) (lf 76970377641996) (lf 67624059232307) (lf 67624059232307)) (lf 778321) (lf 3391829)) (node (node (lf 10330573028833030774806) (lf 9372063002007264231514) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9445588753034933305504) (lf 130849266532374) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13577380161131920359472) (lf 1117004865827602499)) (node (node (lf 10773096719422698307588) (lf 10804936740) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8781650092566125265038) (lf 950340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204578889967) (lf 8043537106642709839900))) (node (node (node (lf 13745036271621) (lf 7379481348182792060968) (lf 13745036271621) (lf 13745036271621)) (node (lf 1378133375302656034) (lf 76974940848136) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 51133398278171) (lf 3522861)) (node (node (lf 96217938911367) (lf 9298140897932261146678) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389107771) (lf 9396092940) (lf 8389107771) (lf 8389107771)) (lf 1777873) (lf 3342691)) (node (node (lf 102815008792731) (lf 10805641224) (lf 102815008792731) (lf 102815008792731)) (node (lf 118210990497927) (lf 10335715354) (lf 118210990497927) (lf 118210990497927)) (lf 1684415537923154006) (lf 8043492064049366286352)) (node (node (lf 26940786663461) (lf 945847192018108454) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432081) (lf 14093811794) (lf 14027432081) (lf 14027432081)) (lf 3195139) (lf 9150422815860589019164))) (node (node (node (lf 92919001391241) (lf 8855337967672552390696) (lf 92919001391241) (lf 92919001391241)) (node (lf 65425170161687) (lf 91268592222216) (lf 65425170161687) (lf 65425170161687)) (lf 8389369947) (lf 3473729)) (node (node (lf 7674638256168252833928) (lf 9298276008120105762874) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 78072305451022) (lf 8523341883) (lf 8523341883)) (lf 199019792810091) (lf 3309941)) (node (node (lf 12684861581) (lf 1157540562485264398) (lf 12684861581) (lf 12684861581)) (node (lf 114912455614601) (lf 16509747236) (lf 114912455614601) (lf 114912455614601)) (lf 66528440393785) (lf 6862900447727854010392)) (node (node (lf 12483674284) (lf 141304022384690) (lf 12483674284) (lf 12483674284)) (lf 51132995625029) (lf 3358987) (lf 9372062967922403770396))) (node (node (node (lf 24740957921293) (lf 9298276000423524368428) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639541) (lf 9127657480) (lf 8120639541) (lf 8120639541)) (lf 8523604059) (lf 3424585)) (node (node (lf 14295670917) (lf 9372062995410194464846) (lf 14295670917) (lf 14295670917)) (node (lf 499761) (lf 409622) (lf 499761) (lf 499761)) (lf 69826438324303) (lf 3416479)) (node (node (lf 999903581619609742) (lf 10805379094) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 44535523106831) (lf 13288128562) (lf 44535523106831) (lf 44535523106831)) (lf 139654890217690) (lf 9372062965723380514840)) (node (node (lf 11879702695) (lf 141300532674630) (lf 11879702695) (lf 11879702695)) (lf 65426780905495) (lf 3326231) (lf 9150395795362336374814)))) (node (node (node (node (lf 4630618117) (lf 8043699237328807100446) (lf 4630618117) (lf 4630618117)) (node (lf 7583703057) (lf 141301337981010) (lf 7583703057) (lf 7583703057)) (lf 8120901657) (lf 3309861)) (node (node (lf 43432789794827) (lf 9372062981116543303732) (lf 43432789794827) (lf 43432789794827)) (node (lf 67624193450011) (lf 7305658327697637818380) (lf 67624193450011) (lf 67624193450011)) (lf 1056857) (lf 3375457)) (node (node (lf 972878685320454280) (lf 9372081032898448162936) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 46734412161093) (lf 945840589646364698) (lf 46734412161093) (lf 46734412161093)) (lf 68727597867061) (lf 1117024657037197379)) (node (node (lf 10846928735012546469922) (lf 10805379108) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436465169) (lf 130849669234756) (lf 5436465169) (lf 5436465169)) (lf 9445881518900173848766) (lf 9297933718055750565916))) (node (node (node (lf 40133852274697) (lf 9371729708147047514152) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 74769206788104) (lf 33538661834789) (lf 33538661834789)) (lf 67626072694811) (lf 3277107)) (node (node (lf 927837191354318991) (lf 9372026953419035902006) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009373) (lf 137448349712396) (lf 4094009373) (lf 4094009373)) (lf 1712289) (lf 3342697)) (node (node (lf 102815008776339) (lf 88519813693448) (lf 102815008776339) (lf 102815008776339)) (node (lf 117661167575174) (lf 4563812388) (lf 117661167575174) (lf 117661167575174)) (lf 140204444672215) (lf 7896026197850478526480)) (node (node (lf 57727112224777) (lf 141298385190950) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 950376) (lf 1728595) (lf 1728595)) (lf 3293443) (lf 9371846795140289593372))) (node (node (node (lf 6198790635083801870468) (lf 9298140890235679752232) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 135802102669479) (lf 74773770420232) (lf 135802102669479) (lf 135802102669479)) (lf 6241820701) (lf 3178821)) (node (node (lf 10537345171) (lf 9371909869724328706120) (lf 10537345171) (lf 10537345171)) (node (lf 8523341855) (lf 9530310670) (lf 8523341855) (lf 8523341855)) (lf 16980517037) (lf 3277175)) (node (node (lf 17044242358287) (lf 1157560353694859278) (lf 17044242358287) (lf 17044242358287)) (node (lf 118760746303624) (lf 891803990382641190) (lf 118760746303624) (lf 118760746303624)) (lf 1153058410315055288) (lf 7895963151853741735960)) (node (node (lf 1417261) (lf 1318980) (lf 1417261) (lf 1417261)) (lf 12544308438262711230532) (lf 3211535) (lf 7379454321087469649950))) (node (node (node (lf 80999653353768227677749252) (lf 8855337970971087274030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416639157) (lf 137448081276936) (lf 12416639157) (lf 12416639157)) (lf 6376054815) (lf 3490125)) (node (node (lf 954862087250788484) (lf 9298239993616737894484) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564833) (lf 557078) (lf 1564833) (lf 1564833)) (lf 140203907735727) (lf 3539325)) (node (node (lf 270361) (lf 135250735710230) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 852018) (lf 61028197523471) (lf 61028197523471)) (lf 139654822838458) (lf 6715326497336932417564)) (node (node (lf 11745419407) (lf 1319016) (lf 11745419407) (lf 11745419407)) (lf 135804653068499) (lf 3473689) (lf 7896026205547059920926))))) (node (node (node (node (node (lf 548875) (lf 7527109338470707314718) (lf 548875) (lf 548875)) (node (lf 131404458746023) (lf 950305) (lf 131404458746023) (lf 131404458746023)) (lf 1108004270019068102) (lf 3277083)) (node (node (lf 112711552868493) (lf 9150666020136072118318) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622745) (lf 76970377527308) (lf 12416622745) (lf 12416622745)) (lf 17114587355) (lf 3490127)) (node (node (lf 47832447000599) (lf 9372026971011221946454) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105533) (lf 1071965570347876374) (lf 2105533) (lf 2105533)) (lf 131957436039342) (lf 837755297094647836)) (node (node (lf 1319057) (lf 10335035418) (lf 1319057) (lf 1319057)) (node (lf 114912858267791) (lf 130849266532402) (lf 114912858267791) (lf 114912858267791)) (lf 14020102025498824769596) (lf 7895918118056491204636))) (node (node (node (lf 9597689991) (lf 9371927861033094037534) (lf 9597689991) (lf 9597689991)) (node (lf 11879686289) (lf 141304022384744) (lf 11879686289) (lf 11879686289)) (lf 14564368585) (lf 3260711)) (node (node (lf 9961593105863934074890) (lf 9150485880549023481910) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819325083) (lf 1107962482066341900) (lf 12819325083) (lf 12819325083)) (lf 1827025) (lf 3514795)) (node (node (lf 50031738724379) (lf 1157502079175065608) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 10335174682) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1675405039931916340) (lf 6715317483540607893520)) (node (node (lf 96218610196615) (lf 91270270042150) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416017) (lf 135253218738246) (lf 5436416017) (lf 5436416017)) (lf 1056881) (lf 8043600157037493141532))) (node (node (node (lf 84122371432583) (lf 7896026211044618059816) (lf 84122371432583) (lf 84122371432583)) (node (lf 1499191) (lf 74774575497224) (lf 1499191) (lf 1499191)) (lf 138003407855771) (lf 3506487)) (node (node (lf 26939175854089) (lf 8043699252721969889338) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 84671925010446) (lf 12685107357) (lf 12685107357)) (lf 62129453998121) (lf 3285391)) (node (node (lf 981886983952621714) (lf 141296640262156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 57729259987013) (lf 6979878948) (lf 57729259987013) (lf 57729259987013)) (lf 139654621749430) (lf 9372080975723843518480)) (node (node (lf 828759099802173576) (lf 1318962) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410953392339) (lf 137454926381166) (lf 120410953392339) (lf 120410953392339)) (lf 3449251) (lf 8855419025868775440412))) (node (node (node (lf 1812045835) (lf 9372062974519473537064) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287311014) (lf 945830694041976840) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14832853197) (lf 3162439)) (node (node (lf 14295670931) (lf 9371900864724097204300) (lf 14295670931) (lf 14295670931)) (node (lf 12819292335) (lf 84664811470870) (lf 12819292335) (lf 12819292335)) (lf 138554572898476) (lf 3449251)) (node (node (lf 34636696838159) (lf 10804936726) (lf 34636696838159) (lf 34636696838159)) (node (lf 51132458639373) (lf 11140923430) (lf 51132458639373) (lf 51132458639373)) (lf 69827377979451) (lf 9371765728147973521432)) (node (node (lf 12684992653) (lf 17247928388) (lf 12684992653) (lf 12684992653)) (lf 48934106587207) (lf 3440913) (lf 9371702681051725103134)))) (node (node (node (node (lf 1204359) (lf 8855274911780210950174) (lf 1204359) (lf 1204359)) (node (lf 3288719377) (lf 16509747233) (lf 3288719377) (lf 3288719377)) (lf 5973401673) (lf 3473693)) (node (node (lf 918828892453732493) (lf 8043618184630142189620) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 1107962482066112524) (lf 16711622809) (lf 16711622809)) (lf 17114587343) (lf 3277139)) (node (node (lf 1252047979033067543) (lf 9298239996915272777818) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1450145) (lf 950294) (lf 1450145) (lf 1450145)) (lf 62129856913457) (lf 1116992771199623222)) (node (node (lf 29139809902597) (lf 1107974029354909722) (lf 29139809902597) (lf 29139809902597)) (node (lf 1071978771065200838) (lf 14093533252) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 69826975227999) (lf 9297870667660967264284))) (node (node (node (lf 13355835527) (lf 9372080983420424912926) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 6124949611188743929864) (lf 32439284441139) (lf 32439284441139)) (lf 16711884953) (lf 3424553)) (node (node (lf 113809185431687) (lf 9371900852629469298742) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094124085) (lf 108861046964236) (lf 4094124085) (lf 4094124085)) (lf 1810641) (lf 3228003)) (node (node (lf 50031738707979) (lf 891801246032773128) (lf 50031738707979) (lf 50031738707979)) (node (lf 1468220762757849154) (lf 108861986488346) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 69827109511223) (lf 6862900443329807499280)) (node (node (lf 100066833784966) (lf 11141390374) (lf 100066833784966) (lf 100066833784966)) (node (lf 16174948559) (lf 1107994367904088134) (lf 16174948559) (lf 16174948559)) (lf 2105585) (lf 7600896313666168111132))) (node (node (node (lf 110512261111943) (lf 8043618178033072422952) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239992635415) (lf 74771354386440) (lf 30239992635415) (lf 30239992635415)) (lf 1126021967399051418) (lf 3375425)) (node (node (lf 79724190736521) (lf 9371927876426256826426) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 78069889384462) (lf 4228341815) (lf 4228341815)) (lf 1621357445551554600) (lf 3539313)) (node (node (lf 10478164998020239958042) (lf 10805690382) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259970569) (lf 852004) (lf 57729259970569) (lf 57729259970569)) (lf 2039929) (lf 8043483061248158040088)) (node (node (lf 828759099802173576) (lf 17247928370) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1744981) (lf 130849669234792) (lf 1744981) (lf 1744981)) (lf 3178761) (lf 9298239962830412316700))) (node (node (node (lf 42332338626571) (lf 9150566939844758159404) (lf 42332338626571) (lf 42332338626571)) (node (lf 8120639543) (lf 108860778528776) (lf 8120639543) (lf 8120639543)) (lf 16980353181) (lf 3293511)) (node (node (lf 14295670937) (lf 9150548944137946316878) (lf 14295670937) (lf 14295670937)) (node (lf 516153) (lf 294934) (lf 516153) (lf 516153)) (lf 69826572574799) (lf 3219847)) (node (node (lf 855771900802187406) (lf 1056790) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14832738445) (lf 137450094542886) (lf 14832738445) (lf 14832738445)) (lf 69827243499579) (lf 9150566928849641881624)) (node (node (lf 1433647) (lf 17248600134) (lf 1433647) (lf 1433647)) (lf 65426781003799) (lf 3211543) (lf 6862972508620426952734)))) (node (node (node (node (lf 2483101701) (lf 7600959365160463040542) (lf 2483101701) (lf 2483101701)) (node (lf 7583703085) (lf 16778215457) (lf 7583703085) (lf 7583703085)) (lf 5973385241) (lf 3178789)) (node (node (lf 43432789811215) (lf 9298239976024551850036) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232283) (lf 9395535884) (lf 67624059232283) (lf 67624059232283)) (lf 761945) (lf 3424597)) (node (node (lf 84628054252200188107210760) (lf 9298276037806919712880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 130849669234710) (lf 565315) (lf 565315)) (lf 16175194321) (lf 1144026463994478627)) (node (node (lf 10773132748219717271556) (lf 17247387684) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436465229) (lf 16509747268) (lf 5436465229) (lf 5436465229)) (lf 140204578824383) (lf 9297915703657241051164))) (node (node (node (lf 40133315338245) (lf 7600842277067709333544) (lf 40133315338245) (lf 40133315338245)) (node (lf 1378133375436873762) (lf 7748263089678137262088) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 67626341195859) (lf 3359023)) (node (node (lf 783713206245908614) (lf 9371927874227233570870) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4094074925) (lf 130851279847436) (lf 4094074925) (lf 4094074925)) (lf 2105561) (lf 3178857)) (node (node (lf 120407194837147) (lf 9127862280) (lf 120407194837147) (lf 120407194837147)) (node (lf 118211393151111) (lf 135250265948186) (lf 118211393151111) (lf 118211393151111)) (lf 1684415537923153974) (lf 6715371526736136437776)) (node (node (lf 22542605918217) (lf 91270270484518) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 135254024044626) (lf 16174948553) (lf 16174948553)) (lf 3219847) (lf 9297996768450533867548))) (node (node (node (lf 110511187435657) (lf 9150485872852442087464) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633159703) (lf 74771354501128) (lf 65424633159703) (lf 65424633159703)) (lf 6241869853) (lf 3506497)) (node (node (lf 1269907) (lf 9372062984415078187066) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 78073110757390) (lf 4228309023) (lf 4228309023)) (lf 2072817) (lf 3162487)) (node (node (lf 14832345229) (lf 141296774479886) (lf 14832345229) (lf 14832345229)) (node (lf 118761216090310) (lf 16778215460) (lf 118761216090310) (lf 118761216090310)) (lf 113643749955258445950812216) (lf 8043492068447412797464)) (node (node (lf 1425580) (lf 108862456250436) (lf 1425580) (lf 1425580)) (lf 64327672045651) (lf 3178765) (lf 9372080982320913285148))) (node (node (node (lf 42333143965709) (lf 9372062976718496792620) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825541145) (lf 130851011411976) (lf 3825541145) (lf 3825541145)) (lf 6376087583) (lf 3457353)) (node (node (lf 810733705035399300) (lf 9372081009808703979598) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 96718788214909369626001440) (lf 6979731478) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 61030076637231) (lf 3441021)) (node (node (lf 1318945) (lf 17247830038) (lf 1318945) (lf 1318945)) (node (lf 61028331806735) (lf 108858631045170) (lf 61028331806735) (lf 61028331806735)) (lf 139654890217658) (lf 9372080980121890029592)) (node (node (lf 16040468655) (lf 14094180434) (lf 16040468655) (lf 16040468655)) (lf 119311441748167) (lf 3375385) (lf 9297969747952281223198)))) (node (node (node (node (lf 4630814725) (lf 8043744273325080887326) (lf 4630814725) (lf 4630814725)) (node (lf 11879702697) (lf 1108000967859552338) (lf 11879702697) (lf 11879702697)) (lf 14564384981) (lf 3326245)) (node (node (lf 43433863536651) (lf 9372080995515052818484) (lf 43433863536651) (lf 43433863536651)) (node (lf 67623924949019) (lf 91268860657676) (lf 67623924949019) (lf 67623924949019)) (lf 1056849) (lf 3408225)) (node (node (lf 1269787) (lf 88520082333708) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 84669374955546) (lf 46734143692805) (lf 46734143692805)) (lf 66528305913909) (lf 1144050653250650179)) (node (node (lf 1324083581899038754) (lf 17247830052) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436448841) (lf 115462009143366) (lf 5436448841) (lf 5436448841)) (lf 2105473) (lf 6862972507520915324956))) (node (node (node (lf 40134926016521) (lf 7379508369780556333096) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 74770146312200) (lf 64324987412517) (lf 64324987412517)) (lf 12765696389844770185242) (lf 3309875)) (node (node (lf 927837191354310790) (lf 9372062982216054931510) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8389107757) (lf 9076743917160580661260) (lf 8389107757) (lf 8389107757)) (lf 9445732885817342951584) (lf 3359083)) (node (node (lf 837756402579759250) (lf 141296371826696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117661570228358) (lf 409636) (lf 117661570228358) (lf 117661570228358)) (lf 140204444672183) (lf 8043618164838932889616)) (node (node (lf 89464347826477860678582280) (lf 1107976778603741222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033618231379) (lf 16509747304) (lf 50033618231379) (lf 50033618231379)) (lf 3318163) (lf 8043699236229295472668))) (node (node (node (lf 7379454317793297612932) (lf 9371927866530652176424) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 135802505322663) (lf 1071931485487251464) (lf 135802505322663) (lf 135802505322663)) (lf 8389369933) (lf 3195205)) (node (node (lf 12147957907) (lf 9372026963314640552008) (lf 12147957907) (lf 12147957907)) (node (lf 12819325111) (lf 130851414065166) (lf 12819325111) (lf 12819325111)) (lf 16174915757) (lf 3309943)) (node (node (lf 34636696870935) (lf 88521021014038) (lf 34636696870935) (lf 34636696870935)) (node (lf 972891882211819656) (lf 11140628518) (lf 972891882211819656) (lf 972891882211819656)) (lf 140754200232120) (lf 8043537104443686584344)) (node (node (lf 33538124849165) (lf 1056836) (lf 33538124849165) (lf 33538124849165)) (lf 14564368595) (lf 3244303) (lf 7600815249972386922526))) (node (node (node (lf 81000833945388945089052676) (lf 9150485876150976970798) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416639145) (lf 945830696323792904) (lf 12416639145) (lf 12416639145)) (lf 6375989279) (lf 3539277)) (node (node (lf 954862087519223940) (lf 9372026969911710318676) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2105535) (lf 130849266237462) (lf 2105535) (lf 2105535)) (lf 132507191861423) (lf 3359103)) (node (node (lf 270353) (lf 141303753916438) (lf 270353) (lf 270353)) (node (lf 61029271330831) (lf 15972810802) (lf 61029271330831) (lf 61029271330831)) (lf 2072701) (lf 6862900449926877265948)) (node (node (lf 16040452263) (lf 1056872) (lf 16040452263) (lf 16040452263)) (lf 135804116164807) (lf 3490073) (lf 8043600158137004769310))))) (node (node (node (node (node (lf 1161964990027087876) (lf 7600896314765679738910) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 131403384938639) (lf 1319028) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568621101254) (lf 3293467)) (node (node (lf 112711552966797) (lf 9372080992216517935150) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 891789696731103244) (lf 16711622837) (lf 16711622837)) (lf 14967070879) (lf 3162451)) (node (node (lf 47832447049751) (lf 9372062999808240975958) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515697) (lf 14093533206) (lf 1515697) (lf 1515697)) (lf 139654017433774) (lf 981870486714081308)) (node (node (lf 303139) (lf 10805788698) (lf 303139) (lf 303139)) (node (lf 131406606491847) (lf 135247849914418) (lf 131406606491847) (lf 131406606491847)) (lf 16980598973) (lf 8043492070646436053020))) (node (node (node (lf 11208302727) (lf 9372026940224896368670) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 141303753916532) (lf 16174686381) (lf 16174686381)) (lf 16711885013) (lf 3309863)) (node (node (lf 9961593105864873598986) (lf 9371846809433940754486) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16845889723) (lf 891789696731480076) (lf 16845889723) (lf 16845889723)) (lf 2105567) (lf 3539297)) (node (node (lf 32437673615371) (lf 1157503178686709768) (lf 32437673615371) (lf 32437673615371)) (node (lf 1630279) (lf 945840589646479386) (lf 1630279) (lf 1630279)) (lf 1675407238955171892) (lf 6862891436130552741904)) (node (node (lf 100617059360903) (lf 141298384650278) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 137452242026566) (lf 7583965201) (lf 7583965201)) (lf 2105599) (lf 9371765730346996776988))) (node (node (node (lf 110510650499207) (lf 8855256902879259574312) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339772796951) (lf 84671522357256) (lf 31339772796951) (lf 31339772796951)) (lf 1126021967399051474) (lf 3522871)) (node (node (lf 82209907429036952849072140) (lf 8855419042361449857082) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 7748326143371455447054) (lf 12685058221) (lf 12685058221)) (lf 66527500509225) (lf 3457393)) (node (node (lf 1286173) (lf 141296640360460) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 130849266237476) (lf 40136939708425) (lf 40136939708425)) (lf 1144050661371592886) (lf 5829873772398985314328)) (node (node (lf 101166882300070) (lf 1056818) (lf 101166882300070) (lf 101166882300070)) (node (lf 117661972979858) (lf 16509747316) (lf 117661972979858) (lf 117661972979858)) (lf 3482023) (lf 9150566931048665137180))) (node (node (node (lf 1812062219) (lf 9372080988917983051816) (lf 1812062219) (lf 1812062219)) (node (lf 3825655861) (lf 74773770567688) (lf 3825655861) (lf 3825655861)) (lf 16980353243) (lf 3211591)) (node (node (lf 10537345157) (lf 9372026965513663807564) (lf 10537345157) (lf 10537345157)) (node (lf 12819226783) (lf 10334978070) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 3506553)) (node (node (lf 52228882882575) (lf 17247387670) (lf 52228882882575) (lf 52228882882575)) (node (lf 1495245659191222340) (lf 130853024677926) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 68727732002875) (lf 8043618169236979400728)) (node (node (lf 1548461) (lf 141303753916484) (lf 1548461) (lf 1548461)) (lf 65426915254295) (lf 3457297) (lf 6862963501421172195358)))) (node (node (node (node (lf 9798992004) (lf 9150422816960100646942) (lf 9798992004) (lf 9798992004)) (node (lf 7583703087) (lf 16510099574) (lf 7583703087) (lf 7583703087)) (lf 5973401625) (lf 3490077)) (node (node (lf 918828892453707908) (lf 9371846808334429126708) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1531963) (lf 1125976880844029964) (lf 1531963) (lf 1531963)) (lf 778333) (lf 3293523)) (node (node (lf 1252047979033116695) (lf 9372026973210245202010) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 2105521) (lf 16509747222) (lf 2105521) (lf 2105521)) (lf 13577380161132323012656) (lf 1117002666804314147)) (node (node (lf 29140078338053) (lf 1157560354500165658) (lf 29140078338053) (lf 29140078338053)) (node (lf 999913480378695822) (lf 852036) (lf 999913480378695822) (lf 999913480378695822)) (lf 115457138711704186634616894) (lf 9371657643955939688476))) (node (node (node (lf 13356032135) (lf 8043555127638289121320) (lf 13356032135) (lf 13356032135)) (node (lf 11289668611578937106466) (lf 630578719186059272) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 1794139) (lf 3506473)) (node (node (lf 96217938927759) (lf 8855401025763917086774) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 7748524300655548481548) (lf 4094124077) (lf 4094124077)) (lf 2105565) (lf 3260771)) (node (node (lf 10404224882845128286218) (lf 1157533965012746248) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 118211393167559) (lf 115459056353306) (lf 118211393167559) (lf 118211393167559)) (lf 66528440148023) (lf 7526983229984559317008)) (node (node (lf 100067236438150) (lf 11141128230) (lf 100067236438150) (lf 100067236438150)) (node (lf 14027448465) (lf 14093713490) (lf 14027448465) (lf 14027448465)) (lf 3162371) (lf 8043618171436002656284))) (node (node (node (lf 110510650499205) (lf 9297996775047603634216) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633258023) (lf 9127100424) (lf 65424633258023) (lf 65424633258023)) (lf 1810525) (lf 3408193)) (node (node (lf 7674638256168252850316) (lf 9298239979323086733370) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341807) (lf 9529868302) (lf 4228341807) (lf 4228341807)) (lf 1621361843598065704) (lf 3178869)) (node (node (lf 10478164998020239958028) (lf 9530515470) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527527676485877768) (lf 15972810788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528440393833) (lf 6198817661073102192664)) (node (node (lf 101166882300040) (lf 135250735710258) (lf 101166882300040) (lf 101166882300040)) (lf 48933972369477) (lf 3211529) (lf 9372026939125384740892))) (node (node (node (lf 42334217674763) (lf 9298239971626505338924) (lf 42334217674763) (lf 42334217674763)) (node (lf 3825639465) (lf 891787500795248648) (lf 3825639465) (lf 3825639465)) (lf 6376087639) (lf 3342663)) (node (node (lf 14295474309) (lf 9371909873022863589454) (lf 14295474309) (lf 14295474309)) (node (lf 516145) (lf 135247849357334) (lf 516145) (lf 516145)) (lf 69826572574767) (lf 3375485)) (node (node (lf 999903581619609754) (lf 2105366) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 120960239378572) (lf 108856349327410) (lf 120960239378572) (lf 120960239378572)) (lf 140204713140411) (lf 9298239960631389061144)) (node (node (lf 61026049777679) (lf 108862456528966) (lf 61026049777679) (lf 61026049777679)) (lf 65427317907527) (lf 3277079) (lf 7379481342685233922078)))) (node (node (node (node (lf 4630585349) (lf 8043681222930297585694) (lf 4630585349) (lf 4630585349)) (node (lf 3288670225) (lf 16778272890) (lf 3288670225) (lf 3288670225)) (lf 8120901705) (lf 3195173)) (node (node (lf 43433863553039) (lf 9372026952319524274228) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576115739) (lf 76973598867468) (lf 34638576115739) (lf 34638576115739)) (lf 761937) (lf 3391835)) (node (node (lf 10330573028833030774792) (lf 9372063014101892137072) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 581699) (lf 135247850012694) (lf 581699) (lf 581699)) (lf 1153054011731607728) (lf 1144026463994478659)) (node (node (lf 10773132750418740527108) (lf 1318948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465225) (lf 16778215492) (lf 5436465225) (lf 5436465225)) (lf 9445881521099734106334) (lf 6862963500321660567580))) (node (node (node (lf 40133852209157) (lf 8855220874082240544808) (lf 40133852209157) (lf 40133852209157)) (node (lf 1482805) (lf 9076428662987640897544) (lf 1482805) (lf 1482805)) (lf 52232909905947) (lf 3162419)) (node (node (lf 927828394321764486) (lf 9150666024534118629430) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094074909) (lf 9396191244) (lf 4094074909) (lf 4094074909)) (lf 1777825) (lf 3211625)) (node (node (lf 102814874558611) (lf 17248092168) (lf 102814874558611) (lf 102814874558611)) (node (lf 117661570236615) (lf 91264028819492) (lf 117661570236615) (lf 117661570236615)) (lf 1684412239320891446) (lf 7379454313390888255504)) (node (node (lf 57727112241189) (lf 141298385092646) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399313) (lf 137453047332946) (lf 14027399313) (lf 14027399313)) (lf 3227907) (lf 9371783744745506291740))) (node (node (node (lf 110512261177481) (lf 9371846801737359360040) (lf 110512261177481) (lf 110512261177481)) (node (lf 93696104730989123407855654) (lf 891787497708077064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241820749) (lf 3522881)) (node (node (lf 1728659) (lf 9371864833728054919240) (lf 1728659) (lf 1728659)) (node (lf 4228243487) (lf 108861181181966) (lf 4228243487) (lf 4228243487)) (lf 1974445) (lf 3211639)) (node (node (lf 8117414157133615939724) (lf 88520216444942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 972891882211819656) (lf 91264028917798) (lf 972891882211819656) (lf 972891882211819656)) (lf 113643749955258445145505848) (lf 6715371531134182948888)) (node (node (lf 1523884) (lf 141300532297796) (lf 1523884) (lf 1523884)) (lf 64327135158341) (lf 3244301) (lf 6715371534432717832222))) (node (node (node (lf 42334217707533) (lf 9372080991117006307372) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639529) (lf 9127755784) (lf 8120639529) (lf 8120639529)) (lf 6376054863) (lf 3391821)) (node (node (lf 954848893111255172) (lf 8855419056655101018196) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1564861) (lf 135247849472022) (lf 1564861) (lf 1564861)) (lf 13503584176538449985582) (lf 3473789)) (node (node (lf 270367) (lf 130852689133590) (lf 270367) (lf 270367)) (node (lf 61029271330887) (lf 108859436351538) (lf 61029271330887) (lf 61029271330887)) (lf 1144052860663316666) (lf 6346391615862070296604)) (node (node (lf 131403519221927) (lf 17248698450) (lf 131403519221927) (lf 131403519221927)) (lf 135804250415303) (lf 3408153) (lf 6863008537417445982238)))) (node (node (node (node (lf 9463472261) (lf 8855419026968287068190) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 141303216980072) (lf 11879702673) (lf 11879702673)) (lf 14564384969) (lf 3162407)) (node (node (lf 43433863667727) (lf 8043618185729653817398) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091610) (lf 7748380185467472363532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 106390194915959185433296928) (lf 3440993)) (node (node (lf 17044376608779) (lf 10805583894) (lf 17044376608779) (lf 17044376608779)) (node (lf 11953868503918762827842) (lf 84670180261914) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 68727329169461) (lf 6715299469142098378768)) (node (node (lf 1324087979945549858) (lf 17247928356) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7583965261) (lf 13288407110) (lf 7583965261) (lf 7583965261)) (lf 1056895) (lf 8043564128240474112028))) (node (node (node (lf 40134926082057) (lf 8043591156435308150824) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136882) (lf 74771354271752) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 138003542139091) (lf 3326259)) (node (node (lf 1187857) (lf 9372080996614564446262) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 78069889155086) (lf 8389107741) (lf 8389107741)) (lf 194620672196642) (lf 3457387)) (node (node (lf 981871590655615122) (lf 141296371925000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1646665) (lf 135247849472036) (lf 1646665) (lf 1646665)) (lf 136905775308983) (lf 9371846788543219826704)) (node (node (lf 89464347826477860678565896) (lf 1157560355305472038) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1522263958689046594) (lf 16778215528) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3326211) (lf 8043708243428550230044))) (node (node (node (lf 7379454317793767399558) (lf 9150666016837537234984) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 104465954168998) (lf 1107960283043086344) (lf 104465954168998) (lf 104465954168998)) (lf 6241755165) (lf 3260741)) (node (node (lf 14295441555) (lf 9298276015816687157320) (lf 14295441555) (lf 14295441555)) (node (lf 12819325103) (lf 9530408974) (lf 12819325103) (lf 12819325103)) (lf 2072781) (lf 3342711)) (node (node (lf 52228882915351) (lf 10804822038) (lf 52228882915351) (lf 52228882915351)) (node (lf 118761216090248) (lf 91267250290726) (lf 118761216090248) (lf 118761216090248)) (lf 2056315) (lf 9297915701458217795608)) (node (node (lf 1351112876781576204) (lf 2105412) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 14832804051) (lf 3260687) (lf 8043537107742221467678))) (node (node (node (lf 81000834017453136196747268) (lf 9371846805035894243374) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416639129) (lf 78074720927756) (lf 12416639129) (lf 12416639129)) (lf 8523603999) (lf 3359055)) (node (node (lf 954862087519273092) (lf 9298276022413756923988) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1548473) (lf 7785185302) (lf 1548473) (lf 1548473)) (lf 140203773255855) (lf 3383707)) (node (node (lf 1319071) (lf 137449758998550) (lf 1319071) (lf 1319071)) (node (lf 12322848423588720590862) (lf 950322) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727732084829) (lf 7379409283991684235292)) (node (node (lf 16040583343) (lf 2105448) (lf 16040583343) (lf 16040583343)) (lf 135804653068487) (lf 3522841) (lf 8855256897381701435422))))))
set_option maxRecDepth 524288 in
private def p20549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x319e2d585a7097212d44f289f3143603f40108357127e0d1c4704a1b93e616ac2d380d718b6286c4bc83eb120d31962d585a701b6039c074889b0a3e318e00789f313ca12e425a8c6300960d5a631c5ab0b4e23841a28a2098c316ac2d3817902f61f4c3b980e91246147c44d46118dfe184262dc4b5094e035c2004c5781ae0aac22485729883169c2d585ad122e12e42538399074e23cc3a180ad071d0c6e2d485ad09ca0c7c18d85191415236e4f985a7096a129c06b8a1b080225e41f588da863716ac2d3830b0636279428f82c711350c6e2d585a7097212d418d835511c12fee08b88ad029d2f6e31c86d78dda1b5a4cac187031626522dcc5b9000d27c612880e493cf008400748e591160d3447249d181d6003a4dfc4c710c1268e26188568ed312e425a835f0b5a16ac2d387710ee6239c3b4499d807a24f24a2c5a90b4e16ac48d85ad123212e425a835f11c6130401d893c925f16ac2d485a7123614bc48448e9861e0c2c18282fd004e30f2473c4c11116278c472c34713e1235e2d584b509720d5c2d388e10ee6219401f888a917b16b42d585a7122e1dc443088dd098e00fc49e48bb93a22fec4df48b1849a0392453c1fb035517ae2e585ea912300e449e471797b612fa38ac4b9096a0c3c185804d18811aa635484be863f224411b88a70b5216b427281db0b4e1c5438b85ab11d223ac47384b9096a12bc458851911ca0f8445d854f0982235c1aa8be113ce0c7c4d148bb928a26744f1801918b522c645385ad0b4e1c5438b85ab11d222c44734891914e16a42d685a70e2a1c5c2d588e911d6239c448851b116122d606a800e9163251c2d485ad09ca076c4cf80191442279426084c3064231640c948ad8c121bcc2fb46c78b8e1b1a453c5a90b5a07a4272488b925e24ac1a2893c90971b2433a47a7861e0c2c0e3476581be003a2a9c0cb0aa317942e285f9022d0fbe5f1866481cb169c2d588bd0b5222fc25c84b51096288428c851b115a222c07280f318ae24f41f788a706aa10e6014800e87df16a42d388bf096a12bc2d588bd1096288428c88ad0a36222c07887a708c20afc2ce8545144615442a9892101da1d9462b81170bee170c37885830c1205342fd85c70cea17e42e2869f07c216b445d83a3069e127c1f7843911620f1445a4c578b4e16a445f85ab117a212c5108519115a146c44584b501da1d9425c830f061600c462b4c5f84360e9c28945858572161262ec6f30de1316e62d8324863f0c7c00e8c5b8cc618740cb4c598c36198634c8660909731642d385ad117616ac45e84c1114e130c42584b9096a0d7c0268051185531662d385ad117616ac45e84c1114e130c42585a9117e167425c84b5095e0c2c18283e106be090c456803100b2222c28c841308b21d9415c82731246161437d81170bff172c2ff4c5786be073c453803f1095196e25f865b18ab1bac3544c53895e0c4418280d502ad31460a6860f0b921be42c24c4f87861a36003868d0d8a16e22e6c6eb0b99305e31081a08c5318a460b832a989b09345ff4c3b81b2003a3cdcc3b05660abc3cd4c3b8f2e0af43da487987620d5a349cc3b029d0e4e25385a7072505c617e84a702e104de09b800e87b7127c34983da858b060416282dd0625193e32782f4902b035409e47ef902a025c04a87ee902b2054049887898970cc40074c4981aa03d21c9c5030725311e2e586a6988b068c12f4c3b893e1824379869c829730ec0a546938d3a1bcc34946a38b921a8c24f467b8d4a19ea37ec6ff0df917b637685ec98871bcc3204c41839a00bc1ae468b805e06ba301c1310d161b643014c3f85ba076261ec183186e12d418942c7858e090a0b6c17f02d930ee30782f50b9219522cac5950a0530e6017800e885310a461bc183023530d60538c33985e19a2618c2bf1851188e3118c2f8db21772616c5930a9530ae06b800e9853168423082f5029e193c613c6f30c11309617a86c70d92194a33fc6ff0cfd308e310819c98431aac25f4c1f8c4a17be36285ee8cdb1a6433645b78b6e001a60ecbf50c3d306e5f686028b7b001c2ddc5bd0b7517062e08628983318a41968c178b8219ba2dac5b5062e199c1964c11863230422edc6ed0bb52ffe0c48bff0341305633686990c4d304e2d685ab098a131c45b4c11865a0f0c607c6670dda1a22606c3250b63196c2d885af8b5e001a5fcc18917f118762e0861c87830c641e04c0b97c61a1a5efc00717be065a602c18918091a3e34c868e98131b143464621897e188437686aa980f0c641e182350d1e1a6431e4c0583de06825f3c1990b52169c2ba828f180227245f3824f17f52f9e0c48bff17cd300e0db819e97cf06245f3819e97df12fc5f78234980316ac2d3830b05fa097c2a24bff8c4216d431c8234845f062411781a117fb2f5431c4bfb849a25f25fcc24f04691abe35784be97ef18dc5fac6eb0c292fce5f88bef097d2fc611e82328bab1bac2ea4bef8d5e18ee362863a97db1b642db4beb808e03425f4c52f11e52f9e4cc81b713fd2f96016800e90bf16b42d585a710ca217c277883897c71bac32d4be18b56169c1fe854297bf185437585ae97bb00940074bdb8d562f66376866697af10042a146ad8db21ab25eac6ed0c412f4e2d685a703fa140a5e8c189034108c60c58230979f0c3c18581a3038d) (ReplayFast.packedGroup 6 0x25f2043c0870f961edc095878e810f021c4098123119903c6612851281cf01242d585a711aa130c4284087824a0484412404981ce03c402483110b4e16b425c84a7061e0bf404380250052033c4ac81730e82209c04a838f11e1021e02485a70b5a021c3e780e70042314c00740e78092169c2d680f1128e16a448c814d11ba039c07940f18b4e16b404387cf0b5224642d589170a32146c07840e78b4e16b425c830f062201240698741010e1f3c629893f007603043b8895901ce2f920a6c4b9096a0d7a043c0490b4e16b425c8311061e0c2c18282fd010e034c61e87410ee208fc18f8075124a00e40b88860810f16a42d385ad12320afc23085ab122e00c415c88fd010e05943b8841b0299059604385a90b4e16b41ec40878b5a169c253831105fa04740b788270246243c043877102ca282a15cc5a90b4e16b448c82bf08c216ac48b859d095e129c18882fd0a32104c28f811d02de209c091890f089a11242af83bb0b021bd42e282b88a3f169c2d585ad122e16a448c8519057e11840bc859d18a105360bc8279022e22b40a643d992320afc23081790b3a059462842b98d2a0f62043c5a70b5a0bf42538087062205bc41384b5095e040c48283c507c108fe02487d2810f021c2e186f10b52169c2d6891908c216ac48b859d0a3e154c44b40e382f2053a043c5a70b5a05e42d589170bee021c3b8841b04f2044a043c16512f1012602485a90b4e16b448c85ab122e154c44b851b12f101262d485a70b5a24642d589170aa6225c28d8647104e01243b88279083601ac2ce830b05fa040407282630a52155437185c30c12038c3e78151010d038e0bd84610e85021e2d385ab0b5a245c024877104f2106c2ce85a91232154c44b851b0c8e209c08080e506160bf413185290aaa1b8c2e186f10c820ae40118087060a08fc00780e3131623f422c85810abe0a742e447ef9312153c4c747bb82f62fea3d3c6e50bf11ba601188b48c8f021c011800f01aa3192321c023001d172e32882f48b930aac468455386160c14121444b838e016a063c5ad0b4e140a043c5a70b5616b448b80490ee209e420d806b0b522464063849708c211743e7831f010e020c438874104260cd401d803911ba1c54430433582f6154a18dc5f90dca1792063c049018e00b4012802b063503c647e80f1112d0c6e25c84b5061e0c2c0e6835d1179031e2d385ad00921dc425a84a706220bf40b9882712de040c4828335080e14a42d385ab0b5a245c024877104f2106c0bd806b0b5224642ce80f3018e00c447e81170ed217dc28d831a866b16b42d384b906220c3c19a8029066623c406888dd0e8200ec04a89268637225c2e180f10c121d0c3e741658b52169c2d689190b56245c28c851b11fa03b444b40db8dd209642e5864680971bfc3214049861e0c2c18282fd187a007c03585ad0b4e16a448c85ab122e036c00780490096319c022802510c20c6c413874104ee24844ba8955042e05940ad8c31131205443e740db862216a42d385ad123216ac48b859d095e129c17e80d501ae037c06e80db02de23f444b87cf104e116428c82b912461d0c4c5860f0246172448786f90896157c2c0476984f2155408b86e70e7f1a942fe40f3896a12e41ab80c70b5a16ac2d384af06220c3c07088dd11c223641f080d70f4e2484510851b111e03c407680f30f761da413c817110ae0864075873f01a603440358c31001e02a4055881905ae21fa3d3c4b50b4e12e41ab80e10b562384187830b039e0c6a3b9c4c513391d0e15f814e8b0b035c1e3451f8a361612070c8e51116275c1a489e2818f031c28c80e1096a12e41ab85ad0b4e0c3c185893f13ca27cc1a388dd0a3e073c42b451f89862882070c0e1018e146425c84b500420d5451089e513e60d1446d800e872727344dd830b05fa0e4c4bc40e1818e038401384b9096a0c2c17e83550a3e0c6c4ba89b70726272a28fc0270f4d0e4e12f88b081c3038406385190b5a169c25c84b5094e0c44187830b05fa0d5c068893f144225644f2834d06361cfc0e681a5072605cc3f7431b8b5a169c18d84c1137d0c6e2d685a7134623720b8c30f0616073a075c4c3112103860638519061e0c2c18282fd004a00ac61e84b509720d5c2d3830f0616073445e893f1376267c47381b510ad031e18d8459079a16b42d585a7122e31840758773082a0384004800d01ee31043e9806b010e020c0a888750e86085428f85ab0b4e167425c84a7062205c41c7882b11e611f404a849f018e171c350461185a2127c0b486110d35147e012802b0f4e235a070c5a70b5616b448b831b0972129c28f87d301c20e641d388f30e8603341c747d3897212bc1b74693893e179e2fc86e50d3d147e2d385ab0ee616b448b84b9096a0c44187835711c20e8c07080d30e8600ec44540e18b56169c03580230bce003c070889b0a3e286a2f3c5a70b561dcc20a8c6108b20f342ce84af094e1f4c07b82bf01aa035c62d86930892241c237891281d716ac2d38c630a3e226c06e80eb10ca003a2e3c5c70bcd2196187830b060a0bf461e85a70b56319c41584b9094e0094432838f11e5319e25a84a706220c2c17e8c37004a05ca432c5a70b5616b448b8045004a012c024874311c2219404a84c512a93196253831105fa05ba631cc65079a319c06e80eb18c5)) (q (ReplayFast.packedGroup 6 0xe3c1ab8a1909a20c5c19686670dda1aac4ca84be8bfb0c3c185830505fa07ec015805903560aac06c89e7039d14c60c58c0686b308ac2d585a7096a129c5eb422b84560e3c25c84b5094e0e344d885fd06ae284c203830b05fa098c29885ab0b4e0d621abc35712a117f618582fd04c617e60fd802b035d17de15481d884570664600822a8bd30aa42f3c5a90b4e15d2115cbe714321794509819905fa0c2c130858b045603922f2c38f1405046e130823f02350e3e2d685a70972129c280850304020e3a2e4c18b0b9117865ec86388bbb0a3c5ff45c9847a06422e2c6990bc1170e1f9832c8a6316ac2d3853117d20392298c52b0a6222aa2ddc54f0a6d160618b832d0a6e19ac2aac6c50db515462d685ab106a220c26188808a8f0c4425382fd02e50d661ac88ee866316ac19843a383d2075a1abc3a314050cc619883571072130441943a386f627b211ac18b04690ca618b8328841f12fc62a861482cb0bf41858261047e0e8c10781648a3f00841af45138b56169c02489130986217227bc4af094e113406c84468237046c01f84f68a23162c50944f78b52039408d8565116512662d685a9009224342b288c688b70c5c60c8bd0882f2f5432e441383162fba198c5ad0b560cc21d1c9c1144a0e8c10743d9862e062460b41a183420ee600385bb0c4d0e8e4e9824d13010e4e25f80070b761ac21adc1ed17fd0d66454852d11d908fe11f8963117609444d343578986131443e4331910a20dc263887a82cb059451142d7862e0cb415cc0070cce1bb42d9420f8b5a16ac1078c131146130c452423f917608ae127825512cd083e2d685ab108e2124260884283e318840cf41718b1613da0b2ca1f12ea272c2c589f0829f1acc25f411b8b52039444f8563114100fe2b68569007d03fe0c48c2280c3056c053800717da177202fc0610012017a07cc03b042601cc19a40f3823203ea076c3b904560342075c35909660d6a074c2bf0b05038607f800b01f1037e0be807508be053a06ec179057601cc0a74053800e306c097404d84f2106c24f85e7022500fe2d385a901c21dd4026803f004a16ac48d8311094e0bf401080dd001e227406f80d5120605bc28e839303f606ac02980b481c3013401f8025006202442d485a70b56246c024859d0622129c17e817b04f2106c08b85fd0bf21a9437286e70bca008400780d701aa05bc41681650a52155c26084c311c6219c15c80570e8a0e9c064403f8b4e16a425c830f062200fc0698745061612d408d89450ee900fe2d485a7062212e425a84a706160bf401180e10dd2003c06b811b02de05c43ba882d02ca14a401f835f11c500fe2d485a70b56246c20d827902f6013404880490b3a0c2c17e84c1007e155c43386e10dce1bfc35286350bfa044c08088bf188a097c4438199041e0b5c0f840e1809a16a42d384b9096a00b41ab80e111c50216314819e810705f413c841b0aa2032202cc1fb03b1013602680850b52169c2d5891b00b22f841984059809a25244ac85a90b4e12d425780f312a5013602680850b52169c2d5891b00920c44253830f06160bf404184c310ce073c02b80590e8a1dd40b9882d0126025444388f5179e0cbc11f4083809a16a42d38311096a0c2c041877501d2046a041c5a90b4e16ac48d841b010503a602680850b52169c18884a705fa008402a874502e625d4416815b012a262447a80d51895020e0758031010603a2075c5a90b4e16ac48d8049062212e4187830b01a2073c07540e98b52169c2d5891b04f22484024859d127a045c15c85fd0d4a1b2c289404d810a0c9c2d485a70b56246c02488e30746130420b83d9069e19d436485fb124201343ba8279022d01362d385a9009a227402485ab1236238c26083d912420e8c20b8085064e0d3c33986e50d3e167418884a705fa03b4074817312ea240c3ea882d02ce116c24f404d87b201242d485a70b56246c47184c1127a00844908a210746105c0428327069e19d436485fb009a09cc28e811712061d943ba43d98b52169c4718311097212d4187830b006203443a2803b02361dd2198c95912aa153c4ad4171925624fc2d485a7096a12bc49c80f387c20f5c48140858b4e16a425c830f0622021406881710e89021602485a70b5216ac48d80f30982238c25c84b506a9020e01885a90b4e16ac48d8049062212e41878499092e0e9c1cf874511d6033c02b8055010a020c03588670eea21dc3ea827705761eea15cc0490b52169c10c821b10ce015c3a240f3804216a42d384a705fa0c440b9882d009a25544ba815b116a2622026c0490b52169c2d5891b009a238c26089fe809b12e4253804d06620e3a026c5a90b4e23d402682b90e8a0c4425a84a706160bf408d81730eea20b404a892700721c54433404d81e601241cc85a70b520ae43a2821b02fa16ac48d859d0622129c17e8031009a05cc433882d0986025428880c90d960c7e35285e885730c4425c830f17d503ce2d485a7009216ac25a84a7061e0bf427384f1110e082447481a7005e1dd445f8545080e03ca075c74501d6219a11fc8bf0a8e03ca06ec0dd13a105c602485a90b4e12e425a830f0616073c1ae88670ee6238a0b2c5a90b4e16ac48d84b5094e0c2c17e840304c62424072852f020e25f2079c5a90b4e24bc0798908829b1a9430740f3820a) (q (ReplayFast.packedGroup 6 0xaf43428793107e1d74230827384e61442342c4c304ee1f143b584610a23106c3dd430f8b5a16ac2d4890b1222216441087c710da1db4449821905b60aec13886848237157c27b80c7061e0c2c1d18c5302361fbc2888499038e2f4c50144998b5a16ac2d48499007e158c46788d30986213a24cc5a90932222c261885b0aca2132445c5ab0b5224442b288c88fdf1fbc445411b86160bf42a381fb02351fbe2d38141010e1fbc4c5488b8b56169c489803f11a91c3e50580c70b5a16ac2d485a713be284c18a854f0e1e237c47089990aca158400e88c3097e0744330888b09c922460ed8192911f2f8c191488b86c20c82444c6c9065914ce2a78532910f056c0534879804230aa42fc30f05fa00b40178208906f031c2d685a90b4e13940e88574906b16a42d385728aa318f411a44ef83de0672198c0670b79059601489e6818f031c501822b04c2031c0b2830b061e00bc0d581cf0972129c19884ef07220ce402888b489df0c2c18781cf01aa0e3a198c1d90d1616a42d384af094e0c2c18282fd0556098c2b98be1089109860f481d482cb0cc411580c702ca26c40f7895082cb16b42d585a90b4e0c2c18282fd02ca150c1218261047e039427788af1172222443c88b682cb0764016830f0972129c17e8551106a034c05a816f005a0c3c25c80d3016a076418581c7096a12bc18285f70266090c0b28c3707c2038241ac1d9005a20d401088b482cb2f840b24835805a00842d485a7095e129c18282fd18ae003a2a8c02d097212d425382fd06be0cbc05e855101710cc611580c70972129c18782fd106a00b40ec81d503d20cc41b880bd01720ce40698551809e003c09d816e86630c3c18581c713fe16ac2d383310aa20cbc2a18999142626c4505854f036e217a41ac30f0616071c25c84a70722266441b88349077196c191483793fe06dc4d848358b5a169c41d883709da20d2442cc5d0ca11f2e3e584ce910709342094881803a064a43fc61717aa067a43ec1e906dd21ee1dc819e90f3146c2958a2690ef009c0d5487587de0ca2438c4ff0b350b260ab82c901f5219e231844c90cb111406c83c88997153c26546b383da1aca430c3e9065917862f0823090bb25d44b983128c9f31743274857848a06b2428c24f033d212612a819e908f0f8c41cc3cd078d20ce22280d9079516561288234840b08142ca482d8a9e133a415c3d70a4d209e12782308a47153c29148198aaa189238bc3ed0e2d1f561f4832a8fa70eb419c47cf877e1f2e19f83e306751ede1f1832c8f1f007c00747758c7616e23b9c28f17f11dc60f68bd08ed306e40cf476581ae0f7c1e4474597ea1ad22d8c5b106411d0e31d82348e830944372471784aa043a38ac2790c691ad60da86b48dff00542de46f38bda043a378c61305e91a7634e86dc8c93184c32446ed8d061952375c71706550176010805c8dcf007400a8a508dcb08f411846e3836a03fa370c537098e067a36dc34506551b661a4832a8da309140d881ac8d9f1a7425f46c9981e0efa362c0170b791b0e31e82308d8309f413146bf8766034235ec34706551ade51d801715d51ad600a81928d6709140d746b187c61ab61b8833c8d5708f4353c2310d4b2fdc0cb46a187ae0efa34fc151011d1a7634783be8d372f641954629877e302c19243a581aa18a20a5c179029503e61d280f8809b05ec02646998b461da2342c179185103ce01080f281d31684074465984fa3112192c3150649155e2d185568b1f167c2c745918b3e1642191c31506450c8618a83208327061c0c9432b862e0caa0cbc187032d06560c381948323061c0c840cb82fa032a08bc17b022d044e0bd8112822b05ec08a45838b42160a287c5a50a1d18ce32c86328c971a9434246138d4a184a003c64b000d18fe325863e8be7192c2f946078d32181a2f8c6990be1176634c85d88ba31a642e846578d92195a341c6c90d0519e636486788d2f1bcc34b46778de619da32ec6ff0cb901a637f80688d2b1b1436846058d8a18122ebc6d90bad19d637686b68b9f1bb42e746738dd61b3a333c6eb0d69134e36084d28cbb1af426946578d7e134a25fc6b1097d127e353849e8cab1a8424f46538d3e127a328c69d093d174e34d849e85eb195417a45bf8ca60bd2034c5d300d1001e2df80068b6716cc00345018b5a169c28043bf86320efa1e1c319078505a60bb8168819305f4064464d83162fc2119c18b0465067e0c4819e833706240cd419d83120672196c317065905ae0bb816a8c8f169462f462d884a21e2069c18501a503460c280d0819f061406741578302055a0b9c17f02e505be0bf816e8a2f16b428b455d8b5615722cdc5a70b35156e2d5855a8ab316ac2ac45998b4e16622cbc5a70b2d16262d4858881db061407641bd837a0bd432886e50c59190628483710a0918d617a849f188e195a314c1510285185632682f48c1f0bd432c86568c130e2c016833c8bfb062460145e7897e1ab4361406180ce01820b8c4d102e117960f681d8810b0c5c042438f804a279a1accbd90c2d02160c4808486af0a3c188c1db03ad08ae4f6822b0b56169c2a183e30a8a091418b838f062212e425382fd06b2179c600828f055205bc1c685e506ae0cb433386ed0c7208d44e445e583f600ac05e435986b208ac60085fd0bca16ac2d3854307c6) (ReplayFast.packedGroup 6 0x1a46ac20103b1234e0c4800687570cec1d5833c91a31cc421d8602902b0f3407e4649832e0d5c1194547803e2f7214fc3150a8d05a6168829f0c9205a2083c4b10952041c1dd8449088e06040bf82a9102916d62da8688919f18fc46148cd830a05fc40948c397a208d4342c1ed0d0922fe11b828f04651fbe0c2818103b61fba45ec1fd0a0922ee1f483eb12f522e61478c4c916f0a3c40a405f896e061425d818306aa017a352cc1d0325041e083817f030227d44a6806300ce250c4c380d9132e04f414789c5004606140c081830112076c22582371891112e00086a50465041e0c2817f020e02d441481ed02fe06044fa89ad12d6112c4a18065130e036409e828f1175112e1848185061a060c45b801f089522de0c28181132e26b40f68933036a067430f8bf5116e07443f748b783ae076c45b4107800200240158025005a22e408381d703b2076c0f689ad1266265c0da80e70325041e0c2817f0302261c0328943020e022245cc00d030205fc09e828f005622e40ea81ed135a25ac45dcc4d138922e60168025005606140bf810783b6074405d837106120c340e289ad126627ac4b58997116e06d40838616916f26b449986b5132d172e08987a70b9522d60ed81968eeb1dd411a488f911e1992421c3cd01c11d860bf81830fb604043ac4739830a060c421876100721ce2459c34d068a24b213fc27f0359225e1d7889685070a0c13d81ac90f30d342a7832310f2133a398c43b07851c8639881010e4110261bd834506510c6e13c841b022a0c6c06444058812128c20248b18742115c32948af84fa08740d181cc915b0c545c44425884a107419d48ab877e22a6605832290f3198435c47d390f21f4c28b4221844213f443c8886914b173402048a387d60efa450c151027922761af833a91372b3c44ccb7d06f62dca44bc21f0162033a44ac2e5187d21be174886e91270d34190488b801a0f2c1e4841d080d221e017833890f703040204879876a145a103c02b040e06ba439c153011d21c6017833c87530ea41c8428b8516073a437c48d10e121b61a2832290d707ec42cc02b10b20162161c1d905860752113c1f3044e0752431c1fd03a9217e0f382a38546075a42dc25b0625213e017884e90b306ac0ea82dd04fa088a427c1ab04fa076416e883190620762420c48b02e520fe2438172906f0b840b9483583ca075a418c1d50447088c1618312905f061c0c58b3c902700ac4094829830a05fc409c1fb01691fbe01180888fd30fac608474f836a06743a2c7450c3d041e0bf818317b22f54196819f020a041c3a747e78316061c4c944fd875a13f411085168fa30d1426683290cda1ae23e6c1fd03b11ef6087832d0be619ba3dac5930a8514be5ea8bd9065614bc0cf47958312093443d4777850215723b7c41d078a100a3b6c28b0ab91dae10a850e8ebf008c07a442d885a15723aec1fd04c11d0e0ea82df03ad1c3e232846b07911b46047808b044a0342358c0fd01ee0a1461b42c58bb617b405386b1021d00fe01f82c4897b00fc25e4313807e0c4a0f1c1e303a91a1614781d88a031404411465b82461ed2314c0630b79188600e832318b206522f4c3d70c51151e2a383248bcf1bf42c845ad8f7a206c09088c48b570364222813e8b531ddc3f481250fcd169e15481d68b3b06c426745538cea1b5c26786d10a6d151e0c3865a83e306240f8451f8372067228dc24d0461144e33083228a230a3c3a14501919604843e444f780ce221a052c5db0149083e0c3851b041e065225cc01d064105c62f38170896b0f5c19144af805e06b2253c6af093318ec118430f83da0752185c02302a2035407e430597a205640f680bc85fb06243108c0484ef009c007423f8ac6204a115c02f06750126294858e807f08fc50c89ff007e16ac2d485a7096a12bc4ef8a0b045627dc1f083d704ee012426088ff0ac62402024c5ad0b5201242b188fa84ef277c505822b13ee0f5c25784b507c208fc253844713fe00fc2d685ab11f2130447b422b845600fc4ff89df069a24dc139c02910f108fe11585a90b4e12e425784a7106e20d42ba82a917ce11241b789b10297008c09bc0d71871031e00e832480ab06dc0ce403f93fe031c2d585a700aa04dc41a814b0a8a2f3c01f8a188297015409b8835060a0bf415580550b4e16ac2d685a9018e074427284b9095e0dbc2a2830b05fa097c0d386e8826f08ac5f084af094e111c2f4844881cf30740ce405593be015450c8a1301ce27dc5f389b11332007450581370cc20c841b08836826f035c2a786b9099e06ec49b811b804e279a073c3bb097212bc2538837106a0dbc22480e585520e8a01fc499007d015638780c7097212d411580550a3e312c007850110bd00fe073803f0a25015e014878e80ab1c3c2af80c70b5a16a425c84b5095e0c2c17e800b001a13dc08d81d109ca154c1af836f026e022406680570a8e015413180e5035a08fa09bc00d00160c1417e81370555015603580310b5a16ac2d4859d0112015c02a830f0ac609cc431889910e624543e8882904320ad4137812305b6052a139c5a90a2209dc3ca875f1082115415d827284ef16b42d484c304ee22543b787cd056a106c22a87ba8a2316b42d48831098621ba187c5ad061e1a14288886b098620ba342c5ad0b522434261885a8a23)))) (q (q (ReplayFast.packedGroup 6 0xb440ba80bb01be0bd415784e10f31037e0c0804d0f5e05042d284d50f8902ee0c18181009a1d3413587a511d60bca024c0dd030201343d7814102fe1e1c09382d1030a1ca42808225091e117405d80df010e15dc0b582b10192178c14d86fd00910ac60c181810e9a061439487070fce00ec01985b113d10a6e0c0804d0f5e140415985a102fe1e1c16881830e9a12dc1848175063e0bd413c82958ab61fda0b5c0df0aee05fc0c08141044a02ec026878702b625fa06fc18102fe01343c381850e52037c3df816b012623a43cf416b809a060406f87bf0a02089422c87c102fe050422e85ad091e1ebc15985a101ba1e1c16881830e9a061439481750de21e9447587f704f216fc17a85c70c2603240b580310076040c3dc87c3065e18b206fc181009a140411284590f8205fc0a0845d0b5a123c3d782b30b4203743c382d103061d340c2872902ea025437887a511d61fdc13c85bf0b8e1a0c064803100761ee4316832706fd02ee280817f030201343c381850e521ebc0a084a905f6157c2b2857f01be021c3df8599012a255c10080ba844b060402687af0a020acc2d080dd02fe1e1c16881830e9a0614394814102ea08942b2808701be1efc04a847d0de21c543d288eb0fed037e2af84a905f605fc0c081410a0201343d78565010e166427384b70612037c2ae8294844b060402687af056616840bf878705a2060c3a68141096e0c240ba85830dde1bec37e860f04d609e43d287f711d6021c23f88f081bb060402687af02fe1e1c16881830e9a06143948141096e05d424e849707420e9c1cd85ad0f8a1efc26e84d90a021e6c06f85830df6183c135827901ba1e9206fc141095205fc0c082fb0abe159403ac08709f21662026c14102fe01343aa812101be01d411282ed053623bc3fb841b0562140447080e90dea1e9c08b8141009a04840bf81850e661d5406f8075044a0b3c3f882cd08be1ff2158c141009a1d5409080df00ea08940bf8181059e1fc416687fd030a1ccc15884d50f8a118423cc4e10b5111861d3807303be18c418f80cb08bf00c401c88af0fbd01d60c2817f028201340908733030216942d087c51046136426d881b011a01d448e40df830a05fc0a0804d02421ccc254818105f6084c106821b0b521fc43e284db01be08fe27d88e681bf06140bf8141009a0484399821b0f8a060410985a909ba206c26d88e10a020ac411f80e90df2053406f422582fe0504026812105621d540ba8181060612c41128491081e106c40e87f70a7623d4043860f11e6157c2c488dc844b05fc0a0804d02421d540c0822504d609e43fe87f711d6021c179850111c2237407486ef0dfa117c23c881d0a7e23b222fc58f0a5223b2179c30309620bc62bd8588844b06140bf8141009a048439982b10eaa12dc0ba84bb05ea1cfc47b881705e6045a07cc4fb0a2d01360c18767096e013413582790f4203763bb87f6809b061439e804d10d2084c11281830ece05040ba80f90936125420d80dd0fee053447c82f481f3061439e804d10d201cc10981830ece12dc25d80f911820bc424b833505e700c41af42f1830a1cf40c18767009a21a40398213044a05fc4058141096e05d406e87bb0c16053401c87a7109a044c3b6815d0fee168c17a42bf896e0c242ae404d857e140423081850e7a013446384dd118a0e8403a82b7030a1cf415f8501009a231c26e88c5044a183406f404d8b42061439e81830ece05fc4058141096e0c240ba804d0aba1fda15fc225030a1cf426d84e3118e231403a845f057e183407142bf830a1cf41d382b78cf20da2112c14105e20bcc15d8149056e0afc434888d1196136c463881f030a1cf41d381830ece12dc19a841b044a1fda40fc1850e7a060c3b38309061a00c401c81cf109903c610d83a701e11f160bf81810f8a048440f47f782821fdc4644501828205fc0c085008fef05fc0c088208f4305040bf8181113e1fdc09187a08aa7153c2a948e989fe23a20a0c17f030205044c348fd87fa0f2a412c21b0a1d1c5620d87148ad3162c29c423f847e15a42b28824847f08fc40548fb98ba160a2e5c5ff022d0e360bf832f100613044fd4163895212ec1c683fd13e9013610d841b04f20afc026816302be172a026c2bf08c20e9c10d841b04f218d40ae804c91f305fc405818105b60b5404388eb113d23de39f841911c923d625b817f04ea1db43ef48f3896e0c2438088f18b1e14a42ad453b896e0c2429d855a91df05fc0c082cd05a61ff4475808691db12dc184855a91d712dc184853d0ab523a625482fb11cf15e42cc48e58076045a421c1810306210a471c03106b91f260bf8181025604942b4878c8f8f06140bf872d043620323d9c17f0302203c09187b28cb705fc0c0865a8ea706140bf872d074e0e6c40684f9100d1d2e0bf818103061d2c0918752852b06140ba818103061ebc3e487c70e521d343e282950536168413c821b074e183c366850e90431f1c090882091c3048423088228eab05fc0c081830eaa04843a648df8b8e16fa378c10104d61bc40b548dd82fe06042b685650a0120460bf81810ac6196e32d881091b7234c337832887630d7c1da83b109c922761d5889c82ef05ec0bb83eb02151bae18b83450dd504d609a88d988d2055a0b7c48b02dd0896143855c81a7089406948d780ce) (ReplayFast.packedGroup 6 0x57e18b85c2828300ac453412583960c1c0e4412380461a7a08ac86b040d03e6240876e81e30b9432c404d85c60132074c3171159037e215876c81930a3421640bb8a5e133a043c017069a0c8a041c345097101d617c830704bd01c62338588809b15c42428598809312a40bf818105f605040248071024a04ac041808700ea0134247849308e21e0c05d878d0566160c37b86c711ce06040c2817f0e46139c27c88250f1102ee27081d680eb0c0c258855f0b121f22026c17f030205040418087009a01240388125030604ac3a3841b030a1c8c2d184a902ea0bec05d82eb059e1de406480750f1a160c37c86a3074e08fc3c44075809a168c0a0804900e20494095817f030606043a3841b01760bac06480750c660bbc0c2872301be1e0423c807703bd037e27181d6819305fc0c080de817705fc0c08141009a01240388125030604ac3a3841b0b4602ec06485a9055e01d406fc45308a21e3426f878080eb1bec0bf81750302127c2c180750f1903260c0818502fe1c8c0ba80c9093e0e841d3878109ba1e22064c17f0302037a05dc04d02820124038812502fe060c0c0812b0e8e09e40c287230b4605d406485a90176037e22984510f1a138c3c040bb828206040bf804900e204ac0ba804d0b4604940c2872303061d1c13c80c90b5202ec270878c81930abc109860e817701340a0804900e204940bf8183030204ac3a382790836061439185a302ea0acc2c1860f0df2086c10986a30f1216a41d084dd0f01020e0268141009201c4092817f03060604095874704f2106c0c287230b4605d42b6847305a6020c3c684530566160c37c86fb0d46183c1d083a704261e043c484dd0b51020e03882d3009211cc2b6804d028204940bf8183030204ac3a38279030a1c8c2d184b702ea12ec04184510f02136427187890b52086c15780f10c1e1304380877f0b22163c276852b06aa1e0c1978784810705040248071024a04ac03a82d308e615b4026817f030606043a3841b0b460c240ba82fb0ba61bf42c785290a5a098c3bd4075830206140bf872307420e9c3c084d90f1101c6026814100921d2c13c841b0b4606140ba818101d211d4091872700ea1ec410d83a700e21e5c04180bb08a6114432d84e30f55020e024814101d2048c0c0874b030a0322038c049028203a4091874b01f2050402480e9024606040c2872700ea1ec41d3821b0e0a04a4026874b04f2106c3f3817f010602440ad8093012a04543ce87ad0bf6037c2e386c7010e032c28784e900e20e4a041c18503021c9c1d3821b010503e60c2818101931c9c25b84bb01f101d60c08049028203a40918475009a1d2c20d85a302ea058403a87910192127c2ff874b04f2106c184830d02c6045a07cc03100760d7c3d440c980920504074812303020614393804d0e9609e42d1817f07420e6c3d587ad09ba1e5c0af8213010e0b6c0b580f880eb0504024812302c206140c0872708ea01343a582790836168c254817f02ea0bec06483a107361eac3d684d90cb6085c2af856300e9085e0918181030a1c9c0ba874b08ea058406483a10f56136432d84dd0f3600e410b80f90b06057437a87a7022905860c0845308a2196c26c87aa819300e410b80bb8176127c2f580c881f306140c0872702ea125c1d087ab09ba13643cd865b0c1e1bec2c140e9809a0504024874b04f2106c0c2817f03021cb43be845501f21f6401c816101d20e841d38805101a13742d482bb00e61eea0b0c17f01f21f640c2872d009a01240a084a905f605841d083a70ea62014406859909b215e20b0c74b02fe0614396803903021df422a82790836168c0ba85cb0d9a127c238880702c2057c40641618986191a07cc17f030a1cb40a0818109760c340b087c7042608342d487ed09ba20141d080f901d10586024817f03021df422a81850e5a01340a0874b04f2168c0ba8161010e05ac07483a1074e0e6c402880d100e137426c84fd0b52196c3f682bb0b060b6432740e9828201240bf8181010e05ac239877d08aa01343a5841b0b4605d418184b10d461be407482f10cb505ae18184b10abe16244084161809205fc0c0877d08aa01340a0874b04f2106c2d1816102fe061439684b702ea12ec186816b101a145c0af84e70ea613ec40385d3093e1fb433f85ff0b96025c1c188e500620c9c1ae880282d70c240ba830d074e127c2e581638062073a0b0c17f028201243a5804d09520bec249843708e211bc403880902be20340b081630b3505860bf81850e5a09e420d84b70976139c1c688250d961b3447b85cb11c6200a0afc4bb061a13e428b404d82820124026812502fe048c15f880e809b01240a084b7061215740bf81810f6604ac3c54049828206140c0804d0f5e1ca4024821304361e6426b87c48177056c0b08693022901260c0804d009202ec048817f0f0e061439480930f3e02543df82f301bf12a425d84ff072102ee0248303096202ec2af858881bb00cc1c940bb83060604026874d030a1ca405d80390f2600c4184830d039d02ee25b830901760a540c08185009a1ca406e817f0f0e060c3a6830905f60c6c08082630f4902ee0c08185009a1ca406e80c90bc61bf418f87af02fe1e1c16881830e9a050429480bb0fee0c6c080810302be1e943e1858f0a82021a05dc049030201343d7817f0f0e)) (q (ReplayFast.packedGroup 6 0x8f4006861b0c7a15fc326460f81aa2ca2305c0d71719174e12684df0ba6162431286910be218ec1e185fb821e04ac11a45e387ae08fa297c1390c6d138606b8b0689ab03542fd41f781aa2cca026c1f7003a13540268b5089bb0d141b644d583ee006c00e84d509ba0d14270859101aa035c58d44e189c22a0226ec0d51639135626e8a9683ef035406b81f709aa2cbc5838607176608f42b6851b0c1e14bc3058ab089ab035c5d741f783ee0d1426a83d70aee16b4330853115d913560c580d516662c342ff82b900ce2da428a8ade85730c5c15c836c83ef2eec1eb8b0911461a3c2988b4c809b0074000860d0c0e0f5c57688a307d61a24348804d0bc62ce2026c997064e14540fb804d169e0dec26a460f96ca2d8c2d48af08c1b007400d8a948c1727d418b851503ee2b645d882070cde1022303c0d7169517fe1f5818b062e09342e985890d2217c42de83c30252043a2fdc0d7165d17ae33080828bc709342e9c5c1119d172e2de85308b930dc43db452f803a061c18b85bd00ca018c06a8ac70a2a14ba2e3c5bd0a35170e2c9857a8b7f06dc35280548b6b0f5c45145b180ca001a1f7c18b062e0fba2d6c36d181e228a2d4c3450b230fac1eb86c906d9163e12685898c4e18f4461457f84620a3c12281d7035a076c0d885c88aef0f5c436457180ca16f22b6c31b17fa137a2b2c1310c0e18f22b1c63d0465156e18b837b03de018229dc24d0a7515063138bd08a7f199c267453b83120c5c15fc2bf029d14c611e851a8a5f2c9c57484231645055611e8154884708f4211452d849a14ae0da887f0329146e30d863d0c91028e033847902b6028a28ac00d098d0cc618b83308a1f06dc30d86270a03064c187805489bf06dc26f41f7801a07dc0fe84fd835e09f40d544fb8de618e226ac15b09a913e618b88d689db07b445c40a39866028a271c5930a05138600686e915c9137e126819e89bb00343748b1e89b7096c0d744d5801a176c2f684d489b3042c087826b022d135605386b3021d13061f584c106d9131e41481fb10b217e2261c61d0c7e1922178c1bb05e1049e34485310bda049c08744c1981e0f0a1c1c34707ae0e0a256c347065112561a28875010511e61f5832c88eb08040ea446987d616d445143ef8d1a228a1c1c32307de0db61f5832a834b07f40d740c9819201340d2838286230db425e42878906219a0d2c02f034909ee1f18870834b0a0c1d182c1048503ae0a880f6811f12b423586d0811b022435f808e809b0324046827b01ae0c441e683c90eba0e8c13082c10c86009c0d2824301d62b24143804d15ae2b8456f8adb14720d142a781bb10a90c461888ad685db0d34176431184f6035c11b8ac90c86009c56d8a39068a0bb60dd862085d706040c2808884f7115423a41a797ea0a3c18881968273007423c40ed8506090a046c0c905da0bac56583cd15920074046823703d209843a1829f04860c1c143827b041211cc56781a715c1023606b83c7079212040f483a3058201c4046844d0272090c011828501ed0236387846909ca023c046801f01d9108e126815485db115417541a7849e055611886a70c72076c5ea877103a9052e1a3862081930bb40a580c9005e0be422a40fd8e822f6c2dd40c990860f3424a8023061603f4179815502a6032422a858507921204211844d097a069c20344a78cde0caa24ac0d708a90796011815303ca02220fbc00d092e07f414a81af03b20b74189414b85da12540a581f685ff0bdc18082ff04c6073c0d6420587ea10941e341f7892a0bb406b8ac904c2190c01381a501d62b5c56f8acf15b628e411e8345037620f20d3c1f7009b0e8c1308643009a069c2a241f78a2a164c10285030a8a07dc42d449f8626096c0e181ac82e70b9c0b9449d8306060407a449b843e03420d4c235036209140d44499832a126430c449783fa0b0a24ac2ed08ea2b6456f802f15920074567848f847a123c249c6630c3a18fc22c449183fa0582247c02f003a031c1918361067e08ac19c83e3091e1a1c1df448f97ea19cc0ca81970a4e06c40ed857d035613f42724485847a116223acad915922b5c23a8ac088ff0a3c1d14475803a228c23a8ada88f32fd45f18673032a0c8c263852488eb0d1445444738b261512230c61b0c7a116622c819488bf065c1ab864c88b306c442b823081ff061c0a7861d036a1ad418780fe85d72b241758aca85db2b2c5648adf0746098414781ed05da2b3a175c2eb15ad114e0db845288ab2b7c1eb8ad888a709540cf88190b7510b611e882685e7008c07d42eb95b60bcc175442990ea0c8a1d0c1b50d6a0674187c1db061d0e0e1c18ac8871b118c25e438387460a3c00e8adf15962b6c0db8acf047a06541aacbf50c6e193218fc5ed02190c6e11e851a85f3035c32142f383da0982178c19505df147426742ed8c9a2ffc31c824d17aa015456142eb803a0d1402a841706450b6e12688c285b3058c0a742d1868a20ea167c1b7068a188215fc5c108260aee3428bd085630f8c122854d0a910a8e3a182aa853f0794151429b81ea10a407e429583c207d40ea417b82f61bc2146c01710f109e60c584a6847f0c6436742258316313a10bc18717e5084e016888a840f062c46b41cb82fa22c20e4c01d053d05d60c386fe82d705ec34c4163862e234a0b0c84f0d15) (q (ReplayFast.packedGroup 6 0x2ada1eac3d5173e2e942e98ba287ab2d241ea8b9f00ce172c5d143d587aa00ac56b41a183160682105c24d04150f565a48423174505061a681bb10f500ae01581fb1052136c0a04241836e1972029c18b00ce16e431d85ef079a056c029420b89be06dc312865d0c760f520e9cb5305c22ce20dfc18b0b8d049e01584c6822f0c540938017003a0fac12686ff0c4e18f45e8819f046a08c4105829104de06fc317862b0e7e310c12085b50b221a241a181168257076c14781d2824f0fac126812b024e04b40948630825709341f5818b0b720894095816e83ef04b409485f30c7e08cc08580fb846e044407d40538276014c0fb82328a37062c2fa448f805e146a187c1b50c7218dc5ea8bf503360c3c35a42e184a2062c17086270c7a2f443428594856300bc00e83d7091d080e1eb823d0a4a0efc1588230828305040fd82031061108e2118b608e53093459c4727862a006c032816e8acb056c12685648e2f190c55d46cd87d20c7e00e88aa822f045c18f431d87d60c5412884fb063a1bfc260836d0c7a19ac2ca812b8bde04ac08744fb87d609443668127025a04a427d8594824f0fac09383c28e2b20bc2d84707868a223c26e470583e6078a22ac18908a913ce2798538810b0d140db80848407097410181ae8e030fa41df4513868a144c28746ff8cda1a3c1b6831d114516c618a801b0b611b062fc8141112a1b0237ec3a304c207a416f8873055514062e085008df72f545fa850085c30b842de46f996aa13445a746f580c62a8a0f3c1e70542075a2cbc4890b2d1bce0ed86838d06075a2b8c3150ae10aee15d8bf88de306dc58446ef8c3a22440eb42e187da17c434782e08d9f0f5c11e84c30cb51b361f68251031616e411285ef0c76043c09585948aab13442aa43b987723012364c24f18091b160ad82c48d7f13445d846ad80ce2b6234ec3150d8904c60ad813086b709341ad4693883605aa0b7c18b02dd19661eb86588cff1984043467996221344585465d90fe064a324c1db03da16fa280c1b70a010b8617087168ad3019c0ad85690b7117d621d829d0277019c0ad813b0b710d6e0c5806706b515c600d85708ad317bc08745558d5e15542b445d387ae19fa29dcb7d138a124215fc189057d0b8e171859a8a3720a40fd8160834309340d040c3809a030c580851b01862bca1c4c187036e0e2228dc53b0ba6030c28d8aec8ba7030c586453b8186138228dc01d0a3514562cc854a88ab16f42c740c381ae030a1adc5bd0b1108be130835b074505be126877481bf0cec06f8548817b02f40b740c3845e030c5a5436b803a1152188c36b062108be06185f50ba608f400e822f01ae030c18a801d0ba6192429d8b630a2a2b62324c0c309a914ee033853a845f093435581db03ae075414781ed045d174e06b85d28c070ff46164389877213ba1c2c389070a12f22e9c0c31765172e1eb801d030e0c5411e86be89db0e8c27682608b53119c22445658aca08d224fc131051e1f3222ac1870d250e1e1ff83870679030e0618001003a005c3068b51169a293c1eb80d5167a2c6433f8b5308aa2b2428a8261074613b459c445582b6265c0068261074607b41478603189a10ec5aa8b3910be0b6e0f9849e818719e4061845515922d441eb865d0c7e170459e851505b62ce222ac6790186115428a85a907ae197430e85c1077a2dec5ac81b700aa0c3c44045a997762dfc2d48b688a370f5c28d445587762b3c22a8adf0a3719741dec23d098507de11b8147077a0384088810a8187030c5a883d70cf220bc34e85ca8187030c0c386790cba1a7430e863f0ba6192411e81f6818719e418a83d7079e0f4c5dd818701aa2ccc03385bd0a1e16dc61785b302b600345bf8a07140a28245b4851b02c208e411d81ed03fa018405082c517820df41ba824b045a194431a8053184e030c071417189a205c233cc04d0d5a2d2433c8b9f0b522dca356c6ad062a01345b98b4917462e7c1eb823d0a7604e40318637155a1b1e23f864c8d7f04e42d746ad809a1a9600e8b488d3f019453f4679809a19e224fc1f9093d1a7618a88d70cb91a661f186ad014d1a4e18a83928d1b0c54606413b8c0a04c205ec00d11aa08041c5813b017914c633085308d0707541adc28f06b519fe1f682510d3a16ea33ccad70a2a2d8232ec00d0cb5180e30183c08cb71a4433186598f9e0c8a309c24d18090b8609483c282df00341c588d50c12080405e82e102dd16a60db824d09be187c3128bf50c7622041eac357046901361ea804d15e50f561ea804d16fe2dc42d48b7a8bd30fac2f445f581ae2de22e9c0d516490f5606b8b79009b01341ea8b428b97035458c457f8cf219521eac04d07aa2bea29dc18b0b950f5602683d50c1513d61b880bc87ab174c1f5804d0c1e0f545ae85ff0636093429d80150c7218f45ec85ed17aa1a3c1958479021a2f440cf88a30e62104413a811709ea19742fa43d58ba60fac026860f062e00342bf85c50be21a3c0bb88a307860f541e884370cb2019c0ad8175021e042c1228247022e06bc3d381ed03fa029c1b9837b0c25196628a8ad08ba701342e9860e8c9f0934323c4df0c5b2ff411a45d397760fac2e98b690a2a2b7c1f5800d00ce056c31681d9035e0a3c122863189f608d2316c1ed03fa2f041bd8c3508f1184e50086528aff) (ReplayFast.packedGroup 6 0x26b40c2817f102624cc019802d016a02dc1798309061a07340f68035006e2714184818502fe0bec0c1824d04be1d5c3eb8735020600ec422832f0e7100de1848303061a0bec42e895f002a1fbc2df403592d627ec4a181ed0026265c2df81db06b62712019c11f12be24cc4f5830d05f60c24181811f10ba0d240c28035006e05fc40981cd12c206e439b84bb007a145c429821b03061d6401987db12ee247c048850f0cda097c19583290b5a11ec278817b01ce0ad42df411f83be24cc0c2817f102600dc18482fb04be0c2418681cd0b5a0bcc3b0403d8402164c16281d4806f12dc25d835c806b24cc4f5818502fe204c25b84a9080e00d4313863d0dba00dc01e855b134a09444de403d806e157c0c2817f10260c2417d82650122060401e828f03b223540f68bd1134a26f44dc83f30a7208c43fd87a30b1a0ab40908168807b0c2417d8265007a08d44e7403d830a060c1f985950e761d8c4d28039033d00de0c2817f102625ec4b0803717a207b40ec877312c900de0c2817f102600da01ac18502fe204c499866d006a047c1958037061206140bf830d03061c8401d803d038a1d6a08fc03707e615544de403792f625841278964806b19b40c2817f10260c2417d8265006a06140c1873b0ec600ec19540358cda06140bf881306120bec13283170952060408f85ab006e00d41948371016e084c083831f002e16e41f98968823f22ec2ab8970806f25741f9898c806b0c5c0c2817f0302060c01b871f0e921d4401a811f063d00de18b818502fe060401b803b063e1c9408f872a8a830c7c2a045bd80ce0b522dcc015134116de5e88c15065516ce5ea842a85e716cc17989b48b6706d40dc899a8ad30c642b445b197b20e9a2d7c01d032915a62b483c28b5b12dc18484bb061a0d740e68738894f0c5c25345a9863e1b0a2c8c69b0c7115ee00a81b50ae313e40ca414b87ae052a2b4c0070d21157613d816a894f001c2534449801612a40bf81810962012409e84488aaf0fac1f98a1c83bf155c0ef89d48ab7093412a89ce8aaf077c4f083491251155612689ce8a070ca4003866e89f712a40bf8181096204fc09e82a9088d13e618f861a89b320bc31442d5905e0b5226bc82f0bc5131e4178554898320bc2b842d9905e0b6225fc82f0ad1125641788d688db20bc5ef4331905e0cc221ec82f09f10ae641782b882ef20bc0bb443b905e1baa06ec82f01b90e4e4178392847f20bc11f4171905e05c2215c82f0b65107e41785ae883b20bc2db4405905e16e20a7c82f029d0f5641786ae877b20bc35443b9905e12fa1d3c82f18410c7e41785bc800f20bc0034061905e018216bc82f05ad0c76417869c827720bc09d430f897612c443e42f3837606e44c84215905e1a320efc8b312760d1c4f740db81b6155a096c6510d2e10f2037c1b7003a0d1424a87d1065210a4332845717ea065415a812d00de0e7c10a83690cfa18cc0ef42d5863216f2168c6d717aa2f641f4824f0dc21f5205ec0bd001d039e00a81b501ce0652098c067026107fe0ff83bc844f089c281426f96c62db421d8b20844b1014201841f06710836156820c82af11b40ab420d84de18520fbc42b0ab102b604583af015a1b420c3c01d030e0c5416841d388c6107424084bc837f0f5c18f41898312018c1dc419b82a202320bdc2d502f5062e0c4855a82ef0c5c2de416b86320892096c31711b504564668114825309340da830f046a0a3c0ec81d703da076c3a2819a822f056409e40fb850a090a051c10d01f608c2029c1d307d6062c061831500a60d1426e85ad0b22130433286690cd619bc1e983cf063a10dc3338c2f0bde18ec2d885fb048a091c08b81290002007400b80a30bf22b22094c3eb098217ec12285ad079a062c15c88d7025204b40858233022208dc2fc82f314fd045e0e983eb00a60d1426084dd0cd617bc31d85fb049a062c33785b10b5a0f340618b39153a007401181f70571014e029801d1699014e08b81d307d6062c18a8b4d02d62b6c033856907de014c11681be82d713ec0158bbc822f074c08b8b64814705dc1f5815b0146042c26c837302d61e9c26485a50ca5028e1f5815b0146029c085820d02d60cd41d384c883a70f540e98011018630e41ea81d3018600440078029002e007400d8a4909da28aa233c1fd03550f5635281d2877b07d4189435b849a1a0a0e9c1d307a90b862d48574858b135c28141d383a600bc18a82e1040e196c1eb818b00ce16f431e85af17ea16cc0ad802f16a21164029822d051e179416242e183a6049c56f82b11591074e1ad81d316ca2dac2e98b6883a70d6c18a82e1177a0ef414781d903ae07b40ed85bf03a50ef6126864716a50d6e18a83bd0a36019c1dd846706b62da42e58b3886b70c541ad44678316019c2d98bd5023a2d945df824d02de30142b4828f17720f8c2c987b5185a15ec2ba828108ce15742518448877b030c1de828f098e171c56581d903ae07b40ed85bf1591171e01681d903ae07b40ed85c716721b3c5b445c781860c540d085bf00ca190c54a44c796ca09340eb81db169a19740da842382ca29ca1dec0c30b8e0ef4565824d0e4e08d453f863900ae2f543b48a38877b00b421183d70cb618fc1de84c68b8f030c5b28adb0e4e136e01686431565131e394823488472da41268727045e))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc1b8833681c7093c15d40dd86ee05a2058c28904fd029e06b84830912030c05380b116b9029e061804d014e2d0424e8af8814f029c06180dd168e029c0618afd0ada2e6a06ec4a9070a032c06180e316862e5430780dd036e093c42483ed02b60702071c00d0186035430780e3051e0a741708b9681c7030c5a1864f01bb030c57d40cb81862e32058c199014e030c13e8b90814f035c0618b8d01aa029c0618b28814f120c05380c31685029e0618afb091212f42548385097612dc18c800d014e06c40d68245070e0e040c686390461029e08e84bb001a0c6425e84a9070a056c03384b709ce032c31c83a7085602c400a824503461b940d5840f05ca05b43f084eb09d21f7405387e50bbe21bc2f785290a7a042434987e28197056c033800d0bb617b433a83810142029c123839b06e20ce419e833f07c61334267810b0a1a13ac20d839301ba006419a40b189ce12ec25b800d035e088418c84a9070a056c0338639074e10ac00a80190162091c12584a9070a0c64033842b0032180427384bb096e088408e815b03f205b4065823b031e08b4098812f086605e4071814d02fa1fac0e8880c82fb169428682f4819718e430b823306ae0642058c11d046a08c41488297047207e40b687ff0b4a143428584e909d620043fc80b10e5605f446f80ca8347068c08144bd897612dc0f681028977122406184bb16ba030c57d80c3090615b45a144bb81aa12dc25483850186003425d81ef15fe2cac126858f00ce056c0e185c50d3112ee0618b5e896f030c0268b888953122406184a915f612dc5a144a9818601345a084a9091112de24180c3091e2d74258c56d172512a6061804d15f2120c061804d024e2d6c24ec56d1715124600a8a3e891b1874280448981862dc21c3c00d00ce1222170c3870b260b842e14489870210aa241c0c3171d11ee11e844c8693153c3e585ba81770d240dc86750175109600a852a838b118c21281c4889b06ec00a819488930c5c28140b3888a02ca1c1c317070502f601680bc88770c6428d41c5805e0712188c0d5062102260118088816312340584205803a0812113c01d064507ce0f98226864b0e2c19242f1802a0bc216cc31705b1103e11082ac86bb0fac21d427d843e2d720bfc35d02fd087e0068107834a07f443181ab09fa041c0ec4209843e1d0c1044125839e049413e868a839b11c40e64401951a0934552424384860a6a0e6c1cd08a21bb21c6c45d0b4a22142c14105881e0412171c48905c50e160618ad087070dec26885b1065909761fe833684b7097412d80b4858b198c162438180ce1b121b7c6610d1e1962192c02d06710ab601781aa8113054404440b3855a0aa42fb800f028a02cc173407f8baa2f8c03f8325028e2052173c2e71081095e35186350c8a08ec12b42d38b3e0b4c2f3820c86bb1294259840086770c641de431d86f611a2024c31900910c4e1a284a6862305443af430f868a0b1436d430d891620da184c04d001d0c0e1f48581065a222428e85e0860316ec08782fd8be61b7a17dc017003a293a0e9c34503a50bce12a81c285d7002c00482e987fa01e2135c33d0756120c231842501cd099626883b8820b09ac082811281630ebc44b80b1043e13fc1748264814717bc31d80a285bf019c0ad83eb11a102c6058849a812f025c0ce42dd8b4e19242fb42db827e20dc0a142c98cfe143a162c3e310720c8a156c865088a0aa4077814284870c041838242855706dc2d740ad801202b203cc07907950a1e58783fd1601034616480f6812f025c02040ad82a202b2023c3b7008e0342132c5990b36082414f8121804e0482067c21f019d097e2418390820f0b74083422385560b7c130421b87f60f2a109c01d0a25081600b801b145507fe5868aed047a2bca0efcaf715de08f458b41d38b620ca20e6c3950701071e241833c838b21c41d5848301cd070e5e881c1983e043a0c2c4d105f9060e0e081c3016906061e38287079500ce01981fe82ff00cc0e9417b80660c420b0c0330921048601982da823f00cc1c241078066088a081c03302c1039e01984bc816b00cc189407980660cf424183ab078e08141c64077802e0e0a039c6dd0d72153c03984e9099613240d8833f095e08ac12283e30b7501ce2a7802f0dba1ae4299853507c6091419d84af067e167202fc3fd106501262d88478806f0f344514033896212ec019803706dd00ce4ed80330022007400d8941030a0604045403d87d60b5a01ac13b0d0a0182019c03502fe060401980d50b5613ea019c987006a00f4019806512d60c54503894d02b601244cb846d047a2712024c18502fe0604024878100e61cba024c18502fe060403c80770e4500f601b8942806b05fc0c0803d116e276c18a803d12d60124083805f016a271407389ad02de004400d80351285039e4b581070952060417d8183023624cc18e863d0b2a08d41198a0f048a08dc24e80e100120f140d28514816b00f427d805f81aa00f2024c17f0302030c09f403d89520c0c25882fb05561134024403b802230aa01bc023006b06140c0808b061e0baa019c033030a05fc4098309061a00d40e3805e806b00cc1398033138a25ac01a80c313b500d60c2817f102600d401280b503da003c12685dd089100d64b089a91366030c02984fb130500ce0c2817f1026) (ReplayFast.packedGroup 6 0x3f4599411f96422ccc2b68ae6810f021c20b851e81e313540e740e9802a14b205bc5930f6a109c07440398c5a067a002c24f049a2c3a001c0a700720c540018b5d062e02dc5c44003823e0c545b886f30072001418a83171712000c5ae80b7834602da001c31500062d0a002c0d7016d000e0028315000603c208fc31515f609345b840f18b7e2e3a074c5430eee152a067cbf50b820e8205fc2cb02ad001601c8315062e2e2418c8b8d000a07b405f82ad16ba07bc568802d00f102fe18a80bf16ba07b45b88315019e093457d40cf8362067c09a8624817f0c5418c8b8d062e2e2406b81a280f3029c03c4005862a0c5c5c48b91000a02fc5684005862a2e440f68039062a0c5c5c48b7103b20a3c18c8b8d02c207545ae81db000a036403c8afb0052093453182350c7218dc5ea8bf50ed21ad45a24005814e0c54594831717122dc40ec816116ba0a3c18c8b8d079610bc0028afa819b12940e24005800a159205fc0390c1102de18a81ac813f039c2108427078d02561d9849a80fb15e4171857280b7008c5f24039862a2e3c1f180e9062a06b457d83fd172a00e45c9854f03f2078a01cc315171e0c545c980e9035a0ff40e88559012a016c18a803901d20c9456881ad07fa2e542a78711083201f42278afb13b227741f180a70e1e07e43898301073a059c2bf8366812b01f418a81ad012710fc3b2407d80720c5407481ad07fa2e5457d83f903a20f8c0738b93171e15642a7871100fa2d74443811f075a0ebc0fc8ad10e361c0c180870d098a024c38480f10e1501f618a80e9035a0ff45ca8afb07c6114c5a1405b862a2e5c5c980e9035a0ff45ca81d11722165c2c5854f0ab21c7201cc0e9062a06b457d83fd172a0ccc0fc832f067e0fe40e883e3172600e45318353171e07dc073854f060216ec227871903c6056436e86d50222176433384cf099206c413a83990432016c03e8703012a02da03ec315155202fc027807d0122027c067870a80fb11f418a89d913ba06b4002831700060dfc61d86810c962ca433b815d06ce0bd40a4807c80b70c540d6801f1876016c59480cd02b62b4201cc31501d206b457d83fd172a07e41f18203062a2e4c19f8b95076e2e3c0fb854f0b76078c38186d5007214fa101c03103a20d7a0fcc31504a22dc205bc0b715a1078e08682fd0a6d074618a831901d20fd45c641a3878e068c1e541cf91fa0ff40d183c682c700540b1415382a60a8a0e2c4a309020d7c19b41c1838200640098a4c83832a4c00a8a2e835b0c645c641ab8052063a0d1c02f0389066e3338bf5069a06ec178828c832311341ac86d8829b0f5c36640df814e19b433080df065504060f180b480e32a8c55980710202053400e8aab153215b4542414d80e218345494139849a0d142db86db03da19ac09ac51103b104060388011014e06440388011014e2a4c00a8277145d01c60388aa881c31bcc12040df87c620e41134071956e2a5455980a7047a066c03881b1037606dc07086e50c7218dc36b8139079a0f5c0808221014e0f1c1f185bb014e037c09a811b146104d6053802f055a063c1728a3704c60a0c0794101945a2a6c54f80290b0a063c1f185bb154103865598a9500e206dc0dd81b1033608f412280df01c204e41e683d70346161454f40e183362acc54a8071036e06c40dd824501be2a6c51680290c6e1a1c07082511542063c54f836f0da6080a070c19b15662a5403881b7036206ec54180df835a12bc0138a3080e301c41e680e080e32acc54a819b00e208f424c81950c3218ec32686950c2e1b5c5fa80a701be0eec1e381a3014e0f1c1a6833f02020534518410187c6091418a868b07fa221c4378101030628da080c28f04a214cc29183bd0ad615f42ba8a8e81bf2acc54a819b00e20d3406f80e195662a540cd8071069608f40ca86190c76193434a861b0cc20c5406385250a4e0acc107856708ba160c15b86f681bf0f5c5578183146901c611e81950c36198430b8675093209140538621096a0f340d5807107c60f1c55784af005e037c4168abc80e308f424c81950c2e19d430d8661096a18841e681ab15622ab41e680a707920f1c2e78245095e1a2c1fe83f5005e08742ac855302ca2a341e68a37039e0bfc14180b10086038408088d9026a21943f980710a321fd20d5c245014e068c1e38a9f049e133c2a681d08347068c126825115362a7c1fe8aa083472a2c5418a87049e0ff4200419b952a08f45598345033612d411383cd0346070412281ab047a029c0db8a9f078e0f8c36d86650cd62fd431d845e838308f405386e5093218e40db8bd903822a7a0d1ca9515660d140cd8227079a12d411e80a7034612640dd81f907c60f1c110c11b146907e62c886e483472a5455983450336089c1e684b5047a09140d181ab832a185c5ec8675099e15342a781ab03a3029c2a483c7157907061e381ab87c61b6a0d1c1b1037606b40138a32833714c454a419184ee0bea0c7c0a705d1060e053816482fb056c179417983de184c31184f681b71494166826d01b505b62d085a30a4105a630d86270741058e27c86b4829b029c08d41318046066a097c06702e902b61aa847a813b060c43b409b815a1ba204cc3170132070c08787bd0bde02742024099862e0264337832d013e026c2a040998b82058c04c8bd08213)) (q (ReplayFast.packedGroup 6 0xfc033821717aa067405680bb036a09ac428809f02c6064411e8bbb09be1da4122860303bd058e10b8bd503a2186c0fc863b02c6137c23d8b1482c72c4c18d8bcc813f019c10b8bd504d6074430d809302c60b4c23d80550ed207b412282150b26138c61684730a0e0fec1d6809e82c72ea426f8b048177019c03ac21717aa29cc26f8a40807f067405d8067042e2f54056819d033201d40da818d031606440b1823703b600fc15f8af510922e1a0c5c06704d60afc5c24075815a067403381d10c36085c5ea81990316297452b8a5b036e09e40c9819f147a08dc0ed825514be00fe1fe82eb0f6a30b41408075007e075a0c5c067045a296a05dc067042e062c52c8b7b05a202ec5c040e38b8218fc07142d380ce07e431d8b0306362eaa0cec2d3033a0bce00e82bb95f612c45c7419d85a6019c0fc82170c762f5418b818b063e0aec0ce81b716120c6c5dd42bb80ce085c5ea82bb05e6137c5de42bb96120aec5874317842e2f540b28316863f2c2c26f8bb8862f2c04181c4df173d0b4e18c806703a20b4a0c6c2bf16e902b60c680ad003a2b420c6c18d015a00745c6418d815a0c5c18c801d063e06345ca8303085e2e3c0db819d0d120f0c190c3eb15f50c0e00e85c3051e2e3c0db819d0c7219345c9418d803a00544ec89dd07d2093c0c68701078610dc2198b93085a0c0c1e8863906e62f6436b8655065614dc425854f06a10c7e5c8837b02f22bea18cc01d16e10636348863f0d122f54428818d104d0c5e0568315802a00740b6cb8902ca298a056c16d15b202b40b686ad175e06dc18b8bb5042e07440c5819d06290c5e5d786ad036e085c5ea885116f105b6056816d159e17fc560416d815a0cc4033821702da062c16885ff062a1bc40ce43158a1e2ee2168cb7b16fa06dc0ce418b80ce062c1168b0882db0cc42af82d302da143c5de416d80ce085c16889f902d90b4e2878b7a85370acc5e0416d86621b7431e862700ce0fa414d843705a502b605686ad057a2eba056c31502da0e8c1478ad715b62b3c02b8a39015a2b7a18ac16d00ce0b5431e83a3057e0a3c5bd864d17750aee0db8850842b2ddc5d682bb14dd05b60b6831316e20acc5c9416d82da2ac45518053151105b60b68ad904da18f45bc8bb306362c1a0b6c31302da2b3c0eec053158105b60fc8c09041e2f8c0e886d30abe0c5c10a822706c60d9418a816d0d4207741e0846f081a08f44e1865516f608b432b81ac862f0f5c18acb7f00a62c32169c24f0d9221445fc88270a7206cc16941dd83f23024350840d03a21b4c30d821d062a20ac0ee88fb0ce10c560c882ab069d0c4e033869e860b0934115430180360c4a17fc8a5041d0bf612683eb08b5062612681888567074431e823d0566193217ac1d10c35025e00e81b5095a0d1c04b42f387e60b2a104c20903a90b96032826285c70d540cb4247849a091a170c23d07ae0bb208fc067023d08560338214859f019415e426b802a06d413584ee8597095411542bf80ce0af60e8850e857706d442842b78c3a11ea159c35704390ab60538056854709440e2429b87d215a214bc01903590a4611e801502ea1182144c23d05110a360e8863c851307dc0a7863b0c3a1162141c371117900fe01f829a833b2f545ec8593033e067412281ed185a1724283427f97b2078a13ec1d10ac506065f181f2819b0ff447e8181019a0f1a135c1d10c4d033613588670052033213dc227000e198a0e9c1e30df607ca0a6c24d0299000e00181d282c7000c0b1412f800604ba13cc0030ae109de00186e284cb000c13241858006061213ac0030b5100d6001803484db000c26c413b800604ea131c00308a9068600181a0848f000c15f42398006220a0c4c003031108c600184c682df000c0b7422d80060e22115c003097d08860018494843b000c23642078006081a10cc0030f2905d60018174842f000c215420f8006107a101c003083907e60018404829f000c0a741f780060f520f9c003077907c600183b883c7000c1d341d180060c7a003c003000d01860018060838b000c20941ad80060e4a067c665019e19ba0c8c0030af503fe00180fe82e3000c10b4135836a0572092c1f302490216594808516660f5c58c8135165a00740c841359666021409a801d005e0dbc30d863d090a2c920b3c003055a12bc0f6824502e2131c1b8827a826b2c840b38b29163206b45968b33003a04d4573808507ae16d41f5809908d21a2456283710bda2f540128305021d06460c88b30835b2ca4061816483231c1c5734167964a291c5908b19166608f40748ae682bb000c0f8414d8de61972078c3470299021626a8b31010a2cbc1e383cd02ba2c9458c80f1165a2ccc594823d003a0b3c1a28b21044e009c249415d89aa2cbc04283c7079a2cc45238b2516322ccc594823d05d905661a3822682af000c13c4085964a02141f180f1165a2cbc58c8b33047a2cc40c88a470293035c08d40859652052459880f1165a2c841f18085163105265908135964a093457340f181e22ca208fc0030b663012078cb2516322cc45978985023e00bc09a822b067e2ccc573814901e22cd20a4c003047a0074128854f0e821a9c13c86390c7a18dc33a86d70aa6198433984c90a6a0f9c1f883210a460e7c2b082bd071904d65988b1907c60ff45738b3504a2) (q (ReplayFast.packedGroup 6 0x2f2c5df825103460f8c07e8bc881070bac00581a307c60fe4041808510ca1114077c0ef05b5020e004801100ce056c10380610456085c331837106fa0dd412282510496176c2f68887095e06bc5ca8a11141a042c19f81b100a207b419184b904f229e40508457082a0314041407d80ce0a7403e409b80ce0a740b7406b8986053a023c0d7008d017e05f8b54808f04dc023817d00be2d3c59e8a9515922ce403181ef03422bb202fc13700be026c0c48ac1031204dc02f806a8313011c09b805f030a2b2c5718add049a134409a8439147106160be80f981f2061455a8063038d0616268814f035a17040318613153903e65b68bc503122aea023c13700be011c5a78b3d15922ce45aa80bf15d9011e09b805f008e026e5ac8b8316fa2b3c26881ef01362e040438af281372d64174802904ee2962043c2550309011e09b805f008e2b04035c06b05d200a45788679161629040f7827680d72c445788b0b000b00140c24069803a2bea023c06b026e017c1938315008e2b2c4a7894b15c62b7412684d102ae07140d6815d053a0a6403481b30419011e02f8137064e0c5407c820b07fa0ba447e83c700520f3404381c700ce0214220809b008d021e5b68bc514f607bc0438bbe841707041028b6b017e2f0a102c25103d608bc5b341eb89a206140ab81cd847a2da20e3c1ad09a2098c5b341c189da2db207ccb91172e2d7456880bf849a061203ec28d0b29017e06b805f02fa01f40e380ad010a0c4c0aa817d03a2189c05f80b316b203b61598b6881a305540e88627016202fe59e8b390c262d3a058c1d10c7a02cc5b58b5901271d045b4407d80be02b40d183f5039e00bc04980b101a203e403e80bf0b0e03b407a40b1805e02c40b28c3682fb183455480191685017e06b805e82ab2b2c01b8ac882772bb401b8af080bf070461c81cd02aa23f402f842f038e04ec0424155838230e40e6815502f9073656580b3159105f604281c11872071c0be83e3079610bc09dc47f0275071e57680b315e105f6115817d16d609445ac406184561acc03041c19872070401b8b430387005c02bc057149d070659c801d16b905f601b8b4f16a62bb40f7817c834f2b4400e8ac882e70eac0b9889c833b2cdc00c8a9882f7124435b409b87fa16141ee817a808f054406b82e90136011a0c5c18b003a005c525418b9676005452a4181805e00a4373410983020c8a05bc3fd016d00d601b80ad010a00d41f1830505962cfa01ac2210cc6029c1e583c7085e0f3401a8109064505fe33f81f0808f048c045825d03d6011a0b9c4a3072102de05b858482c70f8c1154141872a073205dc0d5017503ae00d814081bb035407540d38902071a067c205038102f606a88a08173005c4494097878a05fa041c26704ad01fe00d807e810307cc0d3817080b70744132404f817a0e2c1928201005a141405c81d5076a013c04080d2807f035c1c74037807e00dc02d801d002a020c1c78a6281070074305405b807e016c01b8baf0106035c067838f14e6025c5c740cf973e00b4174800f177a093c34181db0cba06d40108a72815b0354056405b807e033c06e817300b60e3c520809715f5016e0b980dd019e00fc580805b015a058c5444173819e00dc58340dd819e00dc27040cf8416020e04180d701b9020e18c8b7102e603740678083007d033e01f818b00220074067418b807e2dcc10c817381ba2dec0568163859e021206ec03716f1020e55180970a8e296201bc0a701ba020c00e8011045a00dc5c740dd807e020c00a8019003a08b410a8165154e13b457c403795f609341f584df0c4e18943478036810708b404180dd1712058c04285ff15f503760418b8f007e016c0b28aa902e6298a041c55f031603740db8213068a143c246822707a619b433086bb029e0ca404184cd072a13ac1b4867b09a503760c5822d161200fc048855f049a014c1f58683010a076c15485f70d4e23540f6823b17720bf40e180dd17fd062e01f818b00b608b413582dd0339062e135828103160d340b48661096a2ada140c26b044f143c16e822684d700fc5cf84db084627e44fe855f02d2130406383d7177508b618c803f16f60af416e808500ca08b4551805b16e508b65b8821307ae2dfa113c4c10109086602d8aa282e70b74042806502e5033e5f28b6e806f00dc051409782d2033c3308096842b00445f28a6083bf1a0c0ed86ab0cba06d453b419f847a0b8a0cec08500a62c020b9c2d502d1033e06786bc807f00fc04280d502e506460318aac831b018c554418b955a059451941738166006400e803f010a039455440b3816600fc04282dd15b505560a88154816702cc01f80e50109055622288330b560c341d240c78cc21a3c0638227077e05541e0416385ba2e3a0aac46f08a210341ce812c816700fc04280b305ba2aca059c0b3007e021403182dd05662eea04cc24d013102ce01f80850166006455180bb855217dc1d288a1088605ca059c03f010a2b3c5bd80e50a1e09b455140ad816620ca04cc3eb013100fe053803e813f0d1c00a8007094e198c04bc3e31072056201fc03f012e00745698abf15aa15b45664097807e2b045678075849a055456f403f807e067400a801d14ce295451f856d14d500fe0ce8067007e027c10b8bd500ea06d410c85cf000e19bc04b8afa813f) (ReplayFast.packedGroup 6 0x2c32050c16114e901ee01782b1052229c2034cb011712046c56b801900c6080c2eb8c2f00c62e745368053018202142fb85a7055207b40ed80a100d201ea080c02f0b2607f4092846681f304040028ad71712019c00e80f8820302b404240fd847a2e8a07cc2b3174503be3ae807081a3007406840e987ae1c1a068c01514c902de00e801514c502ce35f8bb681630d141a38a7280d3051c08b4059805e103c11487d28077018c02d4003969e01640018b43016201a4006803a80d3005c00880ad01662cf40428b39149e2f7405b80688163016406b8003168602c459e40b7816e05e457640b180b2034459c80ad169a02c4071c35b15d90346056808501a22b2405b806708920d145a640d1815a07ec5a681d501630d1404281e9152a02c438a82c5060102ce17d80270f1e1832001c05901ae000a058c0b30109000e0588b4316aa134405b8003169902c65a18059071e1be40588a4e80b32d3c02c8b4a813b0a7c09081d9054e027202cc059016e2d0c062846915d903360f3812080b32d2c59e8b4315da0fac0298085019a0aa402c8b3902722d32066cb4315da1be41ae8b4c818b0f5c5a8401380262a5205fc4ab0946111a043c063010d02de1bd8ac88167019454a40a9868a02a2058c017068e02a60f18bd90656211c08440a586f60b5a04bc097080e122c09f409b811202a405e408780260304052821681070dec43040338066040203ec37b00ce112203cc8b50b4d01d60b08b9080d30e3c564400f834a119c0fe824503620744007406194ea015e2688a7a80a3007400d8a90800b0014016818f00a22e040288b3d00ae00dc139800500a2013c5be8af31706296412a84d10269015e0288005091e2d62028c05700a22c3c002804f049a2f0c5de8b53006e06dc5e584d102b9015e02880050d822daa028c051049e00140278057005a038c34181db029e1be401d82410cba06d41398a7280a30014360805080bf2d9c2688b6c80af00142478057027600dc12780ad00be02141178a950c1a0b9202fc0371685015e002848f00a301445788005091e09441398a531672005c5b281bb039a1262028c005091e2d72023c02f02e621c201ac16115b900a60318aba801329640ba8264800b00240028b59167a2dc400e803501b2011c5c083fd05d20f1c01483cd14b20b245bd4047801200145ac8af3167a2dc45bd8255003a06dc24685fd0d761b7c30f8b7f03360d240148a58806b2bcc59e8b59006e2b3c04280351702029c066403580ce074431382550bfa2dea004c009034e2b240028acb00ea2b02004c00915da002401a80d9000a014457d8af101b20c9c0238287161e0f1c0d583cd14820b24584404781b2093c0b281de800b05840024035801202140338069006a0a740e8863d0c9a2c3201ac00900d2001401a813b162100d60428067005e06940fe8467048a06c4007817503062902007c61b0c7a064c0958234801300140048011008e0584175803516d6008400740358022094401a802103bd00d60088023153a002e03180ec8013002406c8005001600d4023c161167209341318063045e2a5201acb43038605f2005c00901b2002c1268051187600a40ef400f94f203a411e8bc68017002406c800500a2002c1fe81cf05d20f1c5ae8029079a294c5b281cd05d9002e06c816116d60944007802901da018c54e829516d21aac0ed813080130eec04280091686002c59c803516aa026c0be80170c0e015a01ac005001202140058b39168602dc01a817d002e0ab4527400b968600bc03c818f07c62d4c128822b03060bea004c085064e002c004809b003a005406b816c801300dc033800903a218f418d8bc88017035c0028085008e157c005802f030201f40668b6a808f035c023400b85d20a74033805103a2002c2a84051864e0c52023c067000a0024023802f16da02dc058404780120ba4005822b07c601e2005c24504a206945b54009803a00540c18a62800b00145678009000a2bca004c00516fa001402382eb001600445c08b3d00122d640598087170500260238011000a2cf45b88051010a017c5c1826503a2002c00486430de9017e0058833088a21941fc80ee80a3270c4e382eb1702002c004801100ce056c1108217041e198c2ed85ed17ea068c1f1822b00c2042c122825304920dc41be8375095e06bc44381b103da0cfc02882790326028425c832314b20ad40628457082a18d2002c05f000a2b7202fc005169e00145858005008e0bac00580111786017c5b380b3178a081407c405f808e0bac0028bc300162ee412881a307c603f45e04005800a2b240028ac1000a011c1758ae104a2017c0aa8acb15c6134409a80211471017e00581a307c60bac570825115be03f456d4005808e001457682eb00222d4c12880831672047c04280ad00bd020e1758b5304a2002c0418b5504620f8c0d140838016004405681a302c60212002c04705d6002c0088083016602fc0028b10817f020c0238011001602cc0cc8185017e0702041c08315e2011c1758b0f008e004406884d102ce07cc0d88bf503fe0652068c047162202b4042806700220acc5864083808e0bac005801101062dac12881eb16da02b4042806701a1020e023808305d604dc268816f002206b40318023157105be26880110546059c0a7828f03621bba09bc2eb0016)))) (q (q (ReplayFast.packedGroup 6 0x19bc5e084091775012e004804b0019015e5c880831729012e013805700ce06340428b8d1722012c57d405782ee186c31e8485172500d60a4800c805f035408d4011804e041a006c02f002a28e4017801514b200bc008800d00ae03640678151006a01660f4813080af00bc067875d001200bc00e8015001a03440678a6902f6012e1bd831d0fd211e41e6842f0cd60c2c1d2863b117d00be0178acf001200bc025805714b22dc41a38b7f16f606ec06f861b0d720bc426684290a120a0a02bc00d00960024017832714b22dc41a3889916fa01b4214866d079a219402381f080970024017804b14b22dc45bc83470eba1bd415c8af2809700bc52c800916e20c9c44c84ad0cca2f8c046404796fa13445c1403b97220c841c1402f808e00ec0068adf015a2b8c11e802f15ba13440404047808e012c1598063001a00ec056802f00b62ad2025c0470566018c004803b001a02b4025817103e20a3c1d180a08097134402d8aba808f00ec006800914ee02b45e4804b178207f403a886303b219840ba81db051e018c2258ab7046e0c2c1e68046809729dc00484d103c62f640368b928077002401d8ad915be28e40cc807b15a100ee004800d00ae00ec0258b8d14e200bc5d880b304fe01b2025c1990096030403d802f14e9012e11e804b0c3618f422f404b86f608f4336866101060ca423c807309a20cec0b8815717ea0b341498197032a084413482590172012c4ec89dd0c2900ee08e855f00f2027c06080c70cc200ec02c409f8cda0dec04f8b8d00da29c204fc6610cda157c08e847900b200ec57d405994c624d4498805880af015c072809e80af066402b823d014a05dc003821d04f209d431e80790cc60844134864d059a0abc05880c10172031e0178bb0817301ec05c40c1805e2e4205cca63126a24c42bb81bc8163085c5ec837b065206b42688072814b018c0c68a3300f62ac203cc23d0c3601e2050c37b0cda07441948063031a0d1c519409f97662f2458683eb07062f0403a84970d1e228c1e6800e80af2ecc55b806302ee01d402b837b178101ee1a3823d029600ec1eb807701e206fc0dd86630cbe0f9431f86950c9a036c372400d801a062c03d408d96fe2de401d8b7080f702140068acf0012003403d808d00ce07e4302843d0cc629645be8b71043e05641e68af30792056c217849e811b10f4337808d14b101ee006800916f210f4348807b07d62bca046cb7100db0dec256403b87ae0562006c0b7010a003456f82b306260324568400d810a003400483310c7a186c033806d0535003601d8009010a019c159808d001a2e4c04f8a76811b019c159837b00ce01f4103866f011a00f457f84ad1489023653e8347173100ee05b808500760c4c17c803b00ce0234356403b8076002405080d71472027c56840a195b202360ee8ad080e729ec1a38b96807700ec083829a807700ec0044057807a2c3201dc0a507c610f433182b3007616141e68a77008f05645c9403b80fa02c45c6837b007a2bea004c0091692060c023805b0306058402b8009019e2d3c564803b1529015e004804716a9003e0118056801300240078b7280af037407d830a801f002456b800f0292015a007c0470012015c5d38b9d004e003c0838073003a2e22039cba1074609841478b0109a210ec1518085019a2e92007c027155a0064031800f174213440398aac80eb186c31e806c80af011c0048ba700ae016e011870503d20e8c09881530119015e536801500ae186c31e806d14da2ab4031801500b62e82036c1fd10c607640ed828f0352064a02bc19103a100d61838242805f07f443181d903b60a3c0cf4009801200d45674009806a015c004802f00da030c321406d806a2dc2004c1830a761bd40044057808e2e0c01ac04700ae060c01a802f15c628e4268801505122b7a034c34d0ba21984020806d0171015e0c18005008e015c0658baf171a29c45db806902c22ec2034c02f000a13440f885d10c8603ac55840578306011c02b80750142030c0178161003a2ee41a681bb0c8601a455a40a18306028202bc02f018e030c02b80d30182030c08140d38e2e0074031820f0b9a03ac5df4057818600bc00e80570c8607c41368a32818f00bc5318015172e13440d68067031a1ba404240c189a2021e031836a80d3018c034407380c60a5a034c0c105fd01661eb80c6808f011c0348488808f01a45b98069159e00145bc8183031601cc080804707c6021c04280e50e0a1bd459e82f500b1021e03380070d2201ee1df8b7f07ae2dc202cc101008e0ffc1fb805910be096c25781b10516064c2a281db03ae15bc27283b10752221a039c183005e01cc04285f705520584023800505ce05140698225080612cc12f4073967a060c0c5816100ce060c5bd8b7f170229645be817500e606b2034c0a700d22d2456480051696060c0178643019e2a5403180070d22198c0178b430cb22d42009c013149d01a607c806900f600bc32180871552040e017864305622ada043c02f0c862ac203dcb89173a2c04029808501762ab2034c0f900d2059408481170216059400c855f00c601ec0b0810303da018c003802f141228145d98a771782014c32d808706ea0df41e983cf06e204b42ae41098212045e0178ad114c6018c1488b9282130424085cad905622b7a084c06300f6) (ReplayFast.packedGroup 6 0x164544401180020d1c00581b5002a25b40b4866d0ba2198425686bd0082010c0ac84b908ee10540e587a70226041413884248013002c0ec81d703da076c004400b967a00045a1801715da0934131822f0b122a540348b4c80131d3c000c04d00022bc4026800100162a741d1828f001207a400d80111596001c0c18b6116da00645b182df010a2d74091801d06c217a45b44019809a006c0008011000e2d640058a9d07460a3c004805f052a07a400c8acb01ae0be45ae801d01da019c04281e702a202240388045046e03dc1198b6916ca0f34297400b800201340088acb000e002c5ac40198042006a000c0010032139c0088007003600940ea81ed0306271c4e18acf16e62dec02a86270c3e19b45fa866716e206dc00e8213068a2204037802b0db6102c22b84cd06f20dcc35186cb0ed500960f4817d000200440038b7b00e60af2000c019004e02140f38011000e006c000817d074607a41308295051e0d6c0f68b0900aa189431d803f0465000601280290076093400082610079000601d824d003600640088007004e000401481ed03ea00f458483a3010a079c0db80550c3e2fd40ca803f846e01c201ec063151100ee0088007000200a4031822f01c22aca014c01115b600440008007036e053456040278022009c189806703d20d6c5604027804a00441798006804b00440038263057a2c2200dc011000e28e452c802500ce006a012ca590022001c51c8085004a018c00d4025802200ec0258a3303ea016200dc0b7056629da00cc009008e0134004805f0022006403e817d0012098c33c40198032134402680090022016c031807d15690066026800900be004402d8bc503de01f40be8029034219e2008c04d0012006401d805f0df2011c0c1801100360024012868f0cda002450a8a17178a00ec01f8b970166007433c836d114617fc1f5847906820d0c1e980270785006e0048047007a19b400d403d801200962c7867880370024023803b0306004400d81b10be2009433c824d007e02cc1b683eb067e0174086401b89a200245c8801d029a19e200cc20100360984027804d167a2a8c5ac8b7300322dec0db848d0cde1aec01e834516e100f619486410999006e01e8b4d007a2bb4027801b0b1e19b45a48a4f007e2d0c26e8b4a807b013c01e8b01148200940108308807b00f400c801b08ea076c12680e10d562eea01ec01b11aa0a3c100803d007206dc1308ab2807b0984544401b809a2ce457888d5051e11d40ed820100122db41308a9d0032067c52980251356013c5b089af0586139c0488021007e2d8c00d80650896021411b82a501aa00cc08c80f301ea0f3409984f508d1006e1f582b907de09f40b5803d082208dc1378431086a05041cb80d500360f6a025c261146500ee0308009801200ec0258127001a2ce2025c00d000d0026004803b806e293c01b8007005f029c1c740098012014c03d802f16ba035c0108bdd000e02140c1801d16b22d845b2803b009500be0178009167100be0048b6300120084017847511aa076c0f4828f00a202040618bdc805f002403d808503062d845b2804b16ba00bc1a28067003a09ea040cb57033e2d7a03fcb59033e2da203dc0e5001217dc100800716b22a74025800b8032002a004c1150011014e029811514a5014e0048a52805f0f5c5b4402b8bd6143a006c053005e00ac006402f96b200bc03d807f16ba2da41708b6480ff060c529407d874607a410481e50112088a03dc00516c500be5b3807b16c22d745b2802f16c600745b480e915e100be5b28345003a02b4042807d1596007406b803f16d2294c15b802e80f7017c5ae801d039a01aa03cc1e90245014e0268b59009a01e402f807b000a060c5b18a5316d60054578825100fe02140298b5c80ff169c0ed86ab16d101ee026807916c22dac5b38af104a201ec31c86e516d101ee1f98bd90dae13cc0af4079809a2dac026814f0c7e024c578407785de0aaa02ec11100b901a60dc80688073093401c401b803601fc10740758032019416c40738dea2b3a038c2a50622046405a406d854a02d2028c0510339015e01180dc809b049c004404b80120552003c0071591004e14a8058800f012c59e80071692060c576824d0b1208bc0094007800e2d2c0048b39167a015c0be809915d900d6150883480272a54009826c800f00d45a18009009a2cf459c805700e2018c00d8007005e2d3202bc1e901c5012e0048b388077081c0174035800a2d22013c377025900465d384d1174100260068ac9001200340018035001200340088b430006087c5a6802f000e018c0774011801a2d2c004800d000600440838027149e2bb403b8b50806b041c013875d019d00be331866f061d00465a1800d801a069c008400d801a0c64008400d801a0524008800d001200bc00e8b8d003a009c5cb8107003a00ea017c01102fa1d74006801102fa0274004801102fa00745c680570cd618ec3638b92802300d4008802f001900460088acf0096004404281dd15b1016e57184d115b9012e5688011806a0034013810700220024193889b00962de4036805b008d01b60248af280b7169c07281db0dea087401e81fe80970044004808500ce0c9c44d8b7108920d145bd4011806a0034008804b001a002402d8067005e021202dc02702ee186c31e8485000e)) (q (ReplayFast.packedGroup 5 0x2b6a00cc003009e2b62009c1830012000c00e802b00262b6400d8ab0802700740158019002600ac04c80348067012c014804100a628e40198a3280a700a402080270096007451c804f840e0142025c029008200ac00e88d5051e010c0008b08808300ac00388d5051e010c5764029967a00ac00e8027091a2dea008c0290082004406240418022013c5a640298022000c5a5401b80c6010200bc3eb004a09341e6804c80132e245b98b49003a03f40144005849a010c342801a8007000c004800500620024001801d00022eea002c02b00060024013861d002e19d40028b7f16f606dc1a28077009500265b88003057600aa000c0010055000e0028003000e08045a18261169a05f40044005800a2c040028b7300562d2400b8bd5060501460078084802300440154009814e0022026c0a701450116053854680570134015403d840e009a01ac03d158100961f5803a801f03940128057001e11ac03c400f804a015c01a800f02a203540f4808904c202bc1f080bf027d00d600780250046054401a8057011e03540224035804a015c007815101aa151c01a804580a60f8201ac4a108c60b6a012c00f01aa00942a3878f00a2046405d803500aa0112012c1e901aa02240918261012a02ac321400f83d2003c1ee83df000a054406a802501ce110410d8097079501560f0806c804b02241d98122801f003c01240538956128c22382da808b054401180d5074a02f424384470956118c232805701160114358400f8616015c14286e9001e0b1c160809a80a3035404480450f1d009600780d502a20c2c17b82c10049000600081d2809f00040bf404980020122025c001030d011e00084d68087000411c404180020b6201fc001039100ee000823e807300040fb40338002021a015cb5d00562ce2018c23d003a00a2015cb69003a2d6411e8029800201aa013c001029d00960a1883f0279006e00083d8803300041b540178002078a00ac00103e1004e0058ac08023000407f400d800201d2005c001048d00260548001800201340048b388003013400080150012002c006801108ea23540ed828f00fd0046004800100622b2c0338063010a004c54e400b8002013400a800916b2074430d8b6908f62d92004c0090022000400581b5002a005c0a68b70802f00040058347002e05a4336836d01be2de200bc0010252002a004c0090022000400581b5006e00540a68b8280130044000800b036a05a4004828f00721344005800100622df45b9804f159e05d409786f500260212008c00b006e000400a80310cf22bec0088b01000a2c1c027816900122b042de808503ce0a94019830704da) (q (ReplayFast.packedGroup 3 0x8c002800d001e004c00a83d714ed00560018a70802700ac01b803f06c21bf2006c00503060114004801d003e00340098ac1007a0142009c02b002e00e2006c019004d00160068005000600ac0058a42800b060c004802b000a000c583400d802600340048183002a00741368a39005a0dbc53b400d80260074015800d002a09b4347866d0072006c195832d0076011c1e18343068211c41e683d3004a0084586824d0099009600a85f1148224c449a824d00861844087401b87d600c45864013802600ac0058a288027004c0c180088027004c0128a8880270f5c55b40018052010400e804b0066009c0008013009e) (ReplayFast.packedGroup 1 0x22bec001800b0055000e5b880018022001452c800316f200040c18009005e226c0248af2800b00440028007005e00445278005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20549 : (runProg 6 (evenMask 217) (s20549,get4 s20549 0) p20549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h75 h85 h89 h101 h114 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s20549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5257,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1190 85),(R (R Z6615 u37 37) u101 101),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2237 u75 75),Z3443⟩,⟨⟨Z285,Z5562,Z285,Z285⟩,⟨(R u96 Z1446 96),(R (R Z6918 u75 75) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2428 112),Z3682⟩,⟨⟨Z518,Z5851,Z518,Z518⟩,⟨(R u96 Z1649 96),(R (R (R Z7362 u37 37) u75 75) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2834 u115 115) u117 117),Z3886⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6292 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2001 u37 37),(R (R (R Z7710 u37 37) u89 89) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z3181,Z5064⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5304,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1236 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2274 112),Z3500⟩,⟨⟨(R Z321 u3 3),Z5661,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u85 Z1500 85),Z6969,(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2472 112),Z3761⟩,⟨⟨Z621,(R Z5930 u116 116),Z621,Z621⟩,⟨(R Z1735 u50 50),(R (R Z7415 u37 37) u101 101),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R Z2967 u50 50) u57 57),Z4745⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6394 u82 82),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u48 Z2045 48),(R (R Z7772 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5127⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5350,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1333 u10 10),(R (R (R Z6771 u37 37) u75 75) u101 101),(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2334,Z3564⟩,⟨⟨Z354,Z5712,Z354,Z354⟩,⟨(R u96 Z1546 96),(R (R (R Z7060 u37 37) u75 75) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2645,Z3808⟩,⟨⟨(R Z668 u69 69),(R Z6046 u82 82),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1819,(R (R Z7522 u82 82) u98 98),Z1819,Z1819⟩,Z3044,Z4900⟩,⟨⟨Z1021,Z6448,Z1021,Z1021⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7812 u37 37) u101 101) u122 122),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3328,Z5173⟩⟩,⟨⟨⟨Z193,Z5414,Z193,Z193⟩,⟨(R Z1408 u89 89),(R Z6839 u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2364 48),Z3639⟩,⟨⟨(R u74 Z491 74),Z5787,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1601 96),(R (R Z7150 u37 37) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u118 (R u114 Z2778 114) 118),Z3858⟩,⟨⟨Z739,(R Z6242 u75 75),Z739,Z739⟩,⟨Z1924,(R (R Z7597 u37 37) u101 101),Z1924,Z1924⟩,Z3107,Z4992⟩,⟨⟨(R u85 Z1124 85),(R (R Z6546 u98 98) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R Z2183 u98 98) u122 122),Z3388,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1199,(R (R (R Z6619 u37 37) u101 101) u122 122),Z1199,Z1199⟩,(R Z2241 u75 75),Z3452⟩,⟨⟨(R Z294 u69 69),Z5594,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1456 96),(R (R (R Z6924 u37 37) u75 75) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2433 112),Z3699⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5862,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1653 96),(R (R (R (R Z7371 u37 37) u75 75) u101 101) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2840,Z4303⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6328 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2021,(R (R (R Z7733 u37 37) u98 98) u101 101),Z2021,Z2021⟩,(R Z3207 u122 122),Z5069⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5310,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1245 96),(R Z6715 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2281 112),Z3506⟩,⟨⟨Z331,Z5681,Z331,Z331⟩,⟨(R u85 Z1512 85),(R (R (R Z6993 u37 37) u98 98) u101 101),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2476 112),Z3765⟩,⟨⟨Z633,(R Z5990 u98 98),Z633,Z633⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7445 u37 37) u98 98) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2999,Z4763⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6410 u98 98),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u112 Z2058 112),(R Z7783 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5138⟩⟩,⟨⟨⟨Z175,Z5360,Z175,Z175⟩,⟨Z1370,(R Z6793 u82 82),Z1370,Z1370⟩,(R Z2343 u101 101),Z3595⟩,⟨⟨Z378,Z5744,Z378,Z378⟩,⟨(R u96 Z1557 96),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2649 u50 50) u51 51),Z3830⟩,⟨⟨Z679,(R Z6132 u98 98),Z679,Z679⟩,⟨Z1828,(R (R (R Z7531 u37 37) u82 82) u101 101),Z1828,Z1828⟩,(R (R Z3049 u115 115) u121 121),Z4909⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R (R Z6504 u37 37) u89 89) u101 101),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R Z7816 u37 37) u101 101) u122 122),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3337,Z5185⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z5459,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u32 Z1418 32),(R Z6844 u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2378 112),Z3645⟩,⟨⟨(R u74 Z497 74),Z5815,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1607 96),(R Z7300 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2789,Z3864⟩,⟨⟨Z748,(R (R Z6254 u75 75) u98 98),Z748,Z748⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R (R Z7609 u37 37) u101 101) u122 122),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z3115,Z5020⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R Z6566 u98 98),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,Z2203,Z3397,Z5217⟩⟩⟩,⟨⟨⟨⟨Z35,Z5266,Z35,Z35⟩,⟨(R u32 Z1212 32),(R (R Z6623 u37 37) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2253 48),Z3460⟩,⟨⟨Z300,Z5624,Z300,Z300⟩,⟨Z1472,(R Z6946 u82 82),Z1472,Z1472⟩,(R u48 Z2457 48),Z3706⟩,⟨⟨Z565,Z5866,Z565,Z565⟩,⟨(R u96 Z1657 96),(R (R (R Z7376 u37 37) u75 75) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2865,Z4579⟩,⟨⟨(R Z905 u50 50),(R Z6350 u82 82),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z2027 u101 101),(R (R (R Z7744 u37 37) u98 98) u101 101),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z3235,Z5077⟩⟩,⟨⟨⟨Z141,Z5325,Z141,Z141⟩,⟨(R (R Z1278 u9 9) u57 57),Z6722,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,Z2301,Z3533⟩,⟨⟨Z336,Z5697,Z336,Z336⟩,⟨(R u32 Z1522 32),(R (R Z7009 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2480 112),Z3773⟩,⟨⟨(R Z644 u9 9),(R (R Z5997 u37 37) u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1798,(R (R (R Z7462 u37 37) u101 101) u116 116),Z1798,Z1798⟩,Z3018,Z4778⟩,⟨⟨Z989,(R (R Z6420 u37 37) u101 101),Z989,Z989⟩,⟨(R u112 Z2067 112),(R (R Z7799 u37 37) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3318,Z5144⟩⟩,⟨⟨⟨Z183,Z5372,Z183,Z183⟩,⟨Z1376,(R Z6808 u98 98),Z1376,Z1376⟩,(R u48 Z2350 48),Z3616⟩,⟨⟨Z404,Z5749,Z404,Z404⟩,⟨(R u32 Z1575 32),(R (R (R Z7129 u37 37) u98 98) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2692 49),Z3847⟩,⟨⟨(R u74 Z702 74),(R (R Z6140 u37 37) u101 101),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1844,(R (R (R (R Z7543 u37 37) u82 82) u101 101) u122 122),Z1844,Z1844⟩,Z3055,Z4925⟩,⟨⟨(R u85 Z1070 85),(R Z6528 u89 89),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2139,Z3357,Z5190⟩⟩,⟨⟨⟨Z259,Z5505,Z259,Z259⟩,⟨(R u32 Z1425 32),(R (R Z6856 u37 37) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2403 48),Z3653⟩,⟨⟨(R u74 Z504 74),Z5834,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1632 32),(R (R (R Z7324 u37 37) u75 75) u101 101),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2797,Z3874⟩,⟨⟨Z774,(R Z6266 u75 75),Z774,Z774⟩,⟨Z1977,(R (R (R (R Z7689 u37 37) u89 89) u98 98) u101 101),Z1977,Z1977⟩,Z3147,Z5053⟩,⟨⟨(R Z1169 u21 21),(R Z6580 u116 116),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2208,Z3428,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1219 32),(R (R Z6628 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2260 48),Z3493⟩,⟨⟨Z314,Z5650,Z314,Z314⟩,⟨Z1479,(R Z6961 u98 98),Z1479,Z1479⟩,(R u48 Z2465 48),Z3756⟩,⟨⟨(R u74 Z605 74),Z5871,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7403 u37 37) u82 82) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2958,Z4639⟩,⟨⟨Z936,(R (R (R Z6372 u37 37) u82 82) u101 101),Z936,Z936⟩,⟨(R u48 Z2038 48),(R (R Z7751 u98 98) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3261,Z5097⟩⟩,⟨⟨⟨Z158,Z5337,Z158,Z158⟩,⟨Z1309,(R (R Z6740 u37 37) u101 101),Z1309,Z1309⟩,Z2311,Z3555⟩,⟨⟨(R Z349 u69 69),Z5703,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1532 32),(R (R Z7014 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2484 112),Z3799⟩,⟨⟨Z654,Z6004,Z654,Z654⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R (R Z7493 u37 37) u82 82) u101 101),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R (R Z3025 u51 51) u57 57),Z4839⟩,⟨⟨Z999,Z6434,Z999,Z999⟩,⟨(R u112 Z2076 112),(R (R (R Z7804 u37 37) u101 101) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3323,Z5152⟩⟩,⟨⟨⟨Z187,Z5409,Z187,Z187⟩,⟨Z1385,(R (R (R Z6831 u37 37) u89 89) u101 101),Z1385,Z1385⟩,(R u48 Z2360 48),Z3620⟩,⟨⟨(R u65 Z450 65),Z5773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1581 32),(R (R Z7145 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u118 Z2774 118),Z3854⟩,⟨⟨Z724,(R Z6160 u122 122),Z724,Z724⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R (R Z7580 u37 37) u89 89) u101 101),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R (R Z3099 u116 116) u122 122),Z4942⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R (R Z6537 u37 37) u98 98) u101 101),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R Z2159 u10 10),Z3378,Z5197⟩⟩,⟨⟨⟨Z267,Z5543,Z267,Z267⟩,⟨(R u32 Z1432 32),(R (R Z6861 u37 37) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2407 48),Z3675⟩,⟨⟨(R u74 Z508 74),Z5844,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1645 96),(R (R Z7353 u75 75) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2821,Z3878⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6284 u75 75) u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1995,(R (R (R Z7705 u37 37) u89 89) u101 101),Z1995,Z1995⟩,(R (R Z3156 u117 117) u121 121),Z5059⟩,⟨⟨(R u85 Z1185 85),(R (R (R Z6605 u37 37) u101 101) u116 116),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2226,Z3434,Z5250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5258,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1191,(R (R Z6616 u37 37) u101 101),Z1191,Z1191⟩,(R Z2238 u75 75),Z3445⟩,⟨⟨Z288,Z5563,Z288,Z288⟩,⟨(R u96 Z1450 96),(R Z6919 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z3684⟩,⟨⟨Z519,Z5852,Z519,Z519⟩,⟨(R u96 Z1650 96),(R (R Z7364 u75 75) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2835 u115 115) u117 117),Z4039⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2002,(R (R (R Z7711 u37 37) u89 89) u101 101),Z2002,Z2002⟩,(R Z3182 u54 54),Z5065⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5305,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1238 96),(R Z6668 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2275 112),Z3501⟩,⟨⟨(R Z322 u3 3),Z5668,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u85 Z1501 85),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2473 112),Z3762⟩,⟨⟨Z622,(R Z5942 u122 122),Z622,Z622⟩,⟨(R Z1736 u50 50),Z7416,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R Z2968 u50 50) u57 57),Z4751⟩,⟨⟨Z967,(R Z6396 u82 82),Z967,Z967⟩,⟨(R u48 Z2047 48),(R (R (R Z7773 u37 37) u101 101) u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5132⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5353,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z6772 u75 75),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,Z2337,Z3572⟩,⟨⟨Z356,Z5714,Z356,Z356⟩,⟨(R u96 Z1547 96),(R (R Z7062 u75 75) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2646,Z3821⟩,⟨⟨(R Z669 u69 69),(R (R Z6070 u37 37) u101 101),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1820,(R (R (R (R Z7523 u37 37) u82 82) u98 98) u101 101),Z1820,Z1820⟩,(R (R Z3046 u115 115) u121 121),Z4902⟩,⟨⟨Z1023,(R (R (R Z6501 u37 37) u89 89) u101 101),Z1023,Z1023⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7813 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3331,Z5178⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5415,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R (R Z6840 u37 37) u98 98) u101 101),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2375 112),Z3641⟩,⟨⟨(R u74 Z492 74),Z5788,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1602 96),(R (R Z7151 u37 37) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 Z2780 118),Z3859⟩,⟨⟨Z740,(R Z6244 u75 75),Z740,Z740⟩,⟨Z1937,(R (R Z7605 u37 37) u101 101),Z1937,Z1937⟩,Z3108,Z4996⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R (R Z6548 u98 98) u116 116),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,Z2189,Z3392,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1206 32),(R (R (R Z6620 u37 37) u101 101) u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2243 48),Z3454⟩,⟨⟨(R Z295 u69 69),Z5597,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1457 96),(R Z6925 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2434 112),Z3701⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5863,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1654 96),(R (R (R Z7373 u37 37) u75 75) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2846,Z4411⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6340 u122 122),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2022,(R (R Z7738 u98 98) u122 122),Z2022,Z2022⟩,Z3222,Z5070⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5311,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1247 96),(R Z6717 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2285 112),Z3509⟩,⟨⟨Z332,Z5684,Z332,Z332⟩,⟨(R Z1515 u89 89),(R (R Z6998 u98 98) u122 122),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2477 112),Z3767⟩,⟨⟨Z634,(R Z5992 u98 98),Z634,Z634⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7450 u98 98) u122 122),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3005,Z4772⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R Z6417 u37 37) u101 101),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R (R Z7784 u116 116) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5139⟩⟩,⟨⟨⟨Z176,Z5362,Z176,Z176⟩,⟨Z1372,(R (R Z6795 u82 82) u89 89),Z1372,Z1372⟩,Z2344,Z3613⟩,⟨⟨Z379,Z5745,Z379,Z379⟩,⟨(R u96 Z1561 96),(R (R Z7099 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2650 u50 50) u51 51),Z3831⟩,⟨⟨(R Z692 u10 10),(R (R Z6137 u37 37) u101 101),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1830,(R (R (R Z7539 u37 37) u82 82) u101 101),Z1830,Z1830⟩,(R (R Z3051 u115 115) u121 121),Z4910⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z6512 u89 89) u116 116),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7817 u37 37) u101 101),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3339,Z5186⟩⟩,⟨⟨⟨Z247,Z5499,Z247,Z247⟩,⟨(R u32 Z1419 32),(R (R Z6845 u98 98) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2385 112),Z3647⟩,⟨⟨(R u74 Z499 74),Z5816,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1627 32),(R (R (R Z7310 u75 75) u82 82) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2790,Z3866⟩,⟨⟨Z749,(R (R (R Z6262 u37 37) u75 75) u101 101),Z749,Z749⟩,⟨(R u118 Z1966 118),(R (R Z7610 u37 37) u101 101),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3120,Z5047⟩,⟨⟨(R u118 Z1137 118),(R (R Z6570 u37 37) u101 101),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2204,Z3399,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1215 32),(R (R Z6624 u37 37) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2254 48),Z3465⟩,⟨⟨Z308,Z5644,Z308,Z308⟩,⟨Z1473,(R (R Z6949 u82 82) u98 98),Z1473,Z1473⟩,(R u48 Z2458 48),Z3708⟩,⟨⟨(R Z588 u10 10),Z5867,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1658 96),(R (R Z7384 u75 75) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2866 u54 54),Z4611⟩,⟨⟨(R Z906 u50 50),(R (R Z6358 u82 82) u89 89),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z2028,(R (R (R (R Z7745 u37 37) u98 98) u101 101) u122 122),Z2028,Z2028⟩,Z3248,Z5083⟩⟩,⟨⟨⟨Z152,Z5330,Z152,Z152⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z6723 u37 37) u101 101),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2302,Z3534⟩,⟨⟨Z343,Z5700,Z343,Z343⟩,⟨(R u32 Z1523 32),(R (R (R Z7010 u37 37) u101 101) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2481 112),Z3774⟩,⟨⟨Z647,(R (R Z5998 u37 37) u101 101),Z647,Z647⟩,⟨Z1800,(R (R (R Z7465 u37 37) u101 101) u122 122),Z1800,Z1800⟩,(R (R Z3020 u51 51) u57 57),Z4779⟩,⟨⟨Z990,Z6422,Z990,Z990⟩,⟨(R u112 Z2071 112),(R (R (R Z7800 u37 37) u101 101) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3319,Z5145⟩⟩,⟨⟨⟨Z184,Z5378,Z184,Z184⟩,⟨Z1379,(R (R Z6810 u37 37) u101 101),Z1379,Z1379⟩,(R u48 Z2351 48),Z3617⟩,⟨⟨Z405,Z5750,Z405,Z405⟩,⟨(R u32 Z1576 32),(R (R Z7131 u98 98) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R (R Z2705 u21 21) u37 37) u54 54),Z3848⟩,⟨⟨(R u74 Z714 74),Z6144,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1851,(R (R (R Z7544 u37 37) u82 82) u101 101),Z1851,Z1851⟩,Z3056,Z4926⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6532 u89 89),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2141,Z3361,Z5191⟩⟩,⟨⟨⟨Z261,Z5506,Z261,Z261⟩,⟨(R u32 Z1426 32),(R (R (R Z6857 u37 37) u101 101) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2404 48),Z3654⟩,⟨⟨(R u74 Z505 74),Z5836,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1633 32),(R (R (R (R Z7345 u37 37) u75 75) u89 89) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2801,Z3875⟩,⟨⟨(R Z775 u75 75),(R (R Z6270 u75 75) u116 116),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1984,(R (R (R Z7697 u37 37) u89 89) u101 101),Z1984,Z1984⟩,(R (R Z3152 u117 117) u121 121),Z5055⟩,⟨⟨(R u85 Z1175 85),(R Z6592 u122 122),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2209,Z3430,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1221 32),(R Z6644 u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2261 48),Z3495⟩,⟨⟨Z315,Z5651,Z315,Z315⟩,⟨Z1482,Z6962,Z1482,Z1482⟩,(R u48 Z2466 48),Z3758⟩,⟨⟨(R Z616 u75 75),Z5872,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1723,(R Z7404 u82 82),Z1723,Z1723⟩,Z2959,Z4711⟩,⟨⟨(R Z958 u51 51),(R (R Z6378 u82 82) u116 116),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u48 Z2039 48),(R (R Z7763 u98 98) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3262,Z5100⟩⟩,⟨⟨⟨Z159,Z5339,Z159,Z159⟩,⟨Z1312,(R (R Z6765 u75 75) u82 82),Z1312,Z1312⟩,Z2314,Z3559⟩,⟨⟨(R Z350 u69 69),Z5704,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1533 32),(R (R Z7015 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2485 112),Z3800⟩,⟨⟨Z656,(R Z6006 u116 116),Z656,Z656⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3031,Z4843⟩,⟨⟨Z1005,(R Z6440 u122 122),Z1005,Z1005⟩,⟨Z2083,(R (R (R (R Z7805 u37 37) u101 101) u116 116) u122 122),Z2083,Z2083⟩,Z3325,Z5156⟩⟩,⟨⟨⟨Z188,Z5410,Z188,Z188⟩,⟨Z1395,(R (R Z6833 u89 89) u116 116),Z1395,Z1395⟩,(R u48 Z2361 48),Z3632⟩,⟨⟨(R u74 Z486 74),Z5778,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1582 32),(R (R (R Z7146 u37 37) u101 101) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u118 Z2775 118),Z3855⟩,⟨⟨Z735,Z6164,Z735,Z735⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z7588 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R Z3101 u122 122),Z4946⟩,⟨⟨Z1095,(R (R (R Z6538 u37 37) u98 98) u101 101),Z1095,Z1095⟩,(R Z2162 u10 10),Z3384,Z5198⟩⟩,⟨⟨⟨Z268,Z5547,Z268,Z268⟩,⟨(R u96 Z1440 96),(R (R Z6862 u37 37) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2408 48),Z3677⟩,⟨⟨(R u74 Z509 74),Z5848,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1646 96),(R (R (R (R Z7354 u37 37) u75 75) u98 98) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2822,Z3879⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6286 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),Z1996,Z1996⟩,(R (R Z3157 u117 117) u121 121),Z5061⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z6606 u37 37) u101 101) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2227,Z3436,Z5252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5259,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1192,(R (R (R Z6617 u37 37) u101 101) u122 122),Z1192,Z1192⟩,(R Z2239 u75 75),Z3446⟩,⟨⟨Z289,Z5581,Z289,Z289⟩,⟨(R u96 Z1451 96),(R (R Z6922 u75 75) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2430 112),Z3686⟩,⟨⟨Z522,Z5859,Z522,Z522⟩,⟨(R u96 Z1651 96),(R Z7366 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2836 u115 115) u117 117),Z4147⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6317 u37 37) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2010,(R (R Z7719 u89 89) u116 116),Z2010,Z2010⟩,(R Z3184 u54 54),Z5067⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1241 96),(R Z6672 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2279 112),Z3503⟩,⟨⟨(R Z323 u3 3),Z5669,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1506 85),(R Z6990 u89 89),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2474 112),Z3763⟩,⟨⟨Z628,Z5956,Z628,Z628⟩,⟨(R Z1737 u50 50),(R (R (R Z7436 u37 37) u89 89) u101 101),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R (R Z2970 u50 50) u57 57),Z4756⟩,⟨⟨Z968,(R Z6406 u89 89),Z968,Z968⟩,⟨(R u48 Z2048 48),(R (R Z7774 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5133⟩⟩,⟨⟨⟨Z172,Z5357,Z172,Z172⟩,⟨Z1360,(R (R Z6776 u75 75) u122 122),Z1360,Z1360⟩,Z2340,Z3578⟩,⟨⟨Z359,Z5720,Z359,Z359⟩,⟨(R u96 Z1548 96),(R (R Z7074 u37 37) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2647,Z3823⟩,⟨⟨(R Z670 u69 69),(R Z6080 u116 116),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1821,(R (R (R Z7525 u82 82) u98 98) u116 116),Z1821,Z1821⟩,(R (R Z3047 u115 115) u121 121),Z4903⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z6502 u37 37) u89 89) u101 101),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2110,(R (R Z7814 u37 37) u101 101),Z2110,Z2110⟩,Z3333,Z5183⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5416,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1411 u75 75),(R Z6841 u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2376 112),Z3642⟩,⟨⟨(R u74 Z495 74),Z5801,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1603 96),(R (R Z7293 u75 75) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u118 (R Z2784 u117 117) 118),Z3861⟩,⟨⟨Z741,(R (R Z6250 u75 75) u89 89),Z741,Z741⟩,⟨Z1942,(R (R (R Z7606 u37 37) u101 101) u116 116),Z1942,Z1942⟩,Z3109,Z5001⟩,⟨⟨(R u85 Z1129 85),(R (R Z6560 u98 98) u122 122),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2191,Z3394,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1209 32),(R (R Z6621 u37 37) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2247 48),Z3455⟩,⟨⟨(R Z297 u69 69),Z5603,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1458 96),(R Z6930 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2435 112),Z3703⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5864,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1655 96),(R (R (R (R Z7374 u37 37) u75 75) u101 101) u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2847,Z4503⟩,⟨⟨Z897,Z6342,Z897,Z897⟩,⟨(R Z2024 u101 101),(R (R (R Z7741 u37 37) u98 98) u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3228,Z5071⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5312,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1255,Z6718,Z1255,Z1255⟩,(R u112 Z2287 112),Z3510⟩,⟨⟨Z333,Z5692,Z333,Z333⟩,⟨(R u32 Z1520 32),(R (R Z7001 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2478 112),Z3769⟩,⟨⟨Z638,Z5994,Z638,Z638⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7453 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3006,Z4773⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z6418 u37 37) u101 101),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u112 Z2064 112),(R Z7794 u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5140⟩⟩,⟨⟨⟨Z177,Z5368,Z177,Z177⟩,⟨Z1374,(R (R Z6796 u82 82) u98 98),Z1374,Z1374⟩,(R Z2345 u101 101),Z3614⟩,⟨⟨Z380,Z5746,Z380,Z380⟩,⟨(R u32 Z1573 32),(R (R Z7118 u89 89) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2651 u50 50) u51 51),Z3832⟩,⟨⟨(R Z694 u10 10),(R (R Z6138 u37 37) u101 101),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1834,(R (R (R (R Z7540 u37 37) u82 82) u101 101) u116 116),Z1834,Z1834⟩,Z3052,Z4916⟩,⟨⟨(R Z1040 u116 116),(R (R Z6524 u89 89) u122 122),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2136,(R (R Z7837 u116 116) u122 122),Z2136,Z2136⟩,Z3351,Z5188⟩⟩,⟨⟨⟨Z251,Z5500,Z251,Z251⟩,⟨(R u32 Z1420 32),(R (R Z6848 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2390 112),Z3649⟩,⟨⟨(R u74 Z501 74),Z5825,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1628 32),(R (R (R (R Z7312 u37 37) u75 75) u82 82) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2795,Z3868⟩,⟨⟨(R Z771 u75 75),(R (R (R Z6263 u37 37) u75 75) u101 101),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u118 Z1970 118),(R (R Z7611 u37 37) u101 101),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3121,Z5048⟩,⟨⟨Z1148,(R (R Z6572 u37 37) u101 101),Z1148,Z1148⟩,Z2205,Z3424,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5269,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1216 32),(R (R Z6625 u37 37) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2255 48),Z3488⟩,⟨⟨Z309,Z5648,Z309,Z309⟩,⟨Z1476,(R (R (R Z6951 u37 37) u82 82) u101 101),Z1476,Z1476⟩,(R u48 Z2461 48),Z3710⟩,⟨⟨Z590,Z5869,Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7392 u75 75) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u118 Z2869 118),Z4617⟩,⟨⟨(R Z907 u50 50),(R (R Z6360 u82 82) u89 89),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u48 Z2032 48),(R (R (R Z7746 u37 37) u98 98) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3252,Z5086⟩⟩,⟨⟨⟨Z154,Z5332,Z154,Z154⟩,⟨(R (R Z1280 u9 9) u57 57),Z6724,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2307,Z3536⟩,⟨⟨(R Z347 u69 69),Z5701,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1530 32),(R (R Z7012 u37 37) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2482 112),Z3793⟩,⟨⟨Z648,(R (R Z5999 u37 37) u101 101),Z648,Z648⟩,⟨Z1809,(R (R Z7466 u37 37) u101 101),Z1809,Z1809⟩,(R (R Z3021 u51 51) u57 57),Z4787⟩,⟨⟨Z992,(R Z6426 u116 116),Z992,Z992⟩,⟨(R u112 Z2073 112),(R (R Z7801 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3320,Z5146⟩⟩,⟨⟨⟨Z185,Z5379,Z185,Z185⟩,⟨Z1380,(R (R Z6829 u89 89) u98 98),Z1380,Z1380⟩,(R u48 Z2352 48),Z3618⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5751,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1578 32),(R (R Z7134 u98 98) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R u114 Z2771 114) 118),Z3850⟩,⟨⟨(R u74 Z715 74),(R Z6148 u116 116),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R (R Z7545 u37 37) u82 82) u101 101),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3075,Z4932⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6534 u98 98),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2142,Z3372,Z5192⟩⟩,⟨⟨⟨Z262,Z5507,Z262,Z262⟩,⟨(R u32 Z1430 32),(R (R Z6859 u37 37) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2405 48),Z3656⟩,⟨⟨(R u74 Z506 74),Z5837,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1642 32),(R (R (R Z7347 u75 75) u89 89) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2803,Z3876⟩,⟨⟨Z777,(R (R Z6272 u75 75) u116 116),Z777,Z777⟩,⟨Z1987,(R (R Z7699 u89 89) u116 116),Z1987,Z1987⟩,(R (R Z3153 u117 117) u121 121),Z5056⟩,⟨⟨(R u85 Z1178 85),(R (R Z6602 u37 37) u101 101),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2217,Z3432,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5298,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1232 96),Z6646,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2269 112),Z3496⟩,⟨⟨Z316,Z5652,Z316,Z316⟩,⟨Z1485,(R (R Z6963 u37 37) u101 101),Z1485,Z1485⟩,(R u48 Z2468 48),Z3759⟩,⟨⟨Z618,Z5879,Z618,Z618⟩,⟨Z1727,(R (R Z7405 u82 82) u116 116),Z1727,Z1727⟩,Z2962,Z4727⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6380 u82 82) u116 116),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u48 Z2041 48),(R (R Z7769 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3264,Z5104⟩⟩,⟨⟨⟨Z160,Z5342,Z160,Z160⟩,⟨Z1316,(R (R Z6768 u75 75) u89 89),Z1316,Z1316⟩,(R Z2319 u37 37),Z3560⟩,⟨⟨(R Z352 u69 69),Z5706,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1534 32),Z7020,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2487 112),Z3801⟩,⟨⟨(R Z665 u69 69),(R Z6008 u116 116),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3032,Z4854⟩,⟨⟨Z1014,Z6442,Z1014,Z1014⟩,⟨Z2084,(R (R (R Z7806 u37 37) u101 101) u116 116),Z2084,Z2084⟩,Z3326,Z5160⟩⟩,⟨⟨⟨Z191,Z5411,Z191,Z191⟩,⟨Z1404,(R Z6835 u89 89),Z1404,Z1404⟩,(R u48 Z2362 48),Z3633⟩,⟨⟨(R u74 Z488 74),Z5785,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1599 96),(R (R Z7148 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u118 Z2776 118),Z3856⟩,⟨⟨Z736,(R Z6234 u75 75),Z736,Z736⟩,⟨(R Z1869 u116 116),(R (R (R Z7589 u37 37) u98 98) u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3104 u116 116) u122 122),Z4947⟩,⟨⟨Z1112,(R (R (R Z6539 u37 37) u98 98) u101 101),Z1112,Z1112⟩,(R u74 Z2166 74),Z3385,Z5200⟩⟩,⟨⟨⟨Z269,Z5548,Z269,Z269⟩,⟨(R u96 Z1444 96),(R Z6866 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2410 48),Z3679⟩,⟨⟨(R u74 Z510 74),Z5849,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1647 96),(R (R Z7358 u75 75) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2823,Z3880⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6288 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1997,(R (R (R Z7708 u37 37) u89 89) u101 101),Z1997,Z1997⟩,Z3158,Z5062⟩,⟨⟨(R u85 Z1187 85),(R (R (R Z6607 u37 37) u101 101) u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2229,Z3437,Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z5260,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1193,(R (R (R Z6618 u37 37) u101 101) u122 122),Z1193,Z1193⟩,(R Z2240 u75 75),Z3447⟩,⟨⟨Z293,Z5586,Z293,Z293⟩,⟨(R u96 Z1452 96),(R Z6923 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2431 112),Z3697⟩,⟨⟨Z531,Z5861,Z531,Z531⟩,⟨(R u96 Z1652 96),(R (R (R Z7370 u37 37) u75 75) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2839 u115 115) u117 117),Z4171⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6318 u37 37) u101 101),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2020,(R (R Z7721 u89 89) u116 116),Z2020,Z2020⟩,(R u118 Z3193 118),Z5068⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5309,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1242 96),(R Z6704 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2280 112),Z3505⟩,⟨⟨(R Z326 u3 3),Z5671,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u85 Z1507 85),(R Z6992 u98 98),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2475 112),Z3764⟩,⟨⟨Z632,Z5960,Z632,Z632⟩,⟨Z1765,(R Z7437 u89 89),Z1765,Z1765⟩,(R (R Z2971 u50 50) u57 57),Z4757⟩,⟨⟨Z979,(R Z6408 u89 89),Z979,Z979⟩,⟨(R u48 Z2050 48),(R (R Z7775 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5137⟩⟩,⟨⟨⟨Z174,Z5359,Z174,Z174⟩,⟨Z1363,(R (R Z6785 u37 37) u101 101),Z1363,Z1363⟩,(R Z2342 u101 101),Z3579⟩,⟨⟨Z377,Z5743,Z377,Z377⟩,⟨(R u96 Z1556 96),Z7075,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2648,Z3829⟩,⟨⟨Z671,(R Z6092 u122 122),Z671,Z671⟩,⟨Z1822,(R (R Z7527 u82 82) u98 98),Z1822,Z1822⟩,(R Z3048 u121 121),Z4904⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R (R Z6503 u37 37) u89 89) u101 101),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z7815 u37 37) u101 101) u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3335,Z5184⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5417,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1414 32),(R (R Z6842 u98 98) u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2377 112),Z3644⟩,⟨⟨(R u74 Z496 74),Z5813,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1606 96),(R (R (R Z7299 u37 37) u75 75) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2787,Z3863⟩,⟨⟨Z742,(R (R Z6252 u75 75) u89 89),Z742,Z742⟩,⟨(R (R Z1945 u37 37) u54 54),(R (R Z7608 u37 37) u101 101),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,Z3114,Z5007⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R Z6564 u98 98),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,Z2199,Z3395,Z5211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5265,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1210 32),(R (R Z6622 u37 37) u101 101),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2249 48),Z3456⟩,⟨⟨(R Z298 u69 69),Z5616,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1466,(R Z6931 u75 75),Z1466,Z1466⟩,(R u48 Z2456 48),Z3704⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5865,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1656 96),(R (R (R Z7375 u37 37) u75 75) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2864 u54 54),Z4577⟩,⟨⟨Z900,Z6344,Z900,Z900⟩,⟨(R Z2025 u101 101),(R (R (R (R Z7742 u37 37) u98 98) u101 101) u116 116),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3234,Z5072⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1275 u9 9),(R Z6721 u98 98),(R Z1275 u9 9),(R Z1275 u9 9)⟩,Z2295,Z3514⟩,⟨⟨Z334,Z5694,Z334,Z334⟩,⟨(R u32 Z1521 32),Z7002,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2479 112),Z3771⟩,⟨⟨(R Z639 u9 9),Z5996,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1796,(R (R Z7461 u37 37) u101 101),Z1796,Z1796⟩,Z3009,Z4775⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R Z6419 u37 37) u101 101),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u112 Z2065 112),(R (R (R Z7797 u37 37) u101 101) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3317,Z5143⟩⟩,⟨⟨⟨Z180,Z5371,Z180,Z180⟩,⟨Z1375,(R (R (R Z6798 u37 37) u82 82) u101 101),Z1375,Z1375⟩,Z2348,Z3615⟩,⟨⟨Z403,Z5748,Z403,Z403⟩,⟨(R u32 Z1574 32),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2652 u50 50) u51 51),Z3842⟩,⟨⟨(R Z697 u10 10),(R (R Z6139 u37 37) u101 101),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1843,(R (R (R Z7542 u37 37) u82 82) u101 101),Z1843,Z1843⟩,Z3054,Z4921⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6526 u89 89),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2138,Z3352,Z5189⟩⟩,⟨⟨⟨Z257,Z5504,Z257,Z257⟩,⟨(R u32 Z1424 32),(R Z6853 u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2402 48),Z3651⟩,⟨⟨(R u74 Z503 74),Z5827,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1629 32),(R (R Z7318 u75 75) u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2796,Z3873⟩,⟨⟨(R Z773 u75 75),(R (R (R Z6264 u37 37) u75 75) u101 101),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R Z7688 u89 89) u98 98),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,Z3135,Z5052⟩,⟨⟨Z1167,(R Z6578 u116 116),Z1167,Z1167⟩,Z2206,Z3427,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5272,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1218 32),(R (R Z6627 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2259 48),Z3489⟩,⟨⟨Z310,Z5649,Z310,Z310⟩,⟨Z1478,(R (R Z6956 u82 82) u122 122),Z1478,Z1478⟩,(R u48 Z2462 48),Z3735⟩,⟨⟨(R Z591 u10 10),Z5870,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7395 u75 75) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2891 u116 116),Z4619⟩,⟨⟨(R Z908 u50 50),(R (R (R Z6370 u37 37) u82 82) u101 101),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u48 Z2035 48),(R (R (R Z7747 u37 37) u98 98) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3258,Z5091⟩⟩,⟨⟨⟨Z156,Z5336,Z156,Z156⟩,⟨Z1307,Z6729,Z1307,Z1307⟩,Z2308,Z3553⟩,⟨⟨(R Z348 u69 69),Z5702,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1531 32),(R (R (R Z7013 u37 37) u101 101) u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2483 112),Z3794⟩,⟨⟨Z650,(R (R Z6000 u37 37) u101 101),Z650,Z650⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7491 u82 82) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z3023 u51 51) u57 57),Z4789⟩,⟨⟨Z993,(R Z6428 u116 116),Z993,Z993⟩,⟨(R u112 Z2074 112),(R (R Z7802 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3321,Z5147⟩⟩,⟨⟨⟨Z186,Z5381,Z186,Z186⟩,⟨Z1382,(R Z6830 u89 89),Z1382,Z1382⟩,(R u48 Z2359 48),Z3619⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5760,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1580 32),(R (R Z7137 u37 37) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u118 (R u114 Z2773 114) 118),Z3852⟩,⟨⟨Z721,(R Z6158 u122 122),Z721,Z721⟩,⟨(R Z1866 u98 98),(R (R Z7578 u89 89) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3077,Z4940⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6536 u98 98),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2144,Z3375,Z5196⟩⟩,⟨⟨⟨Z263,Z5508,Z263,Z263⟩,⟨(R u32 Z1431 32),(R (R (R Z6860 u37 37) u101 101) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2406 48),Z3672⟩,⟨⟨(R u74 Z507 74),Z5843,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1643 96),(R (R Z7351 u75 75) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2813 u51 51),Z3877⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6278 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1994,(R (R Z7702 u89 89) u122 122),Z1994,Z1994⟩,(R Z3155 u117 117),Z5058⟩,⟨⟨Z1181,(R (R Z6604 u37 37) u101 101),Z1181,Z1181⟩,Z2223,Z3433,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5303,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),(R Z6660 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2273 112),Z3498⟩,⟨⟨Z320,Z5658,Z320,Z320⟩,⟨(R Z1490 u21 21),Z6964,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u48 Z2471 48),Z3760⟩,⟨⟨Z620,(R Z5891 u75 75),Z620,Z620⟩,⟨(R Z1733 u50 50),(R (R Z7408 u82 82) u122 122),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2965,Z4739⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6392 u82 82) u122 122),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u48 Z2044 48),(R (R (R Z7770 u37 37) u101 101) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5110⟩⟩,⟨⟨⟨Z161,Z5347,Z161,Z161⟩,⟨(R Z1330 u10 10),(R (R Z6769 u75 75) u98 98),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2327,Z3561⟩,⟨⟨Z353,Z5707,Z353,Z353⟩,⟨(R u32 Z1535 32),(R (R Z7058 u75 75) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3806⟩,⟨⟨(R Z666 u69 69),(R Z6020 u122 122),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1818,(R (R Z7520 u82 82) u89 89),Z1818,Z1818⟩,Z3035,Z4867⟩,⟨⟨Z1015,Z6444,Z1015,Z1015⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z7807 u37 37) u101 101) u116 116),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3327,Z5167⟩⟩,⟨⟨⟨Z192,Z5412,Z192,Z192⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6837 u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u48 Z2363 48),Z3637⟩,⟨⟨(R u74 Z489 74),Z5786,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1600 96),(R (R (R Z7149 u37 37) u101 101) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u118 (R u114 Z2777 114) 118),Z3857⟩,⟨⟨Z737,(R (R Z6238 u75 75) u82 82),Z737,Z737⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7594 u98 98) u122 122),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3105,Z4950⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R (R Z6540 u37 37) u98 98) u101 101),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u74 Z2169 74),Z3386,Z5203⟩⟩,⟨⟨⟨Z272,Z5550,Z272,Z272⟩,⟨(R u96 Z1445 96),(R (R Z6893 u37 37) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2411 48),Z3680⟩,⟨⟨(R u74 Z511 74),Z5850,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1648 96),(R (R (R Z7359 u75 75) u98 98) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2833,Z3881⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6290 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1999 u37 37),(R (R (R (R Z7709 u37 37) u89 89) u101 101) u122 122),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z3164,Z5063⟩,⟨⟨(R u85 Z1189 85),(R (R (R Z6608 u37 37) u101 101) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2232,Z3439,Z5254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20549 ok20549)
