import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s17641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10805428250) (lf 57349) (lf 57349)) (node (lf 67623924949019) (lf 135247849472038) (lf 67623924949019) (lf 67623924949019)) (lf 778333) (lf 3277139)) (node (node (lf 918828892453707914) (lf 5534662808028219293704) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1630279) (lf 909834883848290372) (lf 1630279) (lf 1630279)) (lf 9298240007367613317292) (lf 8855220860888101011472)) (node (node (lf 32437539397643) (lf 891789696731332620) (lf 32437539397643) (lf 32437539397643)) (lf 61029271330831) (lf 69827243499579) (lf 8043699236229295472668)) (node (node (lf 3288719375) (lf 882787994900512790) (lf 3288719375) (lf 3288719375)) (lf 5973401685) (lf 3440913) (lf 9371909859828724056118))) (node (node (node (lf 2617368583) (lf 107762944606258) (lf 2617368583) (lf 2617368583)) (node (lf 8389107741) (lf 1126015363751493670) (lf 8389107741) (lf 8389107741)) (lf 1925349) (lf 3244397)) (node (node (lf 9346855575561) (lf 945830694041731080) (lf 9346855575561) (lf 9346855575561)) (node (lf 972891882211819716) (lf 909835983359918150) (lf 972891882211819716) (lf 972891882211819716)) (lf 16577896691) (lf 6863008534118911098904)) (node (node (lf 1302559) (lf 9002920912068589207564) (lf 1302559) (lf 1302559)) (lf 5436448785) (lf 114852675792889672658419804) (lf 7895990176750040891422)) (node (node (lf 16174686383) (lf 1107967979624923158) (lf 16174686383) (lf 16174686383)) (lf 51133398212635) (lf 3440925) (lf 88519813251080))) (node (node (node (lf 1006739467) (lf 108862456528966) (lf 1006739467) (lf 1006739467)) (node (lf 12819226783) (lf 945863679390810162) (lf 12819226783) (lf 12819226783)) (lf 909383) (lf 3244411)) (node (node (lf 98966516727954) (lf 909801898499457032) (lf 98966516727954) (lf 98966516727954)) (node (lf 1679437) (lf 9002956974950468698186) (lf 1679437) (lf 1679437)) (lf 139104664461525) (lf 6862900449926877265948)) (node (node (lf 270361) (lf 945833992576516110) (lf 270361) (lf 270361)) (lf 120410953392339) (lf 1153061709118423230) (lf 8043618172535514284062)) (node (node (lf 31339772796951) (lf 115454224252954) (lf 31339772796951) (lf 31339772796951)) (lf 1126021967331868874) (lf 3227955) (lf 88520082178060))) (node (node (node (lf 24740957921293) (lf 135250735710312) (lf 24740957921293) (lf 24740957921293)) (node (lf 1614019) (lf 1098993765584617522) (lf 1614019) (lf 1614019)) (lf 1639378441399271468) (lf 878304192388087836)) (node (node (lf 100615985504407) (lf 9224470989938833129480) (lf 100615985504407) (lf 100615985504407)) (node (lf 130306960629963) (lf 129749754937448) (lf 130306960629963) (lf 130306960629963)) (lf 136905775308983) (lf 9297933718055750565916)) (node (node (lf 10920940896786848227336) (lf 909805197034340366) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 16443482325) (lf 3326211) (lf 7896026211044618059816)) (node (node (lf 8120639541) (lf 115456103563290) (lf 8120639541) (lf 8120639541)) (lf 16980353237) (lf 3227973) (lf 909815645481811990)))) (node (node (node (node (lf 1204363) (lf 107762944606246) (lf 1204363) (lf 1204363)) (node (lf 137451705696443) (lf 1062958370958917670) (lf 137451705696443) (lf 137451705696443)) (lf 761937) (lf 3539285)) (node (node (lf 43432789811215) (lf 639585920856735752) (lf 43432789811215) (lf 43432789811215)) (node (lf 117661570228418) (lf 945863681269973060) (lf 117661570228418) (lf 117661570228418)) (lf 69826572574767) (lf 5829873772398985314328)) (node (node (lf 50031738740763) (lf 1125976880844259340) (lf 50031738740763) (lf 50031738740763)) (lf 114912858300615) (lf 140204713140467) (lf 8855419025868775440412)) (node (node (lf 7449468943) (lf 9224254824853300346902) (lf 7449468943) (lf 7449468943)) (lf 5973385241) (lf 3211543) (lf 8855364999165921312826))) (node (node (node (lf 13745036271623) (lf 10805428274) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992669) (lf 135247849914406) (lf 12684992669) (lf 12684992669)) (lf 133056612303042) (lf 3506545)) (node (node (lf 79724190736521) (lf 1107960283042988040) (lf 79724190736521) (lf 79724190736521)) (node (lf 1486237360290627659) (lf 945864780378947654) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16577880275) (lf 9371765728147973521432)) (node (node (lf 34636696870927) (lf 76973196771340) (lf 34636696870927) (lf 34636696870927)) (lf 14027448521) (lf 114852675792886373586534460) (lf 8043591150937750011934)) (node (node (lf 11879653521) (lf 1107967979624972310) (lf 11879653521) (lf 11879653521)) (lf 52232909840411) (lf 3522847) (lf 725157614727577612))) (node (node (node (lf 1812062219) (lf 111061479784522) (lf 1812062219) (lf 1812062219)) (node (lf 466993) (lf 1098986069003108402) (lf 466993) (lf 466993)) (lf 581671) (lf 3375485)) (node (node (lf 116560313417880) (lf 945830695921139720) (lf 116560313417880) (lf 116560313417880)) (node (lf 42336231399437) (lf 1107996566927245386) (lf 42336231399437) (lf 42336231399437)) (lf 9298276040563618382004) (lf 7822131141761518780444)) (node (node (lf 1319065) (lf 945833992576614414) (lf 1319065) (lf 1319065)) (lf 8929206032956583854226) (lf 1056889) (lf 9371783745845017919518)) (node (node (lf 65424633258023) (lf 945863679390810138) (lf 65424633258023) (lf 65424633258023)) (lf 6241869853) (lf 3391797) (lf 88520215707662))) (node (node (node (lf 42333143932933) (lf 135250735710318) (lf 42333143932933) (lf 42333143932933)) (node (lf 1613893) (lf 134148204068914) (lf 1613893) (lf 1613893)) (lf 130307900154029) (lf 7526956208386795044880)) (node (node (lf 963870386419859607) (lf 675616916899020812) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 130306960629957) (lf 134148204118120) (lf 130306960629957) (lf 130306960629957)) (lf 1117028513516011702) (lf 8043591149838238384156)) (node (node (lf 163830319906826) (lf 78072708399118) (lf 163830319906826) (lf 163830319906826)) (lf 47834326425623) (lf 3514795) (lf 9298140892434703007788)) (node (node (lf 12416639145) (lf 7382827034) (lf 12416639145) (lf 12416639145)) (lf 6376087631) (lf 3162443) (lf 1062938032812687382)))) (node (node (node (node (lf 872488965) (lf 17247830054) (lf 872488965) (lf 872488965)) (node (lf 4094124085) (lf 111057654333478) (lf 4094124085) (lf 4094124085)) (lf 106390194915959185433296928) (lf 3375457)) (node (node (lf 81605370723237347941498886) (lf 675614717875765256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 48933166948361) (lf 107759522349124) (lf 48933166948361) (lf 48933166948361)) (lf 62129856946281) (lf 6420178589958019465240)) (node (node (lf 1286173) (lf 882782500161093644) (lf 1286173) (lf 1286173)) (lf 122609439662223) (lf 9372081034555501002938) (lf 8043537107742221467678)) (node (node (lf 104465417232526) (lf 909809595483504662) (lf 104465417232526) (lf 104465417232526)) (lf 14564384969) (lf 3473689) (lf 9150566947541339553850))) (node (node (node (lf 79791760605864921497911300) (lf 909834887673495620) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228341791) (lf 1108015258624950310) (lf 4228341791) (lf 4228341791)) (lf 16443547845) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 74773770420232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 120410416455883) (lf 108859033976902) (lf 120410416455883) (lf 120410416455883)) (lf 68727329169461) (lf 8043618169236979400728)) (node (node (lf 86441664369572614550765582) (lf 1125976880844750860) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16174948553) (lf 9445872513899808129212) (lf 8855256897381701435422)) (node (node (lf 168229171806259) (lf 115454224154650) (lf 168229171806259) (lf 168229171806259)) (lf 67626072629275) (lf 3244331) (lf 88520081686540))) (node (node (node (lf 5033385995) (lf 115459526295634) (lf 5033385995) (lf 5033385995)) (node (lf 1564849) (lf 108859033698354) (lf 1564849) (lf 1564849)) (lf 16846266603) (lf 3539325)) (node (node (lf 47830836387863) (lf 74774173515784) (lf 47830836387863) (lf 47830836387863)) (node (lf 59928551661581) (lf 1062964968028962898) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 9150296715071022415900)) (node (node (lf 15302230184) (lf 1098956382188912654) (lf 15302230184) (lf 15302230184)) (lf 64327135158341) (lf 2105593) (lf 8043735266125826129950)) (node (node (lf 135802505322647) (lf 945864778902454298) (lf 135802505322647) (lf 135802505322647)) (lf 8389369933) (lf 3375425) (lf 945844441963970574))) (node (node (node (lf 81000834017453136196747268) (lf 630578717172793352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1459208065542299652) (lf 137447141654578) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 132507057627309) (lf 8043483056850111528976)) (node (node (lf 84628054252200188107210760) (lf 76972793479180) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8707854109071898132676) (lf 1126034055449444456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 113643749955257345633878072) (lf 7527109337371195686940)) (node (node (lf 3288702989) (lf 1098956382189502478) (lf 3288702989) (lf 3288702989)) (lf 119311441649815) (lf 3178765) (lf 7527109347266800336942)) (node (node (lf 12416524441) (lf 135247849963546) (lf 12416524441) (lf 12416524441)) (lf 6375989279) (lf 3342667) (lf 10804936730)))) (node (node (node (node (lf 1006706695) (lf 17247879206) (lf 1006706695) (lf 1006706695)) (node (lf 4094074909) (lf 115455700910118) (lf 4094074909) (lf 4094074909)) (lf 1810593) (lf 3490145)) (node (node (lf 927828394321764490) (lf 945830694041632776) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 119310502125765) (lf 1107993268392411204) (lf 119310502125765) (lf 119310502125765)) (lf 140753663525072) (lf 6715371531134182948888)) (node (node (lf 85837127663781805736280076) (lf 7748524300655548481548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 999913480378695822) (lf 2072701) (lf 8043555122140730982430)) (node (node (lf 3288670225) (lf 9224317875248083648534) (lf 3288670225) (lf 3288670225)) (lf 14564270233) (lf 3277083) (lf 137449759055994))) (node (node (node (lf 92369178460297) (lf 1098986072023400516) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228243487) (lf 1108019656671526950) (lf 4228243487) (lf 4228243487)) (lf 974953) (lf 3506553)) (node (node (lf 12147957907) (lf 9002893888271801679880) (lf 12147957907) (lf 12147957907)) (node (lf 8043708269824413548682) (lf 1107994367904038982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139104664576213) (lf 6346391615862070296604)) (node (node (lf 999903581619609742) (lf 675618016410648590) (lf 999903581619609742) (lf 999903581619609742)) (lf 1522266157846528083) (lf 115457138711704186097745982) (lf 7527109338470707314718)) (node (node (lf 1515701) (lf 134148203528218) (lf 1515701) (lf 1515701)) (lf 999920078253867210) (lf 3506477) (lf 945844441829752844))) (node (node (node (lf 13624270987) (lf 1126015366369067090) (lf 13624270987) (lf 13624270987)) (node (lf 1548449) (lf 111058056986674) (lf 1548449) (lf 1548449)) (lf 68727060930637) (lf 3473791)) (node (node (lf 47832447049751) (lf 9076861008551869251592) (lf 47832447049751) (lf 47832447049751)) (node (lf 114912724082829) (lf 1062964968163213394) (lf 114912724082829) (lf 114912724082829)) (lf 140204444672243) (lf 8043537106642709839900)) (node (node (lf 3154436103) (lf 882783599672721422) (lf 3154436103) (lf 3154436103)) (lf 16443416787) (lf 3227907) (lf 8855419026968287068190)) (node (node (lf 1107989974287310998) (lf 1126008766681628698) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14832853197) (lf 3506497) (lf 88520752676886))) (node (node (node (lf 112711552966797) (lf 630578722004631560) (lf 112711552966797) (lf 112711552966797)) (node (lf 954875284611965122) (lf 891820485338775620) (lf 954875284611965122) (lf 954875284611965122)) (lf 9298240007368016167116) (lf 7526983229984559317008)) (node (node (lf 119307280507017) (lf 76972793577484) (lf 119307280507017) (lf 119307280507017)) (lf 1695823) (lf 2056315) (lf 9150422815860589019164)) (node (node (lf 15906218125) (lf 909809593067290646) (lf 15906218125) (lf 15906218125)) (lf 135804653068487) (lf 3244303) (lf 8043618185729653817398)) (node (node (lf 67624059232283) (lf 6979731494) (lf 67624059232283) (lf 67624059232283)) (lf 14967070879) (lf 3457359) (lf 115459526115354))))) (node (node (node (node (node (lf 90117) (lf 134151224066074) (lf 90117) (lf 90117)) (node (lf 8254873627) (lf 107759119400998) (lf 8254873627) (lf 8254873627)) (lf 778329) (lf 3293523)) (node (node (lf 918828892453732493) (lf 639585916427550728) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 118211393167559) (lf 9002920942854914785348) (lf 118211393167559) (lf 118211393167559)) (lf 8523751535) (lf 6863008529720864587792)) (node (node (lf 50029725442059) (lf 945832893065084940) (lf 50029725442059) (lf 50029725442059)) (lf 100949364644900102929465414) (lf 1702429936701104186) (lf 8043708243428550230044)) (node (node (lf 3154436111) (lf 82470351814678) (lf 3154436111) (lf 3154436111)) (lf 5973401673) (lf 3457297) (lf 8043681238323460374586))) (node (node (node (lf 2617434119) (lf 108862456250418) (lf 2617434119) (lf 2617434119)) (node (lf 16980091067) (lf 129749620686886) (lf 16980091067) (lf 16980091067)) (lf 1990885) (lf 3285391)) (node (node (lf 82209907429036952849072140) (lf 74773770321928) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7969930299079227113608) (lf 909835983762571334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846332147) (lf 7896026202248525037592)) (node (node (lf 17044242358287) (lf 945832894541742092) (lf 17044242358287) (lf 17044242358287)) (lf 5436416017) (lf 114852675792889672658419772) (lf 8043564129339985739806)) (node (node (lf 11879686313) (lf 1062931982814380054) (lf 11879686313) (lf 11879686313)) (lf 67626206978075) (lf 3473693) (lf 891801246032773128))) (node (node (node (lf 1812045835) (lf 108862456578118) (lf 1812045835) (lf 1812045835)) (node (lf 516153) (lf 107759119401010) (lf 516153) (lf 516153)) (lf 909351) (lf 3277179)) (node (node (lf 116558702772370) (lf 909801898902110216) (lf 116558702772370) (lf 116558702772370)) (node (lf 44535388921925) (lf 1062960569982451786) (lf 44535388921925) (lf 44535388921925)) (lf 139104664461493) (lf 7379409283991684235292)) (node (node (lf 270353) (lf 78072305106958) (lf 270353) (lf 270353)) (lf 133605361361107) (lf 1153061708849987774) (lf 8855274911780210950174)) (node (node (lf 34638307680295) (lf 6979731482) (lf 34638307680295) (lf 34638307680295)) (lf 6241869909) (lf 3277107) (lf 1098966829160628236))) (node (node (node (lf 42333143965709) (lf 137449758998632) (lf 42333143965709) (lf 42333143965709)) (node (lf 1630403) (lf 1126015363751493682) (lf 1630403) (lf 1630403)) (lf 132507057873101) (lf 981891931620196380)) (node (node (lf 819742003801809042) (lf 7453124193896525578252) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 121509793849485) (lf 1099008059235991656) (lf 121509793849485) (lf 121509793849485)) (lf 140204310421719) (lf 6862972507520915324956)) (node (node (lf 11879653513) (lf 945833994053369870) (lf 11879653513) (lf 11879653513)) (lf 16443416773) (lf 3350935) (lf 8043618178033072422952)) (node (node (lf 3825541145) (lf 1098993765584617498) (lf 3825541145) (lf 3825541145)) (lf 14832803997) (lf 3293509) (lf 945844442500841494)))) (node (node (node (node (lf 1597579) (lf 108862456250406) (lf 1597579) (lf 1597579)) (node (lf 137451705696443) (lf 108859033698342) (lf 137451705696443) (lf 137451705696443)) (lf 1056857) (lf 3359063)) (node (node (lf 43433863553039) (lf 639585921259388936) (lf 43433863553039) (lf 43433863553039)) (node (lf 1646665) (lf 9002956971651933814852) (lf 1646665) (lf 1646665)) (lf 8523735119) (lf 6862891440528599253016)) (node (node (lf 10404224882845128286218) (lf 7453367388276404027404) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 114912858267791) (lf 140204713140459) (lf 9150566931048665137180)) (node (node (lf 91277957943850287122137102) (lf 891795196571336726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5973286937) (lf 3277079) (lf 8043735281518988918842))) (node (node (node (lf 13745036271621) (lf 135250735710258) (lf 13745036271621) (lf 13745036271621)) (node (lf 16980091053) (lf 137447141605414) (lf 16980091053) (lf 16980091053)) (lf 16443613413) (lf 3178869)) (node (node (lf 114908697059465) (lf 1125974681820905480) (lf 114908697059465) (lf 114908697059465)) (node (lf 1486230763086635018) (lf 9002956972751445442630) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16846315731) (lf 7527109335172172431384)) (node (node (lf 52228882915343) (lf 1125976880844701708) (lf 52228882915343) (lf 52228882915343)) (lf 16174948559) (lf 139105067245805) (lf 6863008537417445982238)) (node (node (lf 16174686377) (lf 1125982378402889750) (lf 16174686377) (lf 16174686377)) (lf 67626072694859) (lf 3457321) (lf 725162012774154252))) (node (node (node (lf 122891) (lf 1062960573539254346) (lf 122891) (lf 122891)) (node (lf 1056825) (lf 1126007667169984562) (lf 1056825) (lf 1056825)) (lf 8121098345) (lf 3391869)) (node (node (lf 1237015) (lf 9002956938666584981512) (lf 1237015) (lf 1237015)) (node (lf 59928551710733) (lf 1126010965705162826) (lf 59928551710733) (lf 59928551710733)) (lf 9150688575524852891828) (lf 7895918118056491204636)) (node (node (lf 1319057) (lf 78072305205262) (lf 1319057) (lf 1319057)) (lf 8929206034056095482002) (lf 1056881) (lf 8043681222930297585694)) (node (node (lf 65424633258007) (lf 1098986069003108378) (lf 65424633258007) (lf 65424633258007)) (lf 6241820749) (lf 3424565) (lf 88520215805966))) (node (node (node (lf 42334217674757) (lf 137449758998638) (lf 42334217674757) (lf 42334217674757)) (node (lf 46734412161093) (lf 135247849914418) (lf 46734412161093) (lf 46734412161093)) (lf 139104396091621) (lf 5829873768000938803216)) (node (node (lf 963870386419851410) (lf 8707538819708075819020) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 121509793800333) (lf 135247849963624) (lf 121509793800333) (lf 121509793800333)) (lf 1144050111280234678) (lf 6863008536317934354460)) (node (node (lf 163831125213194) (lf 1098956382189453326) (lf 163831125213194) (lf 163831125213194)) (lf 65426781003799) (lf 3522821) (lf 7600878309163263246382)) (node (node (lf 16711622839) (lf 134148204068890) (lf 16711622839) (lf 16711622839)) (lf 8523604059) (lf 3244363) (lf 88520753266710)))) (node (node (node (node (lf 4630585349) (lf 129753177489446) (lf 4630585349) (lf 4630585349)) (node (lf 4094124077) (lf 111058056986662) (lf 4094124077) (lf 4094124077)) (lf 1827037) (lf 3408225)) (node (node (lf 81605370723245044522893318) (lf 675614718278418440) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 57729259970569) (lf 1098986069003403332) (lf 57729259970569) (lf 57729259970569)) (lf 111225898279995991998988336) (lf 6862900447727854010392)) (node (node (lf 33537051025421) (lf 9002893890470824935436) (lf 33537051025421) (lf 33537051025421)) (lf 999913480378728646) (lf 9372081034554964132026) (lf 6420241643651337650206)) (node (node (lf 12752117902) (lf 945838392099880982) (lf 12752117902) (lf 12752117902)) (lf 14564368585) (lf 3490073) (lf 9298140900131284402234))) (node (node (node (lf 79791760605869319544422404) (lf 107762944901188) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8523341883) (lf 134148204118054) (lf 8523341883) (lf 8523341883)) (lf 2007269) (lf 3408249)) (node (node (lf 1237139) (lf 1098953083654127624) (lf 1237139) (lf 1237139)) (node (lf 129207314784459) (lf 1098987168515031110) (lf 129207314784459) (lf 129207314784459)) (lf 1675407239156768852) (lf 8855401009271242670104)) (node (node (lf 122606218043535) (lf 9076897039547911536652) (lf 122606218043535) (lf 122606218043535)) (lf 14027399313) (lf 9445872510601273245884) (lf 9150404802561591132190)) (node (node (lf 1482805) (lf 6979633178) (lf 1482805) (lf 1482805)) (lf 104576584825608357357895706) (lf 3260715) (lf 882794047046451212))) (node (node (node (lf 614411) (lf 1062964971585765458) (lf 614411) (lf 614411)) (node (lf 1564833) (lf 1098987168514752562) (lf 1564833) (lf 1564833)) (lf 15906726091) (lf 3359103)) (node (node (lf 47832447000599) (lf 1098953083654569992) (lf 47832447000599) (lf 47832447000599)) (node (lf 100344827939109294114947084) (lf 115456103743570) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523817079) (lf 9297870667660967264284)) (node (node (lf 15302295720) (lf 882783596854001678) (lf 15302295720) (lf 15302295720)) (lf 12544308438262711230546) (lf 2105585) (lf 8043744273325080887326)) (node (node (lf 104465954168982) (lf 108858631045146) (lf 104465954168982) (lf 104465954168982)) (lf 6241755165) (lf 3408193) (lf 88520216346638))) (node (node (node (lf 112709673787531) (lf 630578717978099720) (lf 112709673787531) (lf 112709673787531)) (node (lf 1459212463588810756) (lf 1126034055449444402) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 139104127590605) (lf 6346391609265000529936)) (node (node (lf 10330573028833030774792) (lf 1062926485121351692) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8117504253868195217548) (lf 1108015258624966764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445854497302812229816) (lf 7822257242551085383708)) (node (node (lf 7315234829) (lf 1107963581578461198) (lf 7315234829) (lf 7315234829)) (lf 135804116164807) (lf 3244301) (lf 8043618181331607306286)) (node (node (lf 16711622825) (lf 137447141654554) (lf 16711622825) (lf 16711622825)) (lf 8523603999) (lf 3457357) (lf 107762944606234)))) (node (node (node (node (lf 1543577607) (lf 134151224066086) (lf 1543577607) (lf 1543577607)) (node (lf 8389107765) (lf 1062964968028782630) (lf 8389107765) (lf 8389107765)) (lf 1777825) (lf 3514795)) (node (node (lf 927837190414786698) (lf 1098953083653931016) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 110514274869385) (lf 9076897070334237114436) (lf 110514274869385) (lf 110514274869385)) (lf 140753663525040) (lf 7527046284777389129752)) (node (node (lf 10478164998020239958028) (lf 891789699013197836) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 5436465229) (lf 68727732084845) (lf 6715398556030482104350)) (node (node (lf 7583703057) (lf 1062931982680129558) (lf 7583703057) (lf 7583703057)) (lf 16711884953) (lf 3293467) (lf 725156514947497992))) (node (node (node (lf 109961364504713) (lf 1126007669787672644) (lf 109961364504713) (lf 109961364504713)) (node (lf 8523341871) (lf 1126034055449444390) (lf 8523341871) (lf 8523341871)) (lf 860231) (lf 3539321)) (node (node (lf 12147990675) (lf 9076680864566774104072) (lf 12147990675) (lf 12147990675)) (node (lf 8634004080183119200394) (lf 1126008766681956422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104933028053) (lf 6420178592157042720796)) (node (node (lf 1318945) (lf 675618016813301774) (lf 1318945) (lf 1318945)) (lf 185823237144659) (lf 115457138711701987074490430) (lf 7600896314765679738910)) (node (node (lf 1548469) (lf 135247849373722) (lf 1548469) (lf 1548469)) (lf 1126021967399051474) (lf 3457327) (lf 1157540562351046668))) (node (node (node (lf 111060205011083) (lf 10805428328) (lf 111060205011083) (lf 111060205011083)) (node (lf 1515681) (lf 1098989367538040882) (lf 1515681) (lf 1515681)) (lf 68727060930605) (lf 3506559)) (node (node (lf 47832446984199) (lf 1107960283043577864) (lf 47832446984199) (lf 47832446984199)) (node (lf 121509793849541) (lf 1108000964973805650) (lf 121509793849541) (lf 121509793849541)) (lf 136905775538359) (lf 6862963500321660567580)) (node (node (lf 3691307015) (lf 9002893891570336563214) (lf 3691307015) (lf 3691307015)) (lf 14564368581) (lf 3260675) (lf 9150566932148176764958)) (node (node (lf 3825655861) (lf 111057654333466) (lf 3825655861) (lf 3825655861)) (lf 16980353243) (lf 3522881) (lf 88520752775190))) (node (node (node (lf 774704907479523466) (lf 9002641686692668473352) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1026932878649893058) (lf 9002902928456405270596) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8855504637150434525356) (lf 8043492064049366286352)) (node (node (lf 7969822190145161576584) (lf 76973196230668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 44535523139599) (lf 69827377979483) (lf 9297996768450533867548)) (node (node (lf 1062952877965025420) (lf 82470351716374) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 122609976533143) (lf 3293455) (lf 8855274924974350483510)) (node (node (lf 4228341787) (lf 129749620244518) (lf 4228341787) (lf 4228341787)) (lf 14967038159) (lf 3539279) (lf 141301337702426))))) (node (node (node (node (node (lf 90119) (lf 137449758998554) (lf 90119) (lf 90119)) (node (lf 12752224443) (lf 107759522054182) (lf 12752224443) (lf 12752224443)) (lf 778321) (lf 3342675)) (node (node (lf 1171471) (lf 639585917232857096) (lf 1171471) (lf 1171471)) (node (lf 113263121064130) (lf 9224281871739832057924) (lf 113263121064130) (lf 113263121064130)) (lf 7584211023) (lf 8043618164838932889616)) (node (node (lf 50031738724379) (lf 76972793675788) (lf 50031738724379) (lf 50031738724379)) (lf 100948774286038799349235726) (lf 1702428837122097210) (lf 8043735265026314502172)) (node (node (lf 7449468967) (lf 82470754467862) (lf 7449468967) (lf 7449468967)) (lf 5973401625) (lf 3490065) (lf 8043699252721969889338))) (node (node (node (lf 4764917767) (lf 115459526115378) (lf 4764917767) (lf 4764917767)) (node (lf 12685058205) (lf 7382827046) (lf 12685058205) (lf 12685058205)) (lf 1876163) (lf 3457393)) (node (node (lf 82209907429036952849072136) (lf 1062924286098194440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 972891882211803272) (lf 9002920943954426413126) (lf 972891882211803272) (lf 972891882211803272)) (lf 16443662547) (lf 8855256894083166552088)) (node (node (lf 34636696870935) (lf 9002956940865608237068) (lf 34636696870935) (lf 34636696870935)) (lf 7583965201) (lf 114852675792889672658288700) (lf 8855220868584682405918)) (node (node (lf 11879686289) (lf 9003074039953478221846) (lf 11879686289) (lf 11879686289)) (lf 67626341195859) (lf 3490077) (lf 945844441561317384))) (node (node (node (lf 106507) (lf 1107994370789785670) (lf 106507) (lf 106507)) (node (lf 499769) (lf 1062957271447273522) (lf 499769) (lf 499769)) (lf 974919) (lf 3309947)) (node (node (lf 116560313385106) (lf 9002920909869565952008) (lf 116560313385106) (lf 116560313385106)) (node (lf 51132458688581) (lf 111058057232458) (lf 51132458688581) (lf 51132458688581)) (lf 139104664330421) (lf 7526983236581629083676)) (node (node (lf 1319071) (lf 78068681326606) (lf 1319071) (lf 1319071)) (lf 133605361344659) (lf 1056895) (lf 9150422816960100646942)) (node (node (lf 34638307680279) (lf 7382384666) (lf 34638307680279) (lf 34638307680279)) (lf 6241869901) (lf 3309875) (lf 1107962482066202636))) (node (node (node (lf 42334217707533) (lf 129753177505900) (lf 42334217707533) (lf 42334217707533)) (node (lf 1663171) (lf 129749620686898) (lf 1663171) (lf 1663171)) (lf 132507057873069) (lf 878304192522305566)) (node (node (lf 963857191877664914) (lf 639588119879991308) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 130305886871693) (lf 1108015258624950376) (lf 130305886871693) (lf 130305886871693)) (lf 140204310192311) (lf 8043564128240474112028)) (node (node (lf 12416524425) (lf 945833994456023054) (lf 12416524425) (lf 12416524425)) (lf 9003002018649834406084) (lf 3449251) (lf 7527109346167288709164)) (node (node (lf 8120639529) (lf 1126015363751493658) (lf 8120639529) (lf 8120639529)) (lf 14832738461) (lf 3342661) (lf 88520753217558)))) (node (node (node (node (lf 1597587) (lf 111061479538726) (lf 1597587) (lf 1597587)) (node (lf 16778756283) (lf 1107994367903711270) (lf 16778756283) (lf 16778756283)) (lf 729121) (lf 3391835)) (node (node (lf 43433863667727) (lf 9076437670186895654920) (lf 43433863667727) (lf 43433863667727)) (node (lf 57729259987013) (lf 9224317900536851087428) (lf 57729259987013) (lf 57729259987013)) (lf 8523735087) (lf 7526974227183351070744)) (node (node (lf 10404369013426366930954) (lf 7748515293456293724172) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 122609439695047) (lf 139105067229403) (lf 9298140883638609985564)) (node (node (lf 12752126127) (lf 891795196973989910) (lf 12752126127) (lf 12752126127)) (lf 8120901657) (lf 3408153) (lf 8043744288718243676218))) (node (node (node (lf 22541666230281) (lf 137449758998578) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228341815) (lf 129749754937382) (lf 4228341815) (lf 4228341815)) (lf 15906676933) (lf 3309941)) (node (node (lf 7674638256168252850316) (lf 882780298319118344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1486237360156401674) (lf 9224317901636362715206) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 2007157) (lf 7822257240352062128152)) (node (node (lf 52231030431771) (lf 9076861010750892507148) (lf 52231030431771) (lf 52231030431771)) (lf 14027432137) (lf 9445872513900345131196) (lf 7527091324072197799966)) (node (node (lf 168228903354419) (lf 3355754522) (lf 168228903354419) (lf 168228903354419)) (lf 50033349713947) (lf 3162411) (lf 88520081489932))) (node (node (node (lf 5033287691) (lf 111061479833674) (lf 5033287691) (lf 5033287691)) (node (lf 96718788214909369626001440) (lf 945864778902454322) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66528037642313) (lf 3416479)) (node (node (lf 17044108140551) (lf 9224317867551502254088) (lf 17044108140551) (lf 17044108140551)) (node (lf 44535388872717) (lf 1062960570116702282) (lf 44535388872717) (lf 44535388872717)) (lf 9298262528114529304756) (lf 8043492070646436053020)) (node (node (lf 12148121769) (lf 1062927584633077774) (lf 12148121769) (lf 12148121769)) (lf 1744981) (lf 2105599) (lf 8043699237328807100446)) (node (node (lf 65424633159703) (lf 1126007667169984538) (lf 65424633159703) (lf 65424633159703)) (lf 8389369941) (lf 3359031) (lf 88520215904270))) (node (node (node (lf 42334217805837) (lf 5239505895649074839560) (lf 42334217805837) (lf 42334217805837)) (node (lf 46734412128261) (lf 137447141605426) (lf 46734412128261) (lf 46734412128261)) (lf 139104396091597) (lf 6715317483540607893520)) (node (node (lf 1253401) (lf 76968364294156) (lf 1253401) (lf 1253401)) (node (lf 130305886822541) (lf 137447141654632) (lf 130305886822541) (lf 130305886822541)) (lf 113643749955258445950812216) (lf 8043600157037493141532)) (node (node (lf 163831125229578) (lf 1107963581578412046) (lf 163831125229578) (lf 163831125229578)) (lf 103367511432038939215052822) (lf 3547567) (lf 7896026214343152943150)) (node (node (lf 12416622761) (lf 137447141605402) (lf 12416622761) (lf 12416622761)) (lf 6376087583) (lf 3260747) (lf 1107974029086474262)))) (node (node (node (node (lf 4630618117) (lf 10805428262) (lf 4630618117) (lf 4630618117)) (node (lf 4094124061) (lf 1107996566926999590) (lf 4094124061) (lf 4094124061)) (lf 1827033) (lf 3440993)) (node (node (lf 113810124955787) (lf 74769341038600) (lf 113810124955787) (lf 113810124955787)) (node (lf 99135754527527676485877768) (lf 1107993268392362052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 111225898279995991730552880) (lf 8043492068447412797464)) (node (node (lf 51129237069837) (lf 9076680866765797359628) (lf 51129237069837) (lf 51129237069837)) (lf 8191291231262545068174) (lf 9298289549712696230074) (lf 6862963501421172195358)) (node (node (lf 3288719405) (lf 945838392502534166) (lf 3288719405) (lf 3288719405)) (lf 16711885013) (lf 3522841) (lf 9371927876426256826426))) (node (node (node (lf 110512261177481) (lf 1062957275004371012) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228309023) (lf 135247849963558) (lf 4228309023) (lf 4228309023)) (lf 1876165) (lf 3424633)) (node (node (lf 1728659) (lf 7453367386077380771848) (lf 1728659) (lf 1728659)) (node (lf 120410282221707) (lf 1126008766681907270) (lf 120410282221707) (lf 120410282221707)) (lf 1675405039931916340) (lf 9371909843336049639448)) (node (node (lf 999887088878010510) (lf 9224470992137856385036) (lf 999887088878010510) (lf 999887088878010510)) (lf 1728595) (lf 115457138711704186634747966) (lf 9371765731446508404766)) (node (node (lf 11363716799950966136882) (lf 129749620146202) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 138003676356811) (lf 3309867) (lf 891801246301208588))) (node (node (node (lf 9597722763) (lf 115459526344786) (lf 9597722763) (lf 9597722763)) (node (lf 1548473) (lf 945866977925742642) (lf 1548473) (lf 1548473)) (lf 16846250187) (lf 3383707)) (node (node (lf 30238650327047) (lf 1125974681821446152) (lf 30238650327047) (lf 30238650327047)) (node (lf 100344827939109294114897932) (lf 1098993765584797778) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69827109511255) (lf 9371657643955939688476)) (node (node (lf 15302295724) (lf 78072305303566) (lf 15302295724) (lf 15302295724)) (lf 12544308438262711230532) (lf 3162371) (lf 8855401012569777553438)) (node (node (lf 135252682408119) (lf 108859033698330) (lf 135252682408119) (lf 135252682408119)) (lf 8389369885) (lf 3440961) (lf 88520216395790))) (node (node (node (lf 95118293049483) (lf 7748263089678137262088) (lf 95118293049483) (lf 95118293049483)) (node (lf 1459212463857246212) (lf 7453376426261984362564) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 139104127590573) (lf 6420178585559972954128)) (node (node (lf 10268893321) (lf 76969169698828) (lf 10268893321) (lf 10268893321)) (node (lf 8707854109071898132620) (lf 1126035154961088622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153058410315055288) (lf 8043618171436002656284)) (node (node (lf 11068532865974057410572) (lf 82470351618070) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 118211661586583) (lf 3293453) (lf 8043708253324154880046)) (node (node (lf 1531963) (lf 1126034055449444378) (lf 1531963) (lf 1531963)) (lf 14967070935) (lf 3490125) (lf 108862456250394)))) (node (node (node (node (lf 2617319431) (lf 135250735710246) (lf 2617319431) (lf 2617319431)) (node (lf 4094009373) (lf 115456103563302) (lf 4094009373) (lf 4094009373)) (lf 1712289) (lf 3539297)) (node (node (lf 927837191354318991) (lf 1107960283042889736) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 114912455614601) (lf 9224471022924181962820) (lf 114912455614601) (lf 114912455614601)) (lf 140753663295664) (lf 7600842268271616311320)) (node (node (lf 14832345229) (lf 9002902897670079692812) (lf 14832345229) (lf 14832345229)) (lf 5436465169) (lf 68727732084797) (lf 6862972508620426952734)) (node (node (lf 11879702697) (lf 82470754910230) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3326235) (lf 725157614459142152))) (node (node (node (lf 900812294652559497) (lf 909835981346619425) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8523341855) (lf 891820483057057842) (lf 8523341855) (lf 8523341855)) (lf 860199) (lf 3187075)) (node (node (lf 14295670931) (lf 9224254817156718952456) (lf 14295670931) (lf 14295670931)) (node (lf 8634058123378647646346) (lf 9224471024023693590598) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139104933028021) (lf 6641539521041959993372)) (node (node (lf 270367) (lf 9002686725987477143566) (lf 270367) (lf 270367)) (lf 185823505580115) (lf 140204578889951) (lf 7822257243650597011486)) (node (node (lf 2007221) (lf 137447141064730) (lf 2007221) (lf 2007221)) (lf 1126021967399051466) (lf 3162419) (lf 88520082128908))) (node (node (node (lf 1155085) (lf 17247879272) (lf 1155085) (lf 1155085)) (node (lf 1450145) (lf 115455700910130) (lf 1450145) (lf 1450145)) (lf 68726792233005) (lf 3539327)) (node (node (lf 10256632915856673923078) (lf 1125974681821495304) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 130305886871749) (lf 1126015363751723090) (lf 130305886871749) (lf 130305886871749)) (lf 140204444672215) (lf 7527046286976412385308)) (node (node (lf 1384489) (lf 9224254820455253835790) (lf 1384489) (lf 1384489)) (lf 16443449557) (lf 3293443) (lf 9298140884738121613342)) (node (node (lf 3825655833) (lf 111058056986650) (lf 3825655833) (lf 3825655833)) (lf 14832853149) (lf 3547567) (lf 882794047717539862))) (node (node (node (lf 918820095555379338) (lf 9076428662987640897544) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1026937276696404162) (lf 9224263857341322543172) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9298240007368015970476) (lf 6862963493724590800912)) (node (node (lf 32437673631771) (lf 1107962482066243596) (lf 32437673631771) (lf 32437673631771)) (lf 52232104534031) (lf 69827377979451) (lf 9371783744745506291740)) (node (node (lf 1433647) (lf 82470754369558) (lf 1433647) (lf 1433647)) (lf 135804116066455) (lf 3375377) (lf 8855401025763917086774)) (node (node (lf 3959840795) (lf 7382384678) (lf 3959840795) (lf 3959840795)) (lf 14967038111) (lf 3162451) (lf 10805379098))))) (node (node (node (node (node (lf 141837671120900) (lf 10804936742) (lf 141837671120900) (lf 141837671120900)) (node (lf 137451705696443) (lf 108858631045158) (lf 137451705696443) (lf 137451705696443)) (lf 761945) (lf 3391829)) (node (node (lf 25840603766799) (lf 7453124191697502322696) (lf 25840603766799) (lf 25840603766799)) (node (lf 117661167575234) (lf 945863680867319876) (lf 117661167575234) (lf 117661167575234)) (lf 69826572574799) (lf 8043708236831480463376)) (node (node (lf 32437673615371) (lf 1098955282677383180) (lf 32437673615371) (lf 32437673615371)) (lf 100949364644900102929432590) (lf 1702429936633724986) (lf 8043744272225569259548)) (node (node (lf 4228243471) (lf 9002893895968383074326) (lf 4228243471) (lf 4228243471)) (lf 5973385289) (lf 3522833) (lf 8043708259921224646714))) (node (node (node (lf 1122313) (lf 10805379122) (lf 1122313) (lf 1122313)) (node (lf 16980091061) (lf 134148204068902) (lf 16980091061) (lf 16980091061)) (lf 1990891) (lf 3482023)) (node (node (lf 82209907429036952849055752) (lf 74774172975112) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1663051) (lf 9224281872839343685702) (lf 1663051) (lf 1663051)) (lf 16846348531) (lf 9150404799263056248856)) (node (node (lf 52228882915351) (lf 9224317869750525509644) (lf 52228882915351) (lf 52228882915351)) (lf 14027448525) (lf 114852675792889672121417788) (lf 6862999530218191224862)) (node (node (lf 16174686381) (lf 1098960780236013590) (lf 16174686381) (lf 16174686381)) (lf 52232909905947) (lf 3490079) (lf 88519813693448))) (node (node (node (lf 5033271307) (lf 945866983227408458) (lf 5033271307) (lf 5033271307)) (node (lf 499761) (lf 107759522054194) (lf 499761) (lf 499761)) (lf 974887) (lf 3342715)) (node (node (lf 116560313417874) (lf 945830695518486536) (lf 116560313417874) (lf 116560313417874)) (node (lf 59928551710789) (lf 1098989367538286666) (lf 59928551710789) (lf 59928551710789)) (lf 9298276040563618513076) (lf 7600770212876601507868)) (node (node (lf 1319069) (lf 909805195020779534) (lf 1319069) (lf 1319069)) (lf 8929188018558074372242) (lf 1056893) (lf 9297996769550045495326)) (node (node (lf 30239992635415) (lf 909834881834975258) (lf 30239992635415) (lf 30239992635415)) (lf 8389369947) (lf 3326259) (lf 1125988426924900364))) (node (node (node (lf 24740957888517) (lf 1126029660020228204) (lf 24740957888517) (lf 24740957888517)) (node (lf 1728707) (lf 7382827058) (lf 1728707) (lf 1728707)) (lf 139104127639725) (lf 981891931754414110)) (node (node (lf 963870386017198226) (lf 7231799293808627335180) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 114912724033677) (lf 1126029657402867816) (lf 114912724033677) (lf 114912724033677)) (lf 1144050661371822294) (lf 6862999529118679597084)) (node (node (lf 101166882300040) (lf 9002956941965119864846) (lf 101166882300040) (lf 101166882300040)) (lf 1761367) (lf 3482023) (lf 8043618180232095678508)) (node (node (lf 8120639513) (lf 129749620686874) (lf 8120639513) (lf 8120639513)) (lf 6376087639) (lf 3424585) (lf 141297311350806)))) (node (node (node (node (lf 13020315786) (lf 115459526115366) (lf 13020315786) (lf 13020315786)) (node (lf 16778772667) (lf 945866977925742630) (lf 16778772667) (lf 16778772667)) (lf 1056849) (lf 3318163)) (node (node (lf 81605370651179753903570950) (lf 675614713446580232) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 40136939708425) (lf 1062957271447568452) (lf 40136939708425) (lf 40136939708425)) (lf 69826438094895) (lf 8043483061248158040088)) (node (node (lf 10404369013426501148682) (lf 882782499758440460) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 113813078204559) (lf 9372081034555501134042) (lf 9371927859933582409756)) (node (node (lf 11812593806) (lf 909809595080851478) (lf 11812593806) (lf 11812593806)) (lf 14564384981) (lf 3424537) (lf 8855419042361449857082))) (node (node (node (lf 40133852274697) (lf 891820489163980868) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341807) (lf 1099008059235991590) (lf 4228341807) (lf 4228341807)) (lf 1941733) (lf 3342709)) (node (node (lf 7674638256168252850312) (lf 945830694041829384) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1486237360290619402) (lf 1062958370959196230) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 68727597867061) (lf 7896044216647034552344)) (node (node (lf 86441664369572614550798358) (lf 1107962482066833420) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027432081) (lf 9445872513900345000124) (lf 8043600158137004769310)) (node (node (lf 168229171789875) (lf 111055640772634) (lf 168229171789875) (lf 168229171789875)) (lf 67626072694811) (lf 3195179) (lf 88520081588236))) (node (node (node (lf 221195) (lf 1107996569813041226) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 108858631045170) (lf 1564861) (lf 1564861)) (lf 66528037642281) (lf 3506557)) (node (node (lf 30238650343447) (lf 1062924286098735112) (lf 30238650343447) (lf 30238650343447)) (node (lf 51132458639373) (lf 1126010965705211978) (lf 51132458639373) (lf 51132458639373)) (lf 9298276040562678857908) (lf 8855148809891132719132)) (node (node (lf 15369412781) (lf 78072707858446) (lf 15369412781) (lf 15369412781)) (lf 51132995625029) (lf 2105597) (lf 8043708244528061857822)) (node (node (lf 93696104730989123407855638) (lf 909835981346619418) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820701) (lf 3350935) (lf 882794047180668942))) (node (node (node (lf 81000834017446539126980612) (lf 630578716367486984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1459212463857270853) (lf 134148204118066) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139104396091565) (lf 6862891436130552741904)) (node (node (lf 10330573028833030774806) (lf 882782497342177292) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 130306960629901) (lf 1108019656671527016) (lf 130306960629901) (lf 130306960629901)) (lf 113643749955258445145505848) (lf 7379535384781250838556)) (node (node (lf 1417261) (lf 1125977980356329486) (lf 1417261) (lf 1417261)) (lf 135804250415303) (lf 3178761) (lf 9371765740242601426990)) (node (node (lf 16711622837) (lf 129749754937370) (lf 16711622837) (lf 16711622837)) (lf 8523604055) (lf 3293515) (lf 10804838426)))) (node (node (node (node (lf 1170973287317045253) (lf 8657944614) (lf 1170973287317045253) (lf 1170973287317045253)) (node (lf 8389107771) (lf 1126010965704917030) (lf 8389107771) (lf 8389107771)) (lf 1826977) (lf 3473761)) (node (node (lf 783713206245908618) (lf 882780298318921736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 114912455614661) (lf 1126007667170279492) (lf 114912455614661) (lf 114912455614661)) (lf 111225898279994892218925104) (lf 8855148807692109463576)) (node (node (lf 10478164998020239958042) (lf 9224254819355742208012) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 999913480378728590) (lf 9372076526007534436538) (lf 7527046288075924013086)) (node (node (lf 3288702993) (lf 9002956946363166375958) (lf 3288702993) (lf 3288702993)) (lf 16711885001) (lf 3244315) (lf 88520082333708))) (node (node (node (lf 110512261243017) (lf 107762944950340) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341879) (lf 137447141654566) (lf 8523341879) (lf 8523341879)) (lf 909417) (lf 3449251)) (node (node (lf 14161207443) (lf 7748515291257270468616) (lf 14161207443) (lf 14161207443)) (node (lf 129207314800843) (lf 1098987168515080262) (lf 129207314800843) (lf 129207314800843)) (lf 1675407238955171892) (lf 6198817663272125448220)) (node (node (lf 999903581619609750) (lf 675618011981463566) (lf 999903581619609750) (lf 999903581619609750)) (lf 50033618231379) (lf 115457138711704186634616894) (lf 7379535385880762466334)) (node (node (lf 1387172460931514421) (lf 7382286362) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 138003407855819) (lf 3326251) (lf 909815644810723340))) (node (node (node (lf 13624254603) (lf 1108000967859552338) (lf 13624254603) (lf 13624254603)) (node (lf 1548465) (lf 111057654333490) (lf 1548465) (lf 1548465)) (lf 1941613) (lf 3408255)) (node (node (lf 47830836371463) (lf 1062924286232985608) (lf 47830836371463) (lf 47830836371463)) (node (lf 114912724082885) (lf 1126015363751673938) (lf 114912724082885) (lf 114912724082885)) (lf 66528440148023) (lf 6862945485923151052828)) (node (node (lf 3691372583) (lf 882783599270068238) (lf 3691372583) (lf 3691372583)) (lf 14295916741) (lf 3195139) (lf 9371909846634584522782)) (node (node (lf 1107989974287310998) (lf 1098987168514752538) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14832853205) (lf 3473729) (lf 1107974028549603342))) (node (node (node (lf 112711552835723) (lf 630578721601978376) (lf 112711552835723) (lf 112711552835723)) (node (lf 117111747322053) (lf 7748524331441874059332) (lf 117111747322053) (lf 117111747322053)) (lf 139104127393965) (lf 6862900443329807499280)) (node (node (lf 14563877015) (lf 945832893064986636) (lf 14563877015) (lf 14563877015)) (lf 8707854109071898083468) (lf 1153058410180837560) (lf 8855274910680699322396)) (node (node (lf 12684992653) (lf 82470754271254) (lf 12684992653) (lf 12684992653)) (lf 135804116164759) (lf 3211535) (lf 8043618184630142189620)) (node (node (lf 4094124059) (lf 115454224252966) (lf 4094124059) (lf 4094124059)) (lf 14967070927) (lf 3539277) (lf 111061479538714)))) (node (node (node (node (lf 1543626759) (lf 137449758998566) (lf 1543626759) (lf 1543626759)) (node (lf 8389107757) (lf 1108000964973576230) (lf 8389107757) (lf 8389107757)) (lf 9445732885817342951584) (lf 3178861)) (node (node (lf 927837191354310794) (lf 74770146443272) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 119310502125705) (lf 7748542346939895201862) (lf 119310502125705) (lf 119310502125705)) (lf 1153054011597390000) (lf 7895990173451506008088)) (node (node (lf 990895282853224588) (lf 909804097522712588) (lf 990895282853224588) (lf 990895282853224588)) (lf 7583965261) (lf 68727329366109) (lf 7600842271570151194654)) (node (node (lf 11879702673) (lf 1098960780235964438) (lf 11879702673) (lf 11879702673)) (lf 51133398278171) (lf 3391773) (lf 88519813054472))) (node (node (node (lf 1138699) (lf 945864784204152902) (lf 1138699) (lf 1138699)) (node (lf 12819292319) (lf 909834881834975282) (lf 12819292319) (lf 12819292319)) (lf 974959) (lf 3219847)) (node (node (lf 14295670937) (lf 7748542312855034740744) (lf 14295670937) (lf 14295670937)) (node (lf 8634058124478159274122) (lf 945866979402203210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905641074869) (lf 6715326497336932417564)) (node (node (lf 270365) (lf 78067875921934) (lf 270365) (lf 270365)) (lf 185823505596499) (lf 9445881521099733975230) (lf 7896044219945569435678)) (node (node (lf 1499191) (lf 107756703334426) (lf 1499191) (lf 1499191)) (lf 1126020867820241098) (lf 3195187) (lf 1062938032141598732))) (node (node (node (lf 42332338626565) (lf 135247849914401) (lf 42332338626565) (lf 42332338626565)) (node (lf 9445588753034933305504) (lf 115456103563314) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1639378441600868396) (lf 878288799225069596)) (node (node (lf 10256777044239291965446) (lf 9076897037348888281096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 112713566560397) (lf 9224471030620763357266) (lf 112713566560397) (lf 112713566560397)) (lf 140204444672183) (lf 8043555121041219354652)) (node (node (lf 57727112241161) (lf 7748542316153569624078) (lf 57727112241161) (lf 57727112241161)) (lf 14832804037) (lf 3318163) (lf 9371927861033094037534)) (node (node (lf 3825639449) (lf 115455700910106) (lf 3825639449) (lf 3825639449)) (lf 14832804045) (lf 3178821) (lf 909809593067249686))) (node (node (node (lf 918828891648401546) (lf 9224002615577585745928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1026937276964839618) (lf 7748542345840383574084) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9298226494919463764140) (lf 8043564121643404345360)) (node (node (lf 50029859676187) (lf 882782497342373900) (lf 50029859676187) (lf 50029859676187)) (lf 61028197556239) (lf 68727731871803) (lf 8043681221830785957916)) (node (node (lf 3288719399) (lf 1107967979624382486) (lf 3288719399) (lf 3288719399)) (lf 9076798002144061571222) (lf 3408145) (lf 9150548930943806783542)) (node (node (lf 8254873651) (lf 134148203626534) (lf 8254873651) (lf 8254873651)) (lf 14966972575) (lf 3227987) (lf 129749620105242))))))
set_option maxRecDepth 524288 in
private def p17641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62e0c585bb0aa918ae21a827e8bf705cc1658460860f17ec1834627875a07f415781b10c47171c2f84621875a0cfa30ec4810bb10f661ec83ba87cb04fc1f2461b86462dd2247c48f0cfd160e0a085828c2f04fc38741b7843206da30ac13f1651183e1c48b5e8bbb04fc59645cf87122dda29cc54716d913c62a484f089df15242774119827e046208bc13f022d14de2a285368a6b151429c45238a8a14d2276c54909d9050e2a38522814f050c05340a38286028a079c14101e503be0a080ee81e3050407845258a8e1492294c5470a5114862a385208a4f151c29344938a96124a00bc5dd002d169e30d85a68aaf173c2ab45c78b9e171a2cec5cf0b39166e307859a8aeb183c2ba45f98c4e17e22f9c6270be516ee31385ba8bcf18dc2f3460d8c9a18322ccc6230b31184e31886208ae718c42b946118c7a18aa208c61d0821176630b84108baf1854208456b8c2610422b0c611082109362ec824c8aab175c12640178ad6005a003c555000d155e2b080068aa3155c003412f827a04ba052c143014904c609e81308a9f153c5b843978aa20e5a5a4c26116d515961328564964b050c59245538a962d422a6c26116910a8e1c982a2865b0cb45a540b1829602c2057c14b015d09ee130827a815b052c056411f828e047a15dc265057504de0a28136893b154c24e449b8aa6126a24cc553093109e6130827884ff098413f434784ce0d1a143c263050d0a1613182848693099c1a4434b84ce0d2a15fc265057d0ae613282b8857b099415e45338a9e14ca27bc55109ed150e2a6854289eb154427a44f38aa213ca09cc145027115062a685408a7f153429f45318a9e14c2297c54f0a5d14b62a7852c80f308a403c4b0988722892303c1b1032605aa2edc24d0822181c2ed45d18ba20932581c24d0bba176a2e1c1b102da064e58185c2831f063c12881928af301242bc455b8ab6001a2bdc60f0af5190e31186428ed301441d882ae8d03141c591833e8cff121c34080890e4919f636d80630cf902363b384fd0ed1022e045867b011a19fa045c08901161c8a2bcc123003e024c0038b090af12dde09f81e301e52dd6017819700c2195225cc4b9098210a25b9c32d07b2107a24ac54b09292dc626283e10a5d2dbe2a781ef097a13ca5b6c2210a4d2dae216827a8b6f0e441fd8329083d046e0a1806307a6046a252c13f043a018408d410b800e16dc0854359894a099c05a83590691160e0f3838d0822160c077456580ae0ae20f2c14303ce0e342b280a482c307940b04b6985be2d9e02b807c96bf0f3c26745858c361612592c19b064a028a387c3d516be1c3c294437586ea03923cac263053609ea387c64f0b4b186c2d246fd894210a236ac7950e1e1bf408486d48f2b2d9c3a480ff0f2916a613b82f68adb15b42d44497964a125a5b3c10501fa1d7a5b2c20302d52d8e14d803a84fb10d413e4b53827e046a2d5c6270b55133e0a084ce8b1f18dc2c745d58baa093232ac14116a516062c786370b01173632a85cc8b27186c2c94b6180b2003a5afc22102352d7620885838b1e18dc30a45678ace160a5adc261085a09fa267c0f3099e046a587c33b161e06b25acc433098d167e130859e96af0ebc5a746258866054a2cfc36316ad161e2b68586836f04fc0db458d886606f40aa44cf8b3e19342c644818ace189223ec481084211f2264c4cf084613225abc43104fd2d5602b800e96a7029c2b2c5810aca163c0794b5183360c9424b464b8c9a192a1a9c3530ad218ca2f1c60f0bc516562b68594969f07fc5884b4d867e180600386010c46156a2b7c63d0add1b861d5833c843f087c10b82130dc1087e36d821f0df50a8e19682a287cb0f9408d45b9882216e41aa42a384ee0a8a18ac26106520fdc5a48315083e0ac41c9827e969709dc1ef82f2893f154c24f4b4987ae0f6413f45d38ba6093218ac329062a107a5a3c4ab0779243e21e890e8ca7098413e46358ca6093209ac14502690c5614c83148c3307fc0d846078ada18722fac5650c690f96208859f0c9a184a03cc14707ca01e408f45b98c2615a6326860685ab15a430c841082eb087c1e8845d02ea0b542dc861b0be9194e2e8863f8caa194a2c4c63f0b11172632685c8872f0e5c27a4b45875e2d0e19e8b41821e17fc2cbc6310b2d172e228847a836f046c0db85a10c6e172a59fc4a708512cf61c9832d167709dc1524b3988a210a259bc263001d2c0e31185b287332c0c0b540fb82920e6407d4b35867a2cce1568b318bd617fa597c003021e14142cd860f0c892cb61108b28965718c42bc453b8a8a14ea594c54707aa093408d85d3164f19342cf4b25849a189431385d6964717fc320c6310c81182e32a860a8513098c1444b218b5a187e31e861e8b17188c2c545598ab2001a58fc053055e2c0c0b64b1d8096060c0b645b79612165a2b1c5630b6d157e2da855d800e157c2ae45778c7e15da2f5c6310bd52c6e13282df04fd2c662ef85fc962f06bc587833c8c07183c3014b158c461802589c0b3001d2c4619f81b1161f180c30785c48ae318f42b84b0d8c46170a585c2ad000e17ac584c6310ab12c1e02982ac960b2bfc1384b038b6a17be30785ee96030b1c1564aff8bd2177e31e85de95fb0154054809a95f701540074af9809e05b22d8c6310b612bde027818502d9) (ReplayFast.packedGroup 6 0x107412e85bb1606197429d84d10f1a30de24f878e8f1b04ec0a486b102961a1420d825b064a176c1c684f50f2116ee0a2874107e608f40a486b102961a142a2841b04b604ec0ee81e703be1de43c88777186a1e3c19284f518621344270878b0a761e341c085ba986b107412e849e986705140a386d50832096427c853117da13ec20e825d093e120c3c74b83819e07745c1813097db05140a3850109fa2fba27dc145028e13ec5eacbed0e8d093e16f8bd5057a0c54127827a8a9f0a14144828b06ce153a558c443089210f45584c07985a301a5bfc04b16fd30c60f784bf09ed30be0278556985b0a1c19482889857129c22885168af715ec0b64b418fc20ebc5a04ba180a62e82614c451094614ac28a4399808a05cc165839884e3004c1384c278b8217fc0d7833d036630961a680c698470b7c15c422388aa088a610c2990ca52c8e1b98288908b0cf459185048eaf107420c82f10ead1e060c680968efb11043e047578296051c03e47558eaa010461047558f52010c3e446b3828a05243be8755019e1aca35ac14502921e043ab80cf0d69207640e8845088e202a40ec449088a2072602c0031809308602487ac983f052c0a2830f01313076421844908822052417c82f088220da421c8430886202a60dcc17029605140a3803f0096306c02780450f5a01f415880989837013c3e44c1988861f521bac145029202dc1ba4c1780a6013c3fb47a38f461eba42ac83f0882215260ac58f0ba9304e11085248f6b1ebc22187c08f4711243da428d85260a343d14c1182f205523f0c3af067d073640681cd0fc112560cd8325092916060f3838d01e2160405241e985860b142eb419d83d206740b34c0f83ce13b258cc3af06790e4e1c9838f050d0f7615e8309061a02bc1ee83ba8a9f0cec1efcb1904e509f6185831104fa083c14c8286844f089c2a7431580b20c3c15d427d84c60a0c18a827b07be09f25d8c7e717621272606c455167d302e1b4833a981310d40a94c07854a0a1a37ec4330df930161a88806980702d40614c018a22145c2518532862b0c541fd827d071e083a5ffc28505120e461fa839097972044292416582ca054a598c59d0be100c605080308fcf0cc424e441f86fa039a138c28f04e10e461c8841e89b72cc419f41eb83d61f9c27b84db17952ff616d8299041d201e403827497f716341b2480796320cf2195c449100d068619581a109391266198849897f30ff409a4bf7876e0af2155c2c705552fd602c845505792f060f584f6881b101c205840d09fa08cc5e04bf383e613da08cc3d50c962c9c293820302312dce0f084af09d92ca61be828880df05cc0378b2917851cc61db84ab057a00241a445b785da09ea057c08100fa06940574589803e15dc2c4809316d6037a20fc73116e50c5639885b6849f1cc418a420f8e62107a106c20d049e083a5f8c39d05f20afa5f7cbeb0eb92fb607f86fa8ecb171c0d7471982e62f0a380c7010e9a03f43c246dd8eca1b7407e87168e2b1ae438c81050e292f4615782f917a20a225f5c79301fa1c325f4c1ff0b852f9e30f85e897cb0eb419e4be380a20aba5f0c5f50bad2f7e1a8827297bb014c1ccc399160d2f6e1608080884b1094589445d88ba09ba2bdc57b01252f6639f872b01a61a4a3a4c4fb0e912f5e0248b9097ab015c16f82ba96a301445a84bd389a214da5e8c367067d2f3e1388bcd8bbe16b25e5c42b08512bfe1388aff05552f262af816c978f190c2d94bc58c86141a19ccba70671217621784289023192c2b547318e62204442e4731886e1cc240cc3ab067d1cc621e88188557014c15546a58d4a03443984811888620422b9c0410ae50aa617c82a8978701140b447e783d613d2112c11f044a03123f2c09f0132067e0cf80b084bf1f9c3f2825e927f23b402a893e978314945dfc64b0ba52ef62af816a96e32dc40aa4bbb802a1c3a5dcc3ff02710e5e0f98396976f04dc04f47bb8f761ee412f47fb8ff61fe412f4bb58abe05a25d5c351096d17f65d585e10bd60aac17c85fd05112e8600385df17412ece0d3849e97630cac14246358c6a14d25d7c5eb05592eb61ce833c96fb014c5be85b50b8a19325d5c26f05160a1c2fec3670bf901be0b9806e97530cec5d3c28b06ce0a1a5d2c1fd0b852e5e5cb89b29747004c00d855897430b1c13a470f8ab22e442f5870e973f06c4287cb0d0ab5088e28b850f044614ca5cec1fd03612e6e0e581b0832705ac0c981ae97330a6c1434b81970209d2387c70f05552e5e0fe89f8972b111c21c8a029727177c13845fd867617fc2fe85eb0bbe0aac387826e97232e041384b8f855e2cc419e4b8d961a06c22bdc57b0b692e2e300833a97130a2c1374b09888e2c225c3c29b0ca5144e14b82848a23144c2138510970b06240b44b09887e2c225c1c5a70499048617c8121013d2e062ef800696ff060c0b44b7d8c0617bc1d68b07067a2dee160834d0c5506b62ae85c503592de621a815496ef14242144b75896a18442de42eb85d609fa5b8c1b3035d2db61578b6b86ce2d7e17c828896a30eb4142828705f20d9c1578b310c412d2e1638b2d875a18845988b06965315d42da470f851619fe17c82848ae7006405080110ab215cc037462780a6189a326c1fd0c7b06bc0b58637836605bc0aa463186a20cea2ddc2d50cb5)) (q (ReplayFast.packedGroup 6 0x1b542a2814b0cde0c9420c8259039e14cc25685311802115434581e7071a112c09d884909e20e845f041cf828e040407f8c350dee03a404681618a22219c435849110c503a60a3810101fe107412e80e9093e1bda074c10101fe105c0a382530a86150426880e90df205841e386fb0a16073a0b0c1010d160e340f3814b028e03fc33783250336152c0b083ed0276096420c85bb0bb60b5422786390dae13b425685330d26087c10d814d0dcd03a6129814701fe1a2c12d814504b209740a4822f03321bac07480cf0fd21fac248825e839f051c330825908320f1c1e186fb0de612e42994161828e040407f82390a461b8a080c101083a097461b814902021ac40b08791071a079c0e781470dea052c34281450e8204ec0cd83250b2204b410c821d02261ddc3b386550b5700b40a687628b230524358814b0d0a05143a08129024a08e411a85810ee61de40cec027005a06743b1412d825a0c940cd85db049a04542c28593164a048c077412d833604b20f1c19b071a079c11081e3025b04b4093824d0b2603ba0f1c22107aa0c940cd838d03ce176c092858282c3073c08081490d62051c0a58685028a1d04046841b0b5605840f181dd03be1d8c3bc8777186a08bc3c786d5064a0fcc5f981490d62051c37a81450e8204ec25684bf097a1e2c5f583cf07122f2a0e7c101083a09742a58c3682c3040430485ab02c2052435881470dea052c34281450e82023420d825b027609342e985930c9616443b1802d0b9e1e2c0e784f68b23040430485ab02c2052c342808d186a1644192878e8c1305143a08147047a08d436a822f0ef116ae0a381010dea05143a082590832086411087770c122faa2c8c1490d62051c37a81450e82106c09d824d0ba6164c3258bf3039e1e2c1e783890bb6049c077453f8b260e2c38641cf895a12ec5f583d50a4905860a58685033630d43c74101811a052c0a2813b028e1a540e780fd042a19ec08084030816101c1c48385071a1d443a9875b02c2066436a84af09ba2c0c0cd863a89bb106c0a281e303be1c4439484bf17e512be20d825b028a1974328853709a213cc25684bb095d066620b825309ba150a0b0c145028e08b4119872f045e1b52080c145039e03f40a5867b042a1a5409d814702021c4431a86d5186a1d642a5853f045a1cbc117875b089e078c0cc802d01e616442d581608a7f078c29f46358d2a078c0a5814501fa19ec10a813b0a8a08cc29f4101828a073c07e814b0cf61a54046813b028e096420c870b0202090c0ee81e703be1cbc3ad8729186a1d64192822f0daa137c26884e10ea60fbc29b865b05aa1e34304c4bd0a65137e20d825b09e908be20b825309be150a080c1cf01fa0514080822f0e46148e12e8253031904060e780fd0296051433d841d04ba04040cd86348203073c07e870b028a0854046841b02762c0c32885230e5204043ad8bf3095a12f43c684af8a4a1d72080c1cf01fa051429187290d2a052c33d813b0e1608542ea858f049a1c3461a87590b4a2c0c30486510202096420c84af0a6612b42628751079e3052291c13b039e03f438582150baa163c34a852301e53056079811b06aa00a40158b90895f073c10a80fd011a05140a3878d0eba14e429284af08b61ca40a687148e1b00bc079470b828a152c31dcc350eb1148e0a281cf01fa107412e85230a9618d624f87588a47073c0a280fd0d2a052c33d802f0e96009c0d98215083604ec0a3841d049a169408d87010a462cec3a84523828e05241a680c8839f051c12c84190292073c38685330a46174625e84bb019114fe0168199182a03ca291c41904b2051c0e7870d0a6214cc25181450d9a08c43318695083a0974385849f0e12148c285853f04221ba426184288a7f051c0a5867103360e340f38549095a04ec581863b089613c2291c147029619c412e841d0d2a1c2c0f3849f0e12066c2a481450d9a08c4046813b0daa0fcc0fb8b030cba147e2698536839f05140a386cd04621a5410b81cf0e1614640f3838d0a3e14442a38147029619c420b813b083a0974129849f0e12066c581863b0a4613bc26885428a47051c12e841d093e112c384451f8a8e051c0a58671028a1b3404684170276107412e825310ce148c29f86d507e6147c24f87090336124431a451f828a051c36683f30a8e052c338813b186a1c240cd83251606176c31d851f09e1148e268808d10ce151c0a3814b0ce204ec20e825d093e218c384819b089e116c58186d90dbe18ec5b9814d0dd1073e10b85470a3205140a386cd0462052c3388695011a106c12d813b083a09740e785110daa219c24f84f509ee218c38484d1095a12440cd85230cae19743258b030a4a077c1e686e90b9b12fc38241cf882e094c2a182170a8e05140a386cd0462052c33886950276107412e84d109be1bb406781dd093e1c240cd81fd0ba217340e7408d882e094c27c854101192f560a581450cee066c3a146f9828a051c3a280ff0df11a4e0a2814717a91a2e0a2814702921a2c07f869298671c2c07e875a8f1b03f41ea875c8d2b05140a381490d2a03f434745bb8a92079c1c68be109dd023620c825909f214c40a58145028e107436a8bed09f61a1461985bb032e066c0468bb30f1d16ee0a386f50832096427c85310f260f5411081450e820fcc11e85450276) (ReplayFast.packedGroup 6 0x5143a080e9011a115c09d8147049607740f381df07d210343bb822f0daa0fcc12484bd097e11643c583d5071214a430b864f00c2018c16a87670e020c94238878e8493052435881e7081a07741f4841b178103be0a486b1083612b407781dd03ce0fa45e0840c83c712ac21440ef82961a140f18767032e044c0a486b101d204ec077840b080e0e34252840d0b4a182412640ef82961a140f1876700c2065c0a486b101d2106c0a28147083a186c3c180ef08120f4c1e786550e021e2c10cc027167503be0a5868502921ac40f1876700c2065c2568113028a1d04074841b0276129426785a10b4a00b42c7876301de2fcc092840d0a9209320f1c4ad0226052c34281490d6205143a080e9011a106c12d84db08b2151c1ea81e30492066c3c784f708e210343c2838d0642018c5a983e50b42049c2c780ee83c7136c22c83d502961a140a28741011a115c20b841d03c61e3c23887850642018c27185670be6028c169808501120862271c14b0d0a023426d845903c61e3c23887850226168c08d41e38a8e052c34281490d6205143a080e90836096c09d81e309ee103226dc11302961a14046846f08ee1e3c3c2806307a6136c2d18b5289b7052c34283250336023422b8417083a159c2f98481164a0b4c249808505fe086615383170f0d044e074808d048a091c10e8113043208843b387770f2611bc3c784db02961a1419281490d62106c32a8389071a1e2c618840c89b71d9c3bb814b0d0a05242d586b0898b14a41908810892f066c1928496898711b427d44c1864a18742a944b981d213040468c29095a115c0a2814702920bd436a85d1028a051c360823d07da106c12d869309f60f1c25c85208983023461484ad01d2115c20d825b028a051c082810905ea1b5428083eb046612443698217028612e6324863f092b14dc26884f4892305240a385d0836b05140a380e9011a30a417a86d50d9a08c434a84ad027607e45f68201097a1ba40ef85d30b9206d2239c145028e1c2407e875888b7107412e849c881b03a4206879088b303a40a2814717dd10360a2814718650fa60748145028e1de439580ff0dd50e9e228847316ed0e860a581450e9e1a1c043877486a7107420c826504c20bc2189c7fd08761fd217ac41704a61502116c79f05261ff20e7c4db055905862a08101820213fc27e875e82031d243a0408d811a03a63fe84371001029e0be8096811b051c08080e9021205140828c350d9e023412c8419062614cc0b08147020203a40848145020a08b435e841904b214cc3698217078e073c0a5866b186a1b3c192819b0a960524344808d082e04ec20e82530a8615041d084a70a2a15ac2ec84550c96159c293845908b61b1438a82f500ba0534053802d0d6d08b607481450202042408281470832096429986d3042e0f1c0e7814b0cd630d436783250336152c0a48689082e04ec12981df06a6150c26883a10bae176c2fa822d16e61afc11786d08743051c0a281490d120e141c686cb03321b421a9c10101d204240a28147020a106412c8533186a1b3c04686d50a22120c4354313839e051c08080e90212052c0a281050cd630d436783250336152c0a48689011a04ec25683130da60f1c10b85250c9e0b541c48385071a1b2436586d1097e066435e86d503be1032189c1cf028e0404074810902960514082866b186a1b3c192819b0a96197c0a486890276096420c853109460c4c25e84c509861b44364842903ce0e341e1850b05aa1b5411981f704990c4e20c82590a62073c0a3810101d204240a58145020a19ac61a86cf0336152c0a48689011a04ec20e825d04a61af410881df06261b54600823308aa093458185850cba14d424486bb03220214592805d05ea05ec36280650e290c4e0a3814508320964298865f0292142c25c80c8839f04040748109028e0514082865f0292105c12c841904a60f9c1f583a9074e0fa436586d50d8e150c2a084e30626115421485150a66130426180c881d3052c0a2841d04ba03a433b8491083a097424f81010d16073c37c838d027605140a380e90d820f241d083530daa0fac16a8629029619dc3a184ed09061252276c14501d204040e786f908961d0a1a9c1010d16073c37c8145028e03a436083c9082e04ec20e825d04a60d4c24f85430e86134422585ba8717165407943538202073c37c8145028e03a436083c90d160f9c1d483a707d21cfc39d838d028a199420b82590832094c2a1854109a2138c18984550a2a10a429984ad0982303c1a9873c8627105c20e831306e6211a0e7c3a1028a03a4080814709da0e2c0e783e707d61cfc0cc86d487430514074841d04ba152c1d0438b828a03a40a386c102021a2c20d825b07120e141c5873d0e7e1cdc0cc86d5186a2f542c884f509ee30c427084bb0e4e1cac349821b03be08dc30a4591828a052c33b81470d82107420c805d00c616a439c44ed828a052c33b841d04ba124619283a0839f04040a2814701d21b041e4813b05aa15ac208864f164e15a42ca81ce8743127c3a141cf820205140a380e90d82040c1e4868b011a106c12d81cf095a13da0e7c145029619dc0a386c104b2106460987470a6612ec25e873d0e4e077c10c870d182903a6080814704b210640a481cf0a6603a42e886f881d3051c08080ff186a1bdc1f6814501d2))) (q (q (ReplayFast.packedGroup 6 0xdfc5ec412b84b2106427c852f09f504a6017832302370e2c2084119811a0514332841704a6150c2a0811388a2129c42e410188a22172077c08901d2106c12d814501de03fc082874509ee022407480ef01fe041420e825d0202041e24e8bd4820312b407780e90112041407f81450e8a124434982210792023422b85290c9218fc0a38c2905ea1b5427d83eb0836096c08082430929040625680ef01d2022408280ff028a1d14248869304420f2404684570a5219440a38c2905ea1b542a28145027609741298b030476063438e40ef811203a420d825b01de12e427b40fd86fa0a1a078c015170103be0a281470df20424368408981de022407481470dea052c338819b08b611ca051c12302562d740784089828a051c07780a3011103ce12e825303210226044814701de1bd407481450d9a08c40a4868f0276096420c80f309f207e429784ad05ea1b542a281b5081a0e340f385d50bea0402079c14701de1bd407481f70292051c077868f0112052c33880f3005a1b6407e840d03ce152437a81450d9a08c4331808d027609342ea85a70bea044c22881070a122172083c08d028e03bc37a81450d9a08c40a4868f01d2096c09d82530daa30ac1f981311706032c08341138292051c077868f0db203f420681e7071a096420c852f095a0406607843909e103f60a48147083617445f940f3811203f40a380ef0dea05143668231029619c4046841b04b604ec05285850202044c20684f301e62dbc61486e90f3208441264113828e052c077867101fa051436681490d1e096c12985810196033c083c1d70dd904060a3814b01de19c407e80a50afa18fc2c286f5028a1b3411881490d1e03a42688101081a160406780d1024e1bb4383853709ca1b52080c089028e03bc37a81450d9a08c4331808d027603cc080824d0426084436f86e908ce11d408984d9085104060a380ef0dea198c074808d028a152c2a2879908e61b54228850908d610a2079c149028e03bc34781dd03be1bb4374822f0225022607e814701de1bd407481450d9a041c118814b0ce21164080840107a20f34380870501e6022436a8511023204a4052857d023618fc5e941298292051c347814b0ce200bc01580290dfe2e4413b883a823703cc0a380ef0dea116410b8547028a1b3411881490d1e023422b841b04b604ec2bf85850c9609340a181e7095a13cc2064119828a051c07780a38d9a052c05186708113051c0a280ef0d9a052c33880890147021c29186e4811303bc0a380890e06116408083cd0e0a051407483d10e02100437a82170a8e03f4366823102921a3c0a5867102762e0c376822f081a079c2aa824d0ace169c0528131004e00bc06886ff0e0e0a0c1514089828e03bc22c8101079a1c140a280e907a21c0420086f5042e151c07e86cd04620524347814b0ce204ec0448b830dda08bc20681e70aaa159c2fc80a50146009c017805d0dfe0cb415182a705020c12080c459020203ce27c841704a605140a380e908b203bc07986f48203051c07786f5042e151c07e81450d9a08c40a4868f01d2023422b841b04b604ec29386490c9e194431f8b0303ba079c0ef86ed081a1ba411786d507e614dc16a84d10712173427940fd828e03bc37a81450d9a08c40a4868f029619c433180e9011a115c20d813b081e102419083250e0211cc238846308da116410f80fd0a4e194458181dd03ce1bb40f5840c81fb03a420b8145028e094c27c80f389fa150436a40ef81d203bc08080fd03f603ca07ec14b028a03a407780fd0cf602340a3854b0a8e11cc3ae846d08de1d3404180630f2d04060a5814501d203bc07e867b011a105c0a38253032e066c38a847308ca11bc08085410a86045625385148203052c0a280e901de03f433d819b08e602340a381970e2a11c43a6846f0f1a116410a8457020214e432785a5023503ce0a280e901de03f410a86950276051c12c841901e6100c203838507120e343a98751081a066426e86d5160612bc27c8bed097614ba079c14501d203bc07e8695011a115c0a380f303ba079c0ef872f081a1ca411786d5022611643c68bed0a72192431f811507de1d4c27084de822b14dc26884de8227023420d825908322dbc25e8c2b0a5d03ce0a5814501d203bc07e867b042a1a5420d813b028e10742aa85d3049a17cc24085930a7e1d2c08a81130232176c1e983cf0e0203cc10c8750823303a407780fd028a1d2c0468457083a097408c8493093a11ca08cc401010a051407480ef01fa199c0a5867b011a115c20b8147083a094c180874f062e0c64153845305061d4c1f786d50a82150c2538515074e1d3403182d2822704ec07782150ba6045458186510aaa159c0a5814501d203f433d808d08ae105c0a382530226028c200806100c61c54380847708b2149c27c8160822b052c0a280e901de03f433d8215011a115c0a38321064a1c04239846d08e2116438a80610231044e2aa85db0ace045405140ef82921ac4077840d071a1524124811302961a140a2874101d204ec22d878f03360c940968129024a08e411a85810ee606741f440ef8836096c27b80e90c120924077811302961a140a486b1028a1d0404684570276051c61482f50daa151422d878f033604b45818407071219443c5852909761e4a124c0ef0226052c34281490d62) (ReplayFast.packedGroup 6 0xf1e0598980878b0b440218b808787010c2ab43c1802621da1d4c04b07510efe2178435151d0ea621080091702155c1608605175a0af21d3c43512ad0e8e021855c871b01042ae438b80822e421c4c10f0b36171211cc00904720afa1c2c5b516fd0d664e681fd14950d5621a8a92865b02cc4cf432188821124512431d838e289a18cc44108760a7a182c1fd02d50c06220843b13d10bd6059897485c7112422082d98876289216ac0b313350b4e0598982857702cc4d342a38166269214fc0b3133909f651484371469093e06a8b108497171c3234119875a014408c4239801202a411c83f90131092621b898c848f2ad421b8aba8473002411c424382fa2bf2120cab3047b10dc55b423981522bf404c8137848204da11ac00908420afc15d839d0582201a119cbaf0bc108c65d48272845f0b1c387421f857e0aec1fa83d8843325441a88948842f0c340cb41ef83de13da03dc147029601ea10ac1110219084e28d850481030474040421196be2f8a0fdc50f035d065e16c819683f30a7c14341f783ee10fc21c896883ef25b421b897283d705240a380c083cb0eb415641b583ba06d20efc44312c90776221843d12d106d64a78437129506760ce86050c41068621e896c833b01442ab419b928e10f44b04199875a0144585419785c6083a0b0c3bb004d050e10083af162d04b61c882be8257184c2f0412997fe0afa08dc2c105162e4208cc60106790456027864c821310d413e4107809615ea037c04500dd04160a085ba8207015c12740ff852e2ff2079c43106c6194a077c057184503a622a8bf6814b11543984029885e00a2051c059183d02362178c10811310b42db4087886a09ea017c22b07c214c2016c3c108260efa014c17902a1009e20b8145028e094c04680e9005a1b5401385410a86114408a4027828a051c074802d0daa02240138109020a023401780290752101420080ef02921a240f3814b0cd6197c2a4845702760bd42288509074e10a436284750e2a019416985f703f6021a017c4f905e900a6074802703f605140a380e9005a1b540778089004e04140a481090d120e3432f8549011a105c129802f01461c541098029078e0f1436986c5074e1502014c65108ae051409d81470822149c01486d28147051c0a581450cd604ec051841106420c9436284710d9d028e0a28147014500be07780e90112009c08281450292051c084868903ce052c3358549011a04ec0438715005e028e1e383c50da611dc362402f81d2051c0a28089004e042409d80ef0a9204140a5866b02921a240f380870e2a00b436a865f011a105c129802f0da6119c23a8b770a81021e1098197160500be07780e90112009c08281450292051c084868903ce0e340a5866b0a92023422b813b042e149c581864f0336065c16a86cf0e2a0c8423886c4805b03bc0748089004e04140a28149028e042434481e7071a052c3358549011a115c09d850107d608cc01686d3078e085c293864f0ca20b545818321064a065c36286cf08e21c52016c027046602241f5850101de03a408281450292051c084868903ce052c3358549011a115c20d813b083a00b41e283c30d8a1b2423684770d9e1c540cd8213092e2c0c226865d0d8614d429b8277090e135415086c705061b2a016c08d01d202240138105021200a411983eb0a0203bc0a28149028e1a241c685490276158431f851e8053051c0a581450cd60c8419286c508da1b3a013c0ef0a920224074808d0296051409d81470d160e340f3802f185200b407f83c90cee0bd436a83eb025202240a2814701d202340178c29005a03fc17a86d507d6052c33b83c9095a03bc345838d0a9204ec013832105aa18e40434027811203a401680ff028a051c046802f18520bd436a83eb029619dc08183c9095a03bc34581e7071a152439c8027023205140a5867702761d0c192811a804f051439c8737029619dc1c6841b083a009c01580291722028c152863304ee15a41aa873c81470e34043c4d3181d00b60a3814b0cde03a4044868b010e00b405286d6810f05140a380e9011a00bc61482f50daa022436083ed029619bc25680ef0d16079c1c6854908ae04ec04380f30dee028c12381970db611c423786f1098a1a4a051c14702761a2c0a5866f028a1b041f680f30dee08f405183210256130c37840f383360c94051408781d202340178c2901120e8c1cf835910b100be0a3808901d2041c07f868b025a0f141e186f3005e03a4044810701fe051c0a5866f08b61bdc077868b0286021404380f30dc500be0a3802f0de1050e0a581470cde0c940cd81e4805f052c0a3866f08361074013802f16761bba096c14b028e0224074810701fe19bc22d86f707da03bc345838d0a92023422b813b08961302052c25b04ba009c0b340a3814610442c380a48257052c0a3866f08ae04ec20483210de211c4236821f0d262c0c3288526823311c438a821d00c2133a083c41d04ba041c0448145028e1b041e4814b0cee03bc074868b03ce152404684570276046436a812b025a0c84192831d0e721d0c39d847108da068438a86930e3a0874293823b177d04b60748089028a051c36a812b07d61b041e480ef0d160e342a4808d08ae106c20b825b0276096420c825302920b5432785390d2614bc2288c2b0a2e12ac2c180cb03ae)) (q (ReplayFast.packedGroup 6 0x17fc1c28604872f110c059899085530eac0ff82a883b7076c27e434f837a16340a9816f08c2146426684c909420e5a0edc3a908861304163842500a2104421885fd002a17b41a7843d0b322c3458a862106ce0a2417c81db14cd11761a8804f0002071c0fe85170362181c2f186030b7a05bc19d861102aa0d9c0d9828717560a2c22e43c5802a0f1210fc21f05110aa60d88b110b8a0d9c2f782a905110ea61d484ec8793013c1e444e18b8a0452256c3b105590ea605a83a908862b4a24bc43f143d00be01784c6884b008c27f440d88861032205c01d0e1d100622389b685eb013c17a43ef888610fc4dd40d5821e03540d843d1887e28521e6cb0d0b6a04521d4c0b507510f265d1855b0b622c3408a43a9886e10f450e43858b620ce62e3811483c711540f1432d82de163217ac55d0a2d0b5617f850885a7013c57b80230abd00060598000849309244c5429f875e146c101884483cb10cc559400183ca0004171829f13150aee221898c853f0b8c000824903cb079400082d3001210940f28001053d0a8e0108384853f10dc4c241e58012109400081e505ea10dc4bb41e58012000414f81e5079a104421282d5086e108c210800d10ba268a0f2c29f00020a8c16382bb06720ea40f2834f002a17b42cc8b0d162a18841b3828905f2076e1d6805103fa189c08681db035d0aee00483ee853f000400483c9079a10cc02781fd05760d4414f83d1080212b421b832c8803108400486050bca0cf424b833a865b158c0b6818912950aee15d843706590f46212897c879b00041e8843707990fbe219842508150fa62af8b1c87930004200843d07910f4605a8009084a265214fc43d0002110c14f43c9816625e2121c443134d0006000850b048602d4155c2e309e1090e05a842f0a160004121843d07dd090e270804f07a2004c00a850b0792071c00081fd0a2e17bc29283e905560be40e3843d0b86258c4918243118d0fa621e8963095a0fa2292c18302462c742c485ae87a3142c1e481c7004600042ae851707a10f262858001087a0f22291c04f03fa14860e38b9e8a3f10f453245178b8a2e72117c053045d1456009851489b7136c51145158526006c5c842ef85de289a08ec0530239144656c843715a1143e21e8abe863b0b0418e450b800213b605a84e487a313b41e84509831215e2280c44314bd13fe028822e86230de4188828889fb10f423844fb887a274a279c443087a2b4a278c43d1551139650c843714391386270800109c913b621b89e089cb10dc271c0b513c1138600083d089bf0a2c5a844d987fa0262000c42f00010bbe21b8a32823b2c1c598810e8153083c00480a9023a0bbc03e4389871206c2119c23304e9133e26c8437099d136626c8ae089bb110c21e8ae089b710dc5164211875a18142f8862106ce0842269cacd086e2b0a000c4d3086e000426cc43d1459134e0008ae1099f110c51144c59412130e21e8aae8983110c21e8ac4897f284c21b8a10897b110c538446388c6276a25dc43d15410e162ae838489730b440208b8080030004257c4af086e10f44fe44af94ce110c4fc446d88da270a19cc2c7075a07942f485ed0bbe2c54137c33904dd12b621084a5801204a224bc367073a0a1c15e828b058209ba24ac2c70bf9116622c8a4e88db10dc4e24459886e2942202c01f03122ed2201c44314b10c7600f8bd6847b110c528400180020b1c11e8403047a0004163831d0866014c2fe8351087a26e211ec001058e0c7421982e3080a0f9411e440580020b1c22c831d88660b8c236840507ca07942f681fd161a0c740d84405892a1012201c051075a07942f68599162a18841b3828905f207f42018626892b0d4402985fc8927043c06c81b0892316640874471888627a2236cab307ca274a1d4c1e516a217a41458b92852b16842f38294847307f457b4001800208d611a8437087a284a11aca1108862b1210bc46d1541000611a8013002a000c000848708e20d44065842100120ea421c8437087a23ec4538815146a26dc0fe81f9042e0e745a181230472253a10bc2bf042e0af21d4c0cb0752110c47c88a313662e5c24882391295124600481890246041c5f88b428753032c512892913d223440e381fd0b86060c0da8239861e08e211ac48708e20d4411a830f075206d2243c2e309032ac422d4477886e10f447d447591f2110c494445b88b6281a226c44d13a511c6219847108e728cc21e8ae88253028c0944471888610dc51342318c0a179411843a9803e0ea20dbc123003e07f4027855d0ab2042c2da85c50b2e0c140d881af021e05cc0db446f886e284a236c437154511ae171845b886e10f450541b783820e7c0db444b88b6112a231c43713b9116e21b843d136d1166171844d886e27521b7c36f050d112e4f48443136507e61b781f882530c541878128886301441d68b0083cb01440f24411858e0f92090c17d0241103e1b48620881b02d44d842a3885e0a8a16ac42f05a90fb621783ec881702d44cb43cd816a0f320edc1db036d10260ff816c880f10cc5634405886627aa182c04f0609100e06c810e880302cc4c743f9809e07f45de43ef816a2b42151c43305450fb62198ae287d710bc56143e9816a2afa1f2c051075a2ccc1e9c35117c90f4605a89de879f05cc0b543cd8166264a1e4c0b514b9) (ReplayFast.packedGroup 6 0x17140b786030b1a0cec1a88a2f08a6129414e821883f307bc21c843f13d107be03f827c83cf0e5427a41b788862baa01ac035087a01fc0db8447159106de01a80bb00fe111c0e3818f079100d603f83d1017601fc11b81b7020e079c5a883ad03fa0c5445481ef1472137c1f28015058200d447e41ef837a1634046816f09da23f20f3ca31036f072c0c7c3ad03fa189c5b58b10817b00740098530817701fc05d81b7088e0f3205dc43d0872063a05cc44315d902a602288e280ff000400680a9072e114c606807f053e00242068315043e0834184830d05c20f6a054c07f092e0a7c03f80a90412000c00a83970002004c27881fd07ba083401683db03f214641d8842702f202343b380bb017202f40f786f50d62079c3c5442791ee10f449143dd837a1634046816f11ee071c30343db9142110c46443d98246043a1cbc07f020e1442118c5c701a9082605481fd009e01fc14f852109c902a6206807f889601fc2138001001a10a425084a7053e002402781fd041a082400a80130152129410f8309061a08c4170c1f905c20f641dd83db08f211fc0d38bb085c30af401382e1041d08c61ee886d10f621fc0918351168902a61048013002a112c000800d00fe10a4253820d084e0a7c0168027015208c219cc43d123d08c6000800d0852129c267420988960004006807f08521284253829f0412129410f82f904610a760c48a328463000414e835104620aa62b18338853b07f4027852112a214245194209889601fc000800d0852129c250829f03fa013c290823516a20a2c1048467147501fe14f844b000201fc00a8013084e13c4229802d041a009c26980a9800213c40fe80a9088608d42458538815308d45a883ad03fa000427880150a7e02a40e3843d05520e5c160803481530a7405488fb024600d4160811c8a7f14e421e8aec89a7000427884cf83fa133c269848b0469134e22188aa899f002446188dd10f2229c0bc808d038e02ec5ed82a8884f041c267407f88960a7c03f8453020e013c0fe852109b501fe14f844b09a601fc21382348a43008c29045238046148a054c1f9129e23ec18880a8884f01441d6853100462d44145820900a2000429c820109320d342138467891628ca213c427037a119c2c64539946e10dc515446788ce133203fc29f020e01fa249c597161a124a269c10708a201fe02784d3075a01fc108859d0b8e07f406a407f875a14c201ac00902f200a401a807e87bb002417283dc893312642a7453786a208c229ac2c90bf914ce1d585318aae2d342f88b6c89170eac029848b06ce0a2417c82af163e17b42468bc48a53014c0ff8b9e83cf1e4410e81e70c1d14961d581ff163d14662858a2086db182c1b6451792fa10dc4bd448b87560cfc34085ff0bd6122c157429f81660a7a285c44315b913fe22189f289fb014c15744f1801a129c59c44df89be0822276c2c917b90a7e14f83df887a0f7a271c02103fe012c1f443df8886267214fc0b3053d08261a883df07a50586129841904b208240b044e1875a285a14fc29f12f9132616488ea89330eac17c8b8e892f143c507449184062c721e8c3d11425121623984470907110c56d4473892e2872200c443159d0fbe1f7840113e1103620684e288bb0c3c14440df8092007c09180df0ab5087e004821e87e710dc51443c9888627c2151c04b05450e8e1d7820106c3012400f81230922156a1a7c0b3130909be00a83a2836f02cc4d0418f816625fa06fc58b01bd04c610183af0fc21a042ff85b1091a2be2057c3e3015d045608a8944825b10dc47c4107875204c4137844b025a063c0db829f020e0be41a7843713f10d3e0fe845d0369041e0658457050a0a2421b849917f22e5c4a581890246007c08384850e490a7e21b83cc836f00041d4813104de112c1a7812d001a27f440a8a25129e02cc0fe897d0872048c51a81f9181a0f2451b8367053e0ebc1448c2d08e606dc597830d041e06f425083610a3213321a7c44b069e0fca22ec1890246007c083434f889610dc1a743f393f2228c1e6831580260c52096c44b08ae0024187828505120d9c0968455041a12641e48437172e28ac1d786810906122c3c443cd816625ea1e4c9fd146e0a7c3f084730bfe16342d8816f06090d3e4fe88a70166004c4be8315803600041e442f58b6a1382137c3a9026208d422582c700020eb420884310bd217b42f885df0c3e2c3458a856304de0d345a8834f022a27fa11bc9b3087226ea0edc55b0aba0f32098c3a903b60bd42218315088604c411b80b3009e063c22a89ab12760ebc101802103062c7410685b50ee6180c2ae82b3163209b43b84237888604c4000800d085202cc11b429f86a20a7a11bc3f3135624ec1d78203163a08dc2d984a10c86084c4d343f3894e02cc11bc447135104c60048085061e0a141448367025a1154059804f13560ebc10189850d02111c5888b41046e0fcc29d81310ada197218ac0b312ed0bd627e83a903b612bc2218023038e0c5417a800303fa11742928607065a25c218ac43d00120c3c142828906ce04b422a82f50006004c1cb81fd1622170c1d7817d15fa2372096c0a3061e04b418a4397802a24a20edc0b303b60e5c2218976872f076c1d48397058e0144208843116a217f42f4843d0c3e02cc1a68001069e267a212cb19070b)))) (q (q (q (ReplayFast.packedGroup 6 0x106c0e681c91766119442e814d09560dfc14441cd882e1074042831704ba094c0c6837501170c640458443101a203c1d687ee8393094c20b854303121074042831704ba063412d8145029207640e6869d0e3e1dac06787ed0fb207243ed41cd84b6094c0ec814b028a0bfc247884f039a1dba045c14b028a022c1d0420b87720c520a6c41708320ef4105403984d2096420e841904a601dc179803905620b8201cc03904b2097403b817b08d2106420e826905e605bc160825b02960514129814d0012003415f809904920edc3d287d10ae61eea124c417083202d41dd41698f621eac3d681fd06c1053e0de81ea829b106420e826900ee0bcc132825904a6003c15a82e0807301dc1608038807b052c0a4803a807300e4134841b029610740a481bd03d600ec00680b5054207bc412403984d2106c0a58147083205240a7803d016a00e41b2814d019100f60a58147029207ac061814d069a2e2401e414f8bca053c00680b3016a1fe440787b90fc6008c124414f829605240f5814d007101de1348147029201dc0bc875706a60acc0b4831504e202d40f5814f018509c600782690836052c20e8149001a00ec4298107054105a603b826902f21d5c159835302de0b0414781688417009c12c82530415053e0a78343085105a613482eb065a00344298335020e203c3e887a5107e060c1388bcd02d10cd6027804b0f910cb620d8147083205240f580c3037a0d92175c14b028a09741298780851f003c00082eb08510a3614687a7051e2102159c25904a60acc22a83008643105c20c8315168e0c6620b841907710c5612c825305c10c06105802685d70964129834505c30814013427d8c0617bc5e8424f847e0bac610820e847f0d6c1af820e835307cc0cbc1a302cd058e21a8163032e00f209ac1a90161039e11f80e70269087e12789cf043e2a7a127c24f155a0ec44e8424f875a0eac4ec424d8ad618341d94247886a05420d2c0210719065e0d281508103015c03d820f032e020208fc0c1018a0f8c08f423780920f62115c22b046e0eb41d78a84846f2a341d88a7e845727344e483ab138d087610e8a2113620ec4507421d843a0ebc1d589ae843b13844de41f788f611e411581e387c214ba0e5c3d7071e0fd4107418f831e194a0d8c04705920ab20c7c27f07220d220c3c2df04f506060de8624822b10f408a413f84ca078a092c265181904762248236822b11c406bc0d708760c8406bc0d7022a048c08e8187030211bc09f41158902035c0c08187001a04940ce8947023a063c10880d90ac6171c5a58115085e25320cec26315f5061e092848104c600345aa4181887a04fe092848104c6035c006813f15f62cdc4a5805702460474508413f824a120413180d7000600340e3800f00ae01540fe81b10b7e063c4b0812303061622092c0d7002a11d409280d7002a10f423a4125886e23ea08ec1fd075a000c08e826d1685037e0c185c281af037c06b8234821710dc21c8a3481b7060451440d783fa0eb402880d7033a1564249855a81af0eb402880d7021e165c2e085ff0362036c31040d781ae093a06fc10b0a4604fc092827d06d6072c06f81f6824b09f41b581cb16ae0604092845505c1060621f8a24827f148c123810b8902148c1808421024a06d402781fd003e048c21784330ab20d84085855b0b620e7c09f8b0d02da0c140d881870302062410e81c11466205c5168351049a12e42d28b528603148c1328c0d001a04a40da83a30a710b8621b8a36857707f40d785c10b620c1214fc44311b509062218af4842f0e141e941e780a22e920a0c0490246071c1c4412984ca2d82092c05902510036006831903ce00340a0843702490506059898c824b02cc4c5400d824a110421d800d13d104960f3844d001b0504092800d08a2115421d844908822b1420785ff0bd610c4516414183ce116400681e7024a115410b81fd075a0494006845103ce13145a582c7086204742f680d9171900360a0829f06a209040928001001a111421d842909462bba14fc241053e0504222844914010a7e1208c0b087618142e38125000200340fe8b9b0362071c59f8a288483079c1208141048f282c21f8a0c8483079c11b8141824a00040068b3e827b16c4586863c81bb04f40a080dc832b15142a38502824b06540928300838b0eac1638bdc832b079c2268125832a04940e28449032907162208a36832b04940f382468263110c55d4125848206540e28203009e0ebc1b480250fc217fc2cb8641021a14141ea8131088a04920e2c441069d06560ca831904810656120804f04020ebc1b48025067e2d3c5a685ff0382071400a85970b6219040868af9053a14140ca85dc849300541e1424183ce1164059820303ce0aec120829f0006092422d81c7065a181a15dc00106a2109214fc45b0a460aea14ec04f16c908de22184471571049602783af04061f845a086810bfe181409281270b2e16c4617853b021a05ac00a8657043a2c9c5a9421f875e2a9a0f3c33503cd08662218a6e841305e42c641f986a212620f3c1ef095d0596026855c80ff131c0b281e6806b01fc01a8439086e2b6a0f7c1ef088e07bc01a8439143107be01a807f090607ba0dbc52b099900d603f80350177111c21e81b6806b02ec0f781f9006a0dac0e58107009e07f45cd85c30c0e) (ReplayFast.packedGroup 6 0x2c020805f0eaa028c189405f807e001415f8248808300fc0028249007201ec021800b029e1d52013c17d0415002e00282490072106420e82f300160bc419081010299005e39080cf0d3d00160a58147000a005c182825904a6070410580050fe6009c3e78123016e096c0a282531042010440481d3038e017c3964041800a009c3f981fd04bd009e002813b002f005c00280630f662084418814b028a051c12c8253004e1fcc10281fd0cfa1b72013c00502e620d421780471042096412987f3040a07f417a80270b3617bc1ce82ad00da0432002c005002a01043da80638296051c159404180ce038c002801504b6096412e8253014e01dc19640058416096412e8253000a01a402e80830082007c03281230ab2018c2cb817b010a0814013839d046e0cb41388126810b10bc09f806680cb020c0348067000a0194052834d0082082c00f85570bca052c0a48273051600ec11640658416020c00f80690082096c12c825d04a61fec0328085073a0c52032c0410416007c2a8857706ce0da43fa82870512200414582f9031210145c8806501210216129825904b609745a687fa810701a403380050416096c12c825d04a602143e4805901462fd402280e90fea0e743fd83690105021603380050416021402c80970fa2035c3e64097876e009c0fa820b0f960b4c3ea408580ce001407480850fa2028c42a4085800a025c0518084812f082c04b83691085025e002806708aa0af41ce80690086025c5a64083804a2d32034c00500d205c405b8083004e07d406a4083873a05a2034c0a7000b052c0a3800500d20acc3d64069800a01a4105825904a6005c031809d010603342ab85f10fee0704583409d800a0b243fb4069808e1fda031c06900c5020e0a381490d1a052c0a4869b00c219a2034c14b028a051c03486c500c219e2034c14b028a051c03680650cd5001600b858d000a051c0a48c030399001600280690086019c20d8419069a0d941e2826709562e041648101109501a6002820b0296051c034801701061edc04e818b0f51027660b87b704b2094c04e81c1873a0b820c5c2d50f8101a60a5814703fa005c04187b0800b019c10584170296051c20c8023002e020c034800503ea009c1dc87af03ea05140a382c90dba009c0e481730956082c0118101102501a61058023101900160a5814700ce005c041820b0046001420e825d0f5e0b2403481731026114421782ea82fb006c00f879c82e31ea40a7c0a30f4502760a581450aae2f242f8817d055e0be404e4063829605140a387170d72018c339413b814620ba034c20b028a05240b5869b0e2e01a42da40d58096082c00f855d0b6a05b40c487c0812f082c0118025101501de00687ba80d303342ae405f8296051c034805f0cd9019e03b830702c2099c0a7825904a6081c0a68067014e1f0c3e387ad03fe009c1ce829d15f205f404b864504261efc21782f4814f052c0a38b6680cf05341058077060e106412c814f0a5e094c103802718360e7405388390fe620ec17f8067042620d4229842f03d611fc0d9816f0575029e105825904a6081c0138c1b002a029c40181fd0a42206a053c16104b2094c10380150416009c60d82ff0a421fbc40f80150416009c60d8521073a052411880d500ce0d842a3851d02e2141c053859b04de043408780cd00da1aaa053c20b027616d42e28af90c32123411d81c1031501de12c8253040e009c1ce820b02960514410882d029a1fc403b8203002a0d843e680590146208c012826f0b6a029c57c4307816a05820a7c14f02c1049e0938820860b2d9c3d94097873a082c0a581450b3608dc3d48059012d0a761058027073a16d42cd823716c21ea206ac20b004e306c1ce8149053a181c2da85b30b362c3408780d5019e03642ae86ab0d5e09b41a086ac80ef053441087b100ae01da0a7c0b5029d019e32286470b36158c2e3810d02d60354033855c8463141432286470b3608c413742ff83fa07fc40242eb893a11ea005c00b00f50ac605a82b0857f00e403d42b58d4e03443bf425f816e1fcc3e783610fb9082e05b825b04b2097412987eb086e097a0e4c4170832099413383b8824f0034412407d885a11fa03bc14b028e01ec03b807c816f049c05b832b1045049e05b820b024e20aa071c25904a60edc17040b7839202dc12d814504a6052407180e48567005c04142b1828e05241ab80c283ab0b745a440e381c60ddc0ea41c985c60722147c161024a0732138c271001a07f43f9427183fa1fe2124c833086e20da0e4c1c9028e052405980c303d60d340d981450292038c07281bf06ce2c3a0e4c83f041607220b0c41702c1082e0a2814901660df407241c990ae10e442841278872209a045c6a70d461354354408598321f2a00bc017183900ae06980d90d21005e12d8253039a0dd40e98259040a009c1ce825d011605ec02e8c17010a0a040b7814b028a10740a4884d102a20a440087eb093e219418281fd0046071c2da86830d422f74395877b0bde1574192802b058e048c0938be3002e0c1a045c14d04c607342558100810b021412e8253031a098c20b814b028a096420c8205004e0ef41dc84ab020205ec0458055012d022e22187ca810b0974129818d082e1074042831703922c8c04541cd882e106410541c9882e1074042831704c6)) (q (ReplayFast.packedGroup 6 0x57e221815e80930124010817a8317111c4d04187887a111c5354111822216c4613417d82320d3413f82c1033105ee0fe83e882d310f40b44171887a2a020afc43d11a100c6010815f006102c61a683370161043621e810c81f3110c2238a9881cb0dc407c80e482d3111c5774167887a29e20b1cbc70425058602986010dc103ce22484fa81e30b240784037837a1634079803700f1054621a84a106c6035201dc4350f2a2e1c130803b162501e61b180790c5503de1be841f180e0e6c27440b7895202da033c37d165203dc04a806682070054081414f831226da072c07b01c905362738bc109d501f6229807c82970cc40ea4149840206ba047c42d08a607da031c08f17320c34184828300c609e20a3c1d5093500ae01580c2818f2b2c561851b158d021e173808681630854063409b813602c40cf8251176d00162548004828b25044e084e3136104fe53189e51332148c5104137802a0b4409b413b80962fa209cc359040607fc4df40df83fe037a09bcbcf0e31000e0a8815302de06cc00140af888e110c497408188ee11d202fc03d058607a42b585f50c96017c277824503c2149c25b405f896a12cc10d8526807b151c2a484b280630a4c018402b8002002416f8b1b030e00f42b2879507260a5c187830d015e00aa01ec001007a0adc02f4035827200040048285010200d4015854d0571000621a8000826704dc0118132826f04dc49b801d110104de010801f026d04e614c836e826f00644474133803e006c441412d85362d42093c44315d1042610882010ec90006084843d0002042421b8a048247110c544411b803a155a086c443152104260008a910886280a083c05308110326004828909b2026a03cc079019103ee21a80bf037203ec329410385a20e2a07bc37d1652019c07a83ff00f5034604a8bb8810b07cc042409f813e2de2052c29b0149022e02884ac805310d4014408980962e12020c42d008100a604482ed02f200a4046808b0b96027e1238b5b010e089c045847c8133002404f809901a203dc0cf40d1801203443f24077809e07f403b8af8820307f45e4406f85a201ba06fc1c701bd03fe21e8aee81ef0cbc13d40df8096037a077c36d0ac1038e0de80e2804b0b1c01240e98592009a039c30d0612018c039803504fd026e04c81370135039e2b885df00e209d40888c2481c7128c21581b681b30c2428940d5837a16340c081a90995034e16d82d7061a00d41b7802a81a30ca41998098819f12ac00240a59732029414240cd8aae14da001c00303fe064a061c26516a9017e144851300bd02de1b9834b068e0a2461683f707ae0e4c01540ad89ae12d2055c2d102e61182053c107033902961fd8072814707c40b3407384f6194c1938062807709dc07a8b6302c60cbc03980ad00c60dec07a8067007604cc0558062813b0a1c03380e501ee0a9204bc2c70991024611280c28087010c008855a811f0a6c142408b83561f9a042c4f702ce068c2c64083961a2c5432181af067a12c4282405f9636017c077408186f20a2203dc0e7027101de2da859b021901d60d3849c80db04b447d4005816a0d5c0024069801203d406080750452047a033c0b301ea0392032c25503da047a002c347000a063a031c005047d0186002824e80bf00140e5403d800a040a01cc005021100d600280fe805700141074027980a0d441194025980a0d4459a400b85ba2d6a002c00b000a207200bc1b316f1001612c825305c2001420b8419004a00f401384230a1a105c05b841b00160edc1bf80a3000a051c0a58b6904a6096c0eb814916c6096420e825d093a00ac020819102f6059c01a801700bd009e013800504c210d42144027800a009c22a8038804f009c002405f8836096c27a8253082e150c105805f0d6a1db43bf87610912113c42d405f8836096c27a8253082e150c0a2805f0e361cd4399848909aa21a202fc41b04b613d4105814901a20ad40458699089e2182015c20b028a052402f86a50d65005e1058145029200ac00b403584a6105c005854304b602dc0ec841b06fe082c01a818909121f5c3e8836b0d6900d63e08801102a00d43ea405f841605140a486b301b2034c34b402b841605140a4802a80830b742298478807b094c12c8301000a105c20c82b1077500e61588160806b0974129818d0416052c0a281470246060c33a86bb00c21c4a013c4170832009615883b8801700141588435051d001602f800b000a00e417280250146092401387bd0fa6005401a8041051600f2020c20b04920c74002403580820924105805f0016009405180270fa6007c002803905ca1ef400a85591656048c20d841d054a1e9c0508062804f002c01280a300ca0a2c01e80270416092400282c100821454005803905ca00940a381490f3600545c0834d01861e8405a803480cb002c01280a304160194011801f0f950196005800500720b94020824905822e4400a87b480bf052c0a4805f0f3e00ec124800b000a00e417287ad002a082c01280a30f92007c020811a80c719fc047405f8492082c00282c1008214543fe40398492002c20c841d000a0bdc20d8039082e0202012c00b000a092401c841d0832009417b805700f500964218041001600141728249004a00543be402584160094002824905822e44124841d08360a8401e828c8083) (ReplayFast.packedGroup 6 0x342002cab100f6002c018800500ce02ea002c003000a02ba018cab1016601ec005812904c6003c001803100ce039403481b3088e005404281a5034102162e28443035e07f44f840318166002c0948263001e00fc0018005088e0054045855d000e16d42b780850062236a042c239079100c64b9803115d5002e13180b3001e000c00580bb16520df404a809c8017036c05d800b03d203f4145843d010901ee001810c80d303d40598069018a03041f18bfa800b07a4059812908aa098c253837d0dfa001407b807b0139024e00a80e7000d0216561891f0206258203fc42f094606040de852b01c62d641ae807f010902460018166811f0e145f2408780260a8a03bc185075a07f411c811100ed000e0018087086a033a043c4af010e02ea045c021003a2232043c003011610d40924061810e018420a83790a7a0532045c4f30982015606c844a800b129c20983b50a7a088a001c003086a001402a40598116188c0a44055816a047201dc9d514a2050c55d400b8042007444340038016115c0018ab0805716c4248400b8056002a01cc01103b5002e00184490985000e00184dd05ba167c0054003807601540148059012613cc21e804f01b600a40478435013607fc05281c70a42181c001816f031e00e404f8b79026a0a1407d80c9167a0242052c98f01b225d204dc98314ae07044e1802302f9024e049843d14ba264c06f8962812710f405480db0266024c04d81ff01be148447280111111026e06d8a57038214ca049c983112223a449c801109c5016601480db097a016449388cd002204fa02cc43d00b101e61d58b0680cb110c498403b816600ec02a8029017201940d984f3095e112c084823480b301645654065886a019202ac511087a12bc56180d913cd010e041801d008500ae049803700aa07740158ab080cb01946044037806e01e2032c0650321015602a82ab00aa10f422480f31542036452740998bde180c5838b7b0dc1015621a805501b6142c28081df087a12140c788c7062207fc00e806102ca248a02ac055086a02e404c809b009e005c0ea82348137063c21e80db030e260c52b83110046013c29980610381026621e819b12aa25ac49c83ab03fe071c0d6821280b303644f6405589e6098402c8055017210f42578235075607fc06c839911e1016621e819b12aa03644a1402b861e04a4052802b00b202641fe845c80b3098402c8b130135028e0ab861880f316340c080790346028a095c4490261024e05d812b09a2051c05c812f031a10f4224844301262aa2097c4d1050212bc21e844309e6024e025818303fe05b42d98b0d01be10d40d7813b0366070c0aa816f15d2012c0c1816d0b66190c2d6861f0b5e15dc010851b0202140c230845f074a0ebc29d831f0cb2196c2fc85a7060604bc049412b8306012c0e68187088e067c08384e303fe005c2d985ef0c06190c21e8485032a217c1d58101025507362248147039a10f45598ab51552293c1d581ff020107360a380b9039a10f452e8ad503fe04041d889de839b02e40a38183095e0eac29281ff01be0be40808b290485036621a8b7c8137036404d41a9839a09a40d4403581b200d2054c04b015101e60de807882c70a9c06d414b816a07ba047c42d011d04ae1d58525160e1b8440c82fd05f60f2c1c0826d0b7104060b18b1c811f0ba41af827e80831c6459080aa8017002c04781010082095c0f14075825609d2020c041029601d20fac0e70bd107c64ad896701ae24f2054c053015101f658c80b10fc101d603e80750081026e1878059014a00ac04d40a5814a000409441ed803a14c20d6c24b0c31059602280ad0022157a056c045079d0136026801902ca06b45c5862d0159059600c8164832f03f40cb8b2883d705bc5868b7083d3098c08940db81b6112a0eac3ab04f9062e219842f145d05a65ba81ae825b056c0ac85c281b704b406d84c0825b12fc06dc1e9025a12bc0f480db085e0aa410840db83d2036c085816901ae019c1ef416983d2036c08580d703d5042e086810a81b707a40ea8263016a07bc00780d701b6111c21e818b15ca10440b481bd00d216320f4c0b509e607a20f5c0670a2d07a605a84e481d3005407441a9802606a205ac0b501c107861d882030731076600a81d88217281421b8a02809f014c027846281c3038405d810b144907661648b0503610386221843f07e501ee070807a817310f405c41c9887a2a5a043c297010d06e60e481b883af229c21b88a283ab2e5454a84371531074e223829e839b06a400888ee8397254c00988848393004c00a8872838322c40088904837322b400888fe836f06dc45e801510fd06de0088013122d06ae22381a68353225c00a886e834f069c45d801510f9069e00880131229067e2238240832f0be41458afe8323054c0cb815482a30b1c164892c802f17142da81ff02d606bc0b7801681b7042c06d409d985a0272018c0150061039620a80e4811f0b74047409980020262032c1f100c9019e059806680f301e42c64147806e0542080c7e7028d00de01b818080fb0b7403e40e7802a039a04ec0b30139035621980d4816f013c08040b5816a02da0c7c30b0a2504860e38051875a01440fe81e70c4e04841c4418b887a062a033c067166d0636224823c80ab0154589417b889212ea02fc2c500bd))) (q (q (ReplayFast.packedGroup 6 0x9c0128a6903ca014406d801311a500961d58351004a010c532402795ce00fc57840098016001400e80010012000c21e844906aa0efc54b8a4314f20eac0ff819d02020e9a005c005003a0004004800b087a05ec52b8acb01b60674460804712c1007601380090056007453084491556036c0a5819d1196259c009804913c5007601585010012009c01c802b003a00f40468447087a110c002802d041a27840d981ff00a60bd41d880590b3617bc02882c3058a09b408787690f1605a41f880bf020a1ac201ec4490076274406d814b033a2264009814480770bd41d885ef160e0b1c288401d8056009c0048a5508922a7c06d814b117e067400e801312be060c05b8462805700e40048027007a00ac10c800d08920144009803b1136015c4eb403b811e0bd413685ef00f100ae02e8449088602340d983510086003400280030076036c0ce89c506a2010c02983d303f217fc01581ca80770d4401d405d86a2010c1d580250a3d00f621e803d158d011e00984e2807b10f452b802706a200e421284628073001428580270072001421e8af1087a00145368217007900fe012835100a6125410f403d800a13fa01cc005080100c60dd817702a9009e004805d0006002c221807b006202340d98a47004e2a22018c07b0886002c0048003151211240298003000a01741d580310366009c5228a49147a09f409c8645042500c6221800302aa05bc52383ab0892111c02981ff0c0e05ac0ab81c70b66149401882f9153629ec5948986804f0eac02981ff035e064c2e285c10bde16c4320807909fa041c282831b02fe05d2004c009007200f40108081085e0014013850b087a14440f089de804f005401f83ab004e10f4093403f800a10f457883e513d900f619c850f002a10bc002843d080e0fac063835105a201d405540398006002400581230006243c0028003039210f454983bf0596146c03c8be70bf500c60ff80828047080c1d88bdc8013001400480310892008c5398a5314c2296c48383ab01b6014c00a81b11166046c2f84023889200c400480391206293406d88af003a008c52a4039800a000c1a884030072242448080db037221cc00e81608073014c01e403180120014224803900622b7c5608925002a0142018c0050062014c01f8935123a0eac06d80bd10f500fe164803f03fe0eac03c8bdd03d617b201fc005157a036c47089f5003a09bc17a4031801a2a9449080db00620054462801d0aba0bd423140398012112400280390a1e011c48c892701b600fc02840478012112401c850f000a0054029804700a3014c0ff812d03fe014c29481571791011e1648015155a036c387801d119900e6002803900a600f41a88065008707fc1d586e1010618142d985c70146041a01ec351000a03a41d58535025500e619c8045007205640ad85c303fa118a01cc045002a0d445c085570ab6157401c82cd059e18142f2862f0b162c3417a84470c620cf45ef803d07ce0e0c02181c70c32037412640438fbe03ba01cc0cb002a0d445c08557059a0b3c30285e50c5e111c318833d17be00f41b383e705160e0c143883d01dd008e02382c9177500260028003007208ac0278449001228f451f8a41078e036c01181b90a6100262248039000a000c09c80b30012010c54e8a8b1506261c4e581c701be01440f84043800602cc004806b00862432035c005000608ac03580431216239c09088ee80d7110c03580830b662c744ac406b92ba26240a089cc807300140018449007228f45258a3f1482036c01883ab115a06e40f640398892000c0358a8314f6244c02980db117200e44e5406b8006010c485890d11de01dc4884043800601140218a7701b622dc4e48039803a00e2021c04500fe07fc02183ab010617b42d98079020e05ac03581590ab5010e002800314ea036c45a822b0086118a03fc003000a29f406d88bd036e273400e81da80f7000c00281c880d3039c2d64005800a017e05a8ab0800b12bc00284f280af030c06d403f802a004c43a402185920202002cab1000a058c03d803f0042017c02b807f03a6014c00e8447019a03fa02bc02100be052c0ce816300d2015c223808b045d01a6010805f003a111c221822f15e5017e009816303a5015e22388d88043052c0ce816303d201a402b844311ae08bc010888a80af014c0f484d109f2007421e805f045e0fb402b405f80a6155c31785e50c0a0d445ef83d30c622e845c0833d05220f9c3ff805e80d3058c009815e80af07a4034403f956201ec0a5800502c613e40018031007e021422b842f00fe06ac02b801d088e237c10b889c80af1c3c21e84470592015c4994085800a2ac40b18003010a025400e809702b2056c0f340979612227204ac70f088e0542042cb09034d01a62ae844305ea27ba02bc5570c5e1794302835117be18c40788275067a0f9c1c187c500bd00fe558800500f6052c0188163000607a401f80690886015c042802301ae1c3c16389ee810b015c04b840b112501a60a58b3702c62ca407e837d05f2025414580eb037e189c0d48aff058e0b24479403f9562001401f807a80b700541e04057802a004c43c403f854e052c131805b001d0016002807b022a0f7a018c03f166d002e0018170800b2ac413180030166003c002805701b602ec05984a716520df407b809d03a2) (ReplayFast.packedGroup 5 0x4641fc856f04d600cc4fd400d804e058c02982a713ee228447b8013008e26c40da81fd0032008c217802f003900060138003090e00540228001046a0b24006870f0036145c0cb847300760eb41f7400d890e00f4000c4af0006000426d8035036a003400f80190a2e121c070806703ad00362178045002a002c0158538800312bc0b9800305a2121c01a81b5008a00541408001002226dc21b81890112003402085b5064602842ba85e300e209d41ea8221070e0a5408b4011806a06d40a78136801323b404689b4800307f40b980090001000e085800301c2121c14d828501b6034c03140038052005c0018435006a03840eb806d036a0494008804b003214e400584ae805308d40148055095d00a6013800309c9005e21a803701c2005c2538061090d005e001803705de00a421a80310a7214b40128027041a08d4016821d0092009c0ff80170f26146c50d4049804e0874016820d00921e4c28d89fa809307fc10189ac803b004c5c8829314310006000801c808f00040ce4043800202c201ac0010251003e000800e806700040aa815302ba00cc07680c10452023408f40258002030a006c01500dd00061d4800d021612bc1d4800100aa08d2000c001004a03840398034804b00941718a07004a0b8c21b8a0a804b000c01283a8807f0a9c01ec0db03ad009e05a805f004d00ee16481d9174e073a01cc019036900be50782c71435007e00f81b4802f014c00b83ab013100ae09280e0804f009c16c8a0a804f11ac2208a06804b0034085402383f618dc5de401d815a01140b982d100d100260d982ba800b017c2798003021600240068129088610f400280c3017206d42578929002a138a005c55b0ab207fc09e4009801610f452e8003000a0024005843d08862a242c6801d02f210cc55f8ad70076277a005c0090b1a00740bc816f000a000c21e800b14ae29b45218a65058e008c4e1400b887a1124002858d02f205bc0058025004e07fc02881c500262abc06d88ce804f10f40958ae701b6029c46a808712dd00962248005030216340de8433000603e40128090801710f40de8433000a000c0bd800b1501009606d84a1032203540f9802e803b13cc00e80090b1a05bc0de84330006014c21e8449004a0eac086800d004e241448d80db00b60142012c43d000a24ac0128a6c804f06c416481f4804b1124029807f001a014c164809301ce05642d68bc2803b143c00481bd08660014001843d02f62a0452b800b9596052c0ff846305ea0e142cd804f00fa118a004c00500060024287843d08922a1c52e8ad71552014406d8013118d0026002801d085e002c004843d0892)) (q (ReplayFast.packedGroup 2 0x641a8893f05de2cb410881fd037a16740214009802600fa003c4870006001c0da80470041001e00182c7090e0004006816300a6098c00389ad112a00244da8019036606f4217800b05de14e41a88113009a26ea003c2c7001a058c26f82ef031606f42c6816f000e21c410488a4800f0b1c0298019000e) (q (ReplayFast.packedGroup 1 0xc11a802500d9000e243800300020034004800702c6002c44f846d11ea066402380388017121c0018001001a0024003805304c600fc007870f0bfa) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17641 : (runProg 6 (evenMask 217) (s17641,get4 s17641 0) p17641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h74 h77 h82 h83 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s17641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6334 u77 77) u119 119),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1485,(R (R Z7586 u83 83) u89 89),Z1485,Z1485⟩,(R u48 Z2456 48),Z3703⟩,⟨⟨(R Z298 u66 66),Z6732,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1765,(R Z7742 u116 116),Z1765,Z1765⟩,Z2786,Z4822⟩,⟨⟨Z626,(R Z6983 u89 89),Z626,Z626⟩,Z1997,Z3121,Z5160⟩,⟨⟨(R u21 Z1151 21),(R Z7343 u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2243 48),Z3394,Z5697⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6494 u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1535 32),(R Z7617 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2507 113),Z3813⟩,⟨⟨Z354,(R Z6811 u83 83),Z354,Z354⟩,⟨(R Z1865 u116 116),(R Z7770 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u113 Z2921 113),Z4991⟩,⟨⟨Z724,Z7013,Z724,Z724⟩,(R u48 Z2045 48),Z3179,Z5229⟩,⟨⟨(R u96 Z1236 96),(R Z7386 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2304,Z3454,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6578 u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1606 96),(R Z7690 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u51 (R u49 Z2587 49) 51),Z3869⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z6857 u116 116),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1924,Z7800,Z1924,Z1924⟩,Z2989,Z5062⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7075 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2110,(R Z3261 u119 119),Z5263⟩,⟨⟨Z1363,(R (R Z7437 u77 77) u89 89),Z1363,Z1363⟩,(R Z2347 u77 77),Z3557,(R Z6086 u119 119)⟩⟩,⟨⟨⟨Z261,(R Z6666 u116 116),Z261,Z261⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7715 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2759 u50 50) u53 53),Z4148⟩,⟨⟨Z544,Z6882,Z544,Z544⟩,⟨Z1958,(R (R Z7833 u116 116) u119 119),Z1958,Z1958⟩,Z3035,Z5100⟩,⟨⟨(R Z1015 u18 18),(R Z7146 u116 116),(R Z1015 u18 18),(R Z1015 u18 18)⟩,(R u74 Z2181 74),Z3327,Z5357⟩,⟨⟨(R u32 Z1426 32),(R (R Z7470 u77 77) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2386 112),Z3635,Z6262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6410 u83 83),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z7600 u83 83),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u48 Z2462 48),Z3715⟩,⟨⟨Z309,(R Z6742 u116 116),Z309,Z309⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7750 u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2796,Z4904⟩,⟨⟨Z634,(R Z6991 u89 89),Z634,Z634⟩,Z2004,Z3132,Z5183⟩,⟨⟨(R u21 Z1164 21),Z7361,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2255 48),Z3424,Z5728⟩⟩,⟨⟨⟨Z146,(R (R Z6518 u89 89) u119 119),Z146,Z146⟩,⟨(R u96 Z1559 96),(R (R Z7621 u83 83) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3831⟩,⟨⟨Z380,(R Z6816 u83 83),Z380,Z380⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7776 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 Z2933 113),Z5001⟩,⟨⟨Z738,(R (R Z7023 u116 116) u119 119),Z738,Z738⟩,(R u112 Z2061 112),Z3184,Z5242⟩,⟨⟨(R u96 Z1244 96),(R Z7393 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2310,Z3467,Z6030⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6606 u116 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1636 32),(R Z7694 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3873⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6865 u119 119),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1931,(R Z7806 u116 116),Z1931,Z1931⟩,Z2995,Z5066⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7100 u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2134,(R u48 (R u32 Z3283 32) 48),Z5267⟩,⟨⟨Z1375,(R Z7446 u77 77),Z1375,Z1375⟩,(R u48 Z2352 48),Z3564,(R Z6110 u77 77)⟩⟩,⟨⟨⟨Z265,(R Z6694 u119 119),Z265,Z265⟩,⟨Z1712,(R (R Z7720 u89 89) u116 116),Z1712,Z1712⟩,Z2770,Z4742⟩,⟨⟨(R Z563 u67 67),(R Z6926 u116 116),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1967,(R (R Z7837 u116 116) u119 119),Z1967,Z1967⟩,(R Z3049 u115 115),Z5122⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z7159 u116 116) u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2204,Z3337,Z5501⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7475 u77 77) u116 116) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2403 48),Z3661,Z6274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6428 u83 83) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1520 32),(R (R Z7606 u83 83) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2471 48),Z3758⟩,⟨⟨Z323,(R Z6773 u116 116),Z323,Z323⟩,⟨Z1833,(R (R Z7755 u116 116) u119 119),Z1833,Z1833⟩,Z2841,Z4923⟩,⟨⟨Z671,(R Z6997 u119 119),Z671,Z671⟩,Z2021,Z3154,Z5203⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7373 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2273 112),Z3436,Z5744⟩⟩,⟨⟨⟨Z164,Z6538,Z164,Z164⟩,⟨(R u32 Z1575 32),(R Z7625 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2556 113),Z3854⟩,⟨⟨Z405,(R (R Z6833 u89 89) u116 116),Z405,Z405⟩,⟨Z1899,(R (R Z7783 u116 116) u119 119),Z1899,Z1899⟩,Z2965,Z5007⟩,⟨⟨Z749,(R Z7033 u119 119),Z749,Z749⟩,(R u112 Z2073 112),Z3208,Z5254⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7416 u77 77) u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2315,Z3521,(R Z6058 u89 89)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6630 u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1645 96),(R (R Z7701 u89 89) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2712 113),Z3879⟩,⟨⟨Z519,(R (R Z6870 u116 116) u119 119),Z519,Z519⟩,⟨Z1943,(R Z7818 u116 116),Z1943,Z1943⟩,Z2999,Z5070⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z7104 u83 83),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,Z2144,(R u112 (R u96 Z3309 96) 112),Z5293⟩,⟨⟨Z1405,(R Z7454 u77 77),Z1405,Z1405⟩,(R u48 Z2362 48),Z3614,Z6142⟩⟩,⟨⟨⟨Z272,(R Z6718 u83 83),Z272,Z272⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7729 u89 89) u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2776,Z4763⟩,⟨⟨Z590,(R (R Z6940 u77 77) u116 116),Z590,Z590⟩,⟨Z1971,(R Z7841 u116 116),Z1971,Z1971⟩,Z3078,Z5139⟩,⟨⟨(R u21 Z1098 21),(R Z7167 u119 119),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2224,Z3372,Z5533⟩,⟨⟨(R u96 Z1456 96),(R (R Z7484 u77 77) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2410 48),Z3670,(R (R Z6306 u77 77) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6436 u83 83) u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1531 32),(R (R Z7612 u83 83) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2480 112),Z3762⟩,⟨⟨(R Z348 u67 67),(R Z6786 u77 77),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1846,(R Z7764 u119 119),Z1846,Z1846⟩,(R (R Z2887 u116 116) u119 119),Z4940⟩,⟨⟨Z695,Z7002,Z695,Z695⟩,(R Z2028 u119 119),Z3158,Z5217⟩,⟨⟨(R u32 Z1218 32),Z7382,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2286 112),Z3446,Z5951⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6558,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1580 32),(R Z7630 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u51 (R u49 Z2577 49) 51),Z3863⟩,⟨⟨(R u74 Z488 74),Z6845,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1919,(R Z7792 u119 119),Z1919,Z1919⟩,Z2978,Z5058⟩,⟨⟨(R Z774 u77 77),(R Z7062 u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R Z2105 u9 9) u33 33),Z3235,Z5259⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),(R (R Z7420 u77 77) u83 83),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R Z2343 u77 77),Z3533,Z6074⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6650,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1650 96),(R (R Z7708 u89 89) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2748,Z3884⟩,⟨⟨Z531,Z6876,Z531,Z531⟩,⟨Z1954,(R Z7823 u119 119),Z1954,Z1954⟩,Z3026,Z5083⟩,⟨⟨(R u51 Z955 51),(R Z7133 u119 119),(R u51 Z955 51),(R u51 Z955 51)⟩,(R u74 Z2172 74),Z3321,Z5303⟩,⟨⟨(R Z1411 u83 83),(R Z7460 u77 77),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u112 Z2376 112),Z3618,(R Z6242 u83 83)⟩⟩,⟨⟨⟨Z293,(R Z6727 u119 119),Z293,Z293⟩,⟨(R Z1760 u66 66),(R Z7735 u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2781,Z4775⟩,⟨⟨Z600,(R (R Z6965 u83 83) u116 116),Z600,Z600⟩,Z1977,Z3105,Z5145⟩,⟨⟨(R u82 Z1140 82),(R Z7324 u83 83),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2232,Z3385,Z5658⟩,⟨⟨Z1476,(R (R (R Z7582 u83 83) u89 89) u116 116),Z1476,Z1476⟩,(R u112 Z2431 112),Z3684,(R Z6322 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6338 u77 77),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1486 21),(R (R Z7591 u83 83) u116 116),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2457 48),Z3704⟩,⟨⟨(R Z299 u66 66),(R Z6735 u83 83),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1796,Z7745,Z1796,Z1796⟩,(R u51 Z2792 51),Z4838⟩,⟨⟨Z627,(R Z6985 u89 89),Z627,Z627⟩,Z1998,(R (R Z3127 u53 53) u57 57),Z5167⟩,⟨⟨(R u21 Z1160 21),(R (R Z7347 u89 89) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2247 48),Z3395,Z5712⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6498 u89 89),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1549 96),(R (R Z7618 u83 83) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2508 113),Z3823⟩,⟨⟨Z377,(R (R Z6812 u83 83) u116 116),Z377,Z377⟩,⟨Z1866,(R Z7772 u119 119),Z1866,Z1866⟩,(R u113 Z2924 113),Z4996⟩,⟨⟨Z735,(R Z7016 u116 116),Z735,Z735⟩,(R u48 Z2048 48),Z3180,Z5230⟩,⟨⟨(R u96 Z1238 96),(R Z7388 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2305,Z3455,Z5994⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6586 u119 119),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1628 32),(R (R Z7691 u89 89) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u51 (R u49 Z2588 49) 51),Z3870⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z6859 u119 119),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1925,(R Z7803 u116 116),Z1925,Z1925⟩,Z2990,Z5063⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7076 u77 77) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2115,(R Z3262 u119 119),Z5264⟩,⟨⟨Z1371,(R (R (R Z7438 u77 77) u89 89) u116 116),Z1371,Z1371⟩,(R u48 Z2349 48),Z3559,Z6090⟩⟩,⟨⟨⟨Z262,(R Z6670 u116 116),Z262,Z262⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7717 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2763,Z4172⟩,⟨⟨(R Z559 u67 67),Z6893,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1959,(R Z7834 u116 116),Z1959,Z1959⟩,Z3037,Z5104⟩,⟨⟨(R u82 Z1027 82),(R Z7152 u116 116),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u74 Z2182 74),Z3328,Z5368⟩,⟨⟨(R u32 Z1430 32),(R Z7471 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2387 112),Z3639,Z6266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6414 u83 83),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z7601 u83 83) u119 119),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u48 Z2466 48),Z3716⟩,⟨⟨Z310,(R Z6744 u119 119),Z310,Z310⟩,⟨Z1818,Z7751,Z1818,Z1818⟩,(R u51 Z2804 51),Z4910⟩,⟨⟨(R Z639 u9 9),Z6993,(R Z639 u9 9),(R Z639 u9 9)⟩,Z2010,Z3133,Z5184⟩,⟨⟨Z1173,(R Z7364 u116 116),Z1173,Z1173⟩,(R u48 Z2260 48),Z3427,Z5733⟩⟩,⟨⟨⟨Z152,(R Z6526 u89 89),Z152,Z152⟩,⟨(R u96 Z1560 96),(R (R Z7622 u83 83) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2553 113),Z3842⟩,⟨⟨Z386,(R Z6817 u83 83),Z386,Z386⟩,⟨(R (R Z1894 u33 33) u53 53),Z7779,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u113 Z2936 113),Z5003⟩,⟨⟨Z739,(R Z7026 u116 116),Z739,Z739⟩,(R u112 Z2064 112),Z3189,Z5247⟩,⟨⟨(R u96 Z1245 96),(R Z7394 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2312,Z3512,Z6038⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6610,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1638 32),(R Z7696 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u51 Z2633 51),Z3874⟩,⟨⟨Z512,Z6866,Z512,Z512⟩,⟨Z1934,(R Z7807 u116 116),Z1934,Z1934⟩,Z2996,Z5067⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7101 u83 83) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2135,(R u48 (R u32 Z3284 32) 48),Z5272⟩,⟨⟨Z1376,(R Z7450 u77 77),Z1376,Z1376⟩,(R u48 Z2359 48),Z3566,(R Z6118 u83 83)⟩⟩,⟨⟨⟨Z266,(R Z6698 u119 119),Z266,Z266⟩,⟨Z1723,(R (R Z7721 u89 89) u116 116),Z1723,Z1723⟩,Z2771,Z4751⟩,⟨⟨(R Z564 u67 67),Z6927,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1968,(R (R Z7838 u116 116) u119 119),Z1968,Z1968⟩,(R Z3051 u115 115),Z5127⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7160 u116 116),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2205,Z3338,Z5524⟩,⟨⟨(R u96 Z1446 96),(R (R Z7476 u77 77) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2404 48),Z3665,(R Z6278 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6430 u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1521 32),(R (R Z7608 u83 83) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2472 112),Z3759⟩,⟨⟨Z326,(R Z6775 u119 119),Z326,Z326⟩,⟨Z1834,(R Z7756 u116 116),Z1834,Z1834⟩,Z2864,Z4926⟩,⟨⟨Z679,Z6998,Z679,Z679⟩,(R Z2024 u119 119),Z3155,Z5208⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7377 u116 116),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,(R u112 Z2279 112),Z3437,Z5745⟩⟩,⟨⟨⟨Z165,(R Z6546 u116 116),Z165,Z165⟩,⟨(R u32 Z1576 32),(R (R Z7627 u83 83) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 (R u82 Z2557 82) 113),Z3859⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6836 u89 89),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1905,(R Z7784 u116 116),Z1905,Z1905⟩,(R (R Z2967 u50 50) u57 57),Z5043⟩,⟨⟨Z768,Z7034,Z768,Z768⟩,(R u112 Z2074 112),Z3210,Z5255⟩,⟨⟨Z1307,(R (R (R Z7417 u77 77) u83 83) u116 116),Z1307,Z1307⟩,Z2319,Z3522,Z6062⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6634,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1646 96),(R Z7702 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2713 113),Z3880⟩,⟨⟨Z522,(R Z6871 u116 116),Z522,Z522⟩,⟨Z1948,(R (R Z7819 u116 116) u119 119),Z1948,Z1948⟩,(R u51 Z3004 51),Z5071⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z7118 u89 89),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,(R Z2159 u10 10),(R u112 (R u96 Z3310 96) 112),Z5298⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R (R Z7455 u77 77) u116 116),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2363 48),Z3615,(R Z6146 u116 116)⟩⟩,⟨⟨⟨Z277,(R Z6720 u89 89),Z277,Z277⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7731 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2777,Z4769⟩,⟨⟨(R Z591 u10 10),(R Z6941 u77 77),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1972,(R Z7844 u119 119),Z1972,Z1972⟩,Z3101,Z5141⟩,⟨⟨(R u21 Z1105 21),(R Z7168 u119 119),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2229,Z3375,Z5537⟩,⟨⟨(R u96 Z1457 96),(R (R Z7485 u77 77) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2411 48),Z3675,(R Z6310 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6438 u83 83),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1532 32),(R Z7613 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2483 112),Z3763⟩,⟨⟨(R Z349 u67 67),(R Z6790 u77 77),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1848,Z7766,Z1848,Z1848⟩,(R (R Z2888 u116 116) u119 119),Z4957⟩,⟨⟨(R Z697 u10 10),(R Z7003 u116 116),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2032 48),Z3163,Z5223⟩,⟨⟨(R u32 Z1221 32),(R Z7383 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2287 112),Z3447,Z5954⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6566,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1581 32),(R Z7631 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u51 (R u49 Z2578 49) 51),Z3864⟩,⟨⟨(R u74 Z491 74),Z6846,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1920,(R Z7793 u119 119),Z1920,Z1920⟩,Z2984,Z5059⟩,⟨⟨Z777,(R Z7064 u119 119),Z777,Z777⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3236,Z5260⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),(R (R Z7421 u77 77) u83 83),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R Z2344 u77 77),Z3540,Z6076⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z6658 u116 116) u119 119),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1653 96),(R Z7709 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2749,Z3885⟩,⟨⟨Z532,(R Z6879 u119 119),Z532,Z532⟩,⟨Z1955,(R Z7828 u119 119),Z1955,Z1955⟩,Z3029,Z5091⟩,⟨⟨(R u51 Z956 51),Z7134,(R u51 Z956 51),(R u51 Z956 51)⟩,(R u74 Z2177 74),Z3323,Z5304⟩,⟨⟨(R u32 Z1414 32),(R (R Z7462 u77 77) u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2377 112),Z3619,(R Z6250 u89 89)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6728,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1761 u66 66),Z7738,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2783,Z4779⟩,⟨⟨Z616,(R (R Z6967 u83 83) u119 119),Z616,Z616⟩,Z1981,Z3108,Z5146⟩,⟨⟨(R Z1145 u85 85),(R (R Z7326 u83 83) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2233,Z3388,Z5659⟩,⟨⟨(R u21 Z1480 21),(R (R Z7583 u83 83) u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2432 112),Z3688,(R Z6324 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6346 u77 77),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7593 u83 83) u119 119),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u48 Z2458 48),Z3706⟩,⟨⟨Z300,(R Z6737 u89 89),Z300,Z300⟩,⟨(R (R Z1814 u67 67) u115 115),Z7747,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u51 Z2793 51),Z4854⟩,⟨⟨Z628,(R (R Z6986 u89 89) u116 116),Z628,Z628⟩,Z1999,(R (R Z3130 u53 53) u57 57),Z5173⟩,⟨⟨(R u21 Z1161 21),(R (R Z7349 u89 89) u119 119),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2249 48),Z3397,Z5720⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6506 u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1557 96),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2509 113),Z3829⟩,⟨⟨Z378,(R Z6813 u83 83),Z378,Z378⟩,⟨(R Z1870 u116 116),Z7773,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u113 Z2927 113),Z4998⟩,⟨⟨Z736,Z7019,Z736,Z736⟩,(R u48 Z2050 48),Z3181,Z5231⟩,⟨⟨(R u96 Z1241 96),Z7389,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2307,Z3456,Z6002⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z6594,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1632 32),(R Z7692 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3871⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z6860,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1929,(R (R Z7804 u116 116) u119 119),Z1929,Z1929⟩,Z2991,Z5064⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7096 u83 83) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2128,(R u48 (R u32 Z3274 32) 48),Z5265⟩,⟨⟨Z1372,(R (R (R Z7440 u77 77) u89 89) u119 119),Z1372,Z1372⟩,(R u48 Z2350 48),Z3560,Z6093⟩⟩,⟨⟨⟨Z263,(R Z6674 u119 119),Z263,Z263⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7718 u89 89) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2764,Z4212⟩,⟨⟨(R Z560 u67 67),(R Z6895 u116 116),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1960,(R Z7835 u116 116),Z1960,Z1960⟩,Z3044,Z5110⟩,⟨⟨(R u82 Z1029 82),(R Z7154 u119 119),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2183,Z3333,Z5455⟩,⟨⟨(R u32 Z1431 32),(R Z7473 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2389 112),Z3641,(R Z6270 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6418 u83 83),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7603 u83 83),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u48 Z2467 48),Z3735⟩,⟨⟨Z320,Z6746,Z320,Z320⟩,⟨Z1821,Z7753,Z1821,Z1821⟩,(R u51 Z2805 51),Z4912⟩,⟨⟨(R Z643 u9 9),Z6994,(R Z643 u9 9),(R Z643 u9 9)⟩,Z2014,Z3137,Z5185⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7366 u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u48 Z2261 48),Z3433,Z5738⟩⟩,⟨⟨⟨Z158,(R Z6530 u89 89),Z158,Z158⟩,⟨(R u32 Z1573 32),(R (R Z7623 u83 83) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2554 113),Z3848⟩,⟨⟨Z403,(R Z6829 u89 89),Z403,Z403⟩,⟨(R (R Z1896 u33 33) u53 53),Z7781,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2946,Z5005⟩,⟨⟨Z740,Z7029,Z740,Z740⟩,(R u112 Z2067 112),Z3206,Z5249⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2313,Z3517,(R Z6042 u77 77)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6614 u119 119),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1642 32),(R Z7698 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2645,Z3875⟩,⟨⟨Z517,Z6868,Z517,Z517⟩,⟨Z1937,(R Z7808 u119 119),Z1937,Z1937⟩,Z2997,Z5068⟩,⟨⟨(R u82 Z920 82),(R Z7102 u83 83),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2136,(R u112 (R u96 Z3300 96) 112),Z5280⟩,⟨⟨Z1380,(R Z7452 u77 77),Z1380,Z1380⟩,(R u48 Z2360 48),Z3572,(R Z6126 u89 89)⟩⟩,⟨⟨⟨Z267,Z6713,Z267,Z267⟩,⟨Z1730,(R (R Z7722 u89 89) u116 116),Z1730,Z1730⟩,Z2774,Z4756⟩,⟨⟨Z565,(R (R Z6933 u77 77) u83 83),Z565,Z565⟩,⟨Z1969,(R (R Z7839 u116 116) u119 119),Z1969,Z1969⟩,Z3075,Z5133⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7161 u116 116),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2214,Z3339,Z5526⟩,⟨⟨(R u96 Z1450 96),(R (R Z7478 u77 77) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2405 48),Z3666,Z6286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6434 u83 83) u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1522 32),(R Z7610 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2473 112),Z3760⟩,⟨⟨Z341,(R (R Z6780 u77 77) u83 83),Z341,Z341⟩,⟨Z1843,(R Z7757 u116 116),Z1843,Z1843⟩,Z2865,Z4932⟩,⟨⟨Z680,Z6999,Z680,Z680⟩,Z2025,Z3156,Z5211⟩,⟨⟨(R u32 Z1203 32),(R Z7379 u119 119),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2280 112),Z3439,Z5746⟩⟩,⟨⟨⟨Z186,Z6550,Z186,Z186⟩,⟨(R u32 Z1578 32),(R (R Z7628 u83 83) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 (R u82 Z2558 82) 113),Z3860⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6840,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1906,(R Z7786 u116 116),Z1906,Z1906⟩,(R (R Z2970 u50 50) u57 57),Z5046⟩,⟨⟨(R Z772 u77 77),Z7035,(R Z772 u77 77),(R Z772 u77 77)⟩,Z2083,Z3233,Z5257⟩,⟨⟨(R Z1330 u10 10),(R (R Z7418 u77 77) u83 83),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2335,Z3524,Z6066⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6638 u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1648 96),(R Z7705 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2724 113),Z3881⟩,⟨⟨Z529,(R Z6873 u116 116),Z529,Z529⟩,⟨Z1950,(R Z7820 u116 116),Z1950,Z1950⟩,Z3005,Z5072⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R (R Z7122 u89 89) u116 116),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,(R Z2162 u10 10),Z3317,Z5299⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7457 u77 77) u119 119),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2364 48),Z3616,(R Z6154 u119 119)⟩⟩,⟨⟨⟨Z281,Z6724,Z281,Z281⟩,⟨(R (R Z1737 u33 33) u50 50),Z7733,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2778,Z4770⟩,⟨⟨(R u74 Z593 74),(R (R Z6960 u83 83) u89 89),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1974,(R Z7851 u119 119),Z1974,Z1974⟩,(R Z3103 u116 116),Z5143⟩,⟨⟨(R Z1121 u18 18),(R (R Z7301 u77 77) u116 116),(R Z1121 u18 18),(R Z1121 u18 18)⟩,Z2230,Z3378,Z5561⟩,⟨⟨Z1466,(R Z7487 u77 77),Z1466,Z1466⟩,(R u112 Z2428 112),Z3677,(R Z6314 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6442 u83 83),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1533 32),(R (R Z7614 u83 83) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2485 112),Z3764⟩,⟨⟨(R Z351 u67 67),(R Z6791 u77 77),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1851,Z7767,Z1851,Z1851⟩,(R (R Z2891 u116 116) u119 119),Z4971⟩,⟨⟨(R u74 Z715 74),Z7006,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u48 Z2039 48),Z3165,Z5224⟩,⟨⟨(R u96 Z1232 96),(R (R Z7384 u116 116) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2295,Z3449,Z5958⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6569,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1582 32),(R Z7688 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u51 (R u49 Z2579 49) 51),Z3866⟩,⟨⟨(R u74 Z495 74),Z6847,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1922,Z7795,Z1922,Z1922⟩,Z2985,Z5060⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7065,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3249,Z5261⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),(R (R Z7422 u77 77) u83 83),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R Z2345 u77 77),Z3553,(R Z6078 u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z6660 u116 116) u119 119),Z247,Z247⟩,⟨(R u96 Z1655 96),(R (R Z7712 u89 89) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2754,Z3886⟩,⟨⟨(R Z533 u9 9),(R Z6880 u119 119),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1956,(R Z7829 u119 119),Z1956,Z1956⟩,Z3031,Z5093⟩,⟨⟨Z989,Z7136,Z989,Z989⟩,(R u74 Z2178 74),Z3325,Z5305⟩,⟨⟨(R u32 Z1419 32),(R (R Z7464 u77 77) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2378 112),Z3620,Z6254⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6729,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1762 u66 66),Z7740,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2784,Z4802⟩,⟨⟨Z621,(R Z6969 u83 83),Z621,Z621⟩,Z1992,Z3109,Z5147⟩,⟨⟨Z1148,(R (R Z7328 u83 83) u119 119),Z1148,Z1148⟩,Z2235,Z3392,Z5694⟩,⟨⟨(R u21 Z1483 21),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2434 112),Z3697,(R (R Z6326 u77 77) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z6406 u83 83) u89 89),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7599 u83 83) u116 116),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2461 48),Z3708⟩,⟨⟨Z308,Z6740,Z308,Z308⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7748 u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2795,Z4878⟩,⟨⟨Z632,(R Z6989 u89 89),Z632,Z632⟩,Z2002,(R (R Z3131 u53 53) u57 57),Z5178⟩,⟨⟨(R u21 Z1162 21),Z7359,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u48 Z2253 48),Z3399,Z5727⟩⟩,⟨⟨⟨Z141,(R (R Z6510 u89 89) u116 116),Z141,Z141⟩,⟨(R u96 Z1558 96),(R (R Z7620 u83 83) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2515 113),Z3830⟩,⟨⟨Z379,(R (R Z6814 u83 83) u119 119),Z379,Z379⟩,⟨Z1871,Z7775,Z1871,Z1871⟩,(R u113 Z2930 113),Z4999⟩,⟨⟨Z737,Z7021,Z737,Z737⟩,(R u112 Z2058 112),Z3182,Z5236⟩,⟨⟨(R u96 Z1242 96),(R Z7392 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2308,Z3465,(R Z6006 u116 116)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6602,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1633 32),(R (R Z7693 u89 89) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 (R u49 Z2590 49) 51),Z3872⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z6863 u116 116),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1930,(R Z7805 u116 116),Z1930,Z1930⟩,Z2994,Z5065⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7099 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2133,(R u48 (R u32 Z3280 32) 48),Z5266⟩,⟨⟨Z1374,(R Z7445 u77 77),Z1374,Z1374⟩,(R u48 Z2351 48),Z3561,Z6098⟩⟩,⟨⟨⟨Z264,Z6686,Z264,Z264⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7719 u89 89) u116 116) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2769,Z4236⟩,⟨⟨(R Z562 u67 67),Z6922,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1963,(R Z7836 u116 116),Z1963,Z1963⟩,(R Z3046 u115 115),Z5116⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z7155,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,Z2189,Z3335,Z5459⟩,⟨⟨(R u32 Z1432 32),(R (R Z7474 u77 77) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2402 48),Z3654,(R Z6272 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z6422 u83 83),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z7605 u83 83),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u48 Z2468 48),Z3756⟩,⟨⟨Z322,(R Z6766 u83 83),Z322,Z322⟩,⟨Z1822,(R Z7754 u116 116),Z1822,Z1822⟩,Z2807,Z4916⟩,⟨⟨(R Z644 u9 9),(R Z6995 u116 116),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2016,Z3152,Z5186⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7371 u116 116),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,(R u112 Z2269 112),Z3434,Z5743⟩⟩,⟨⟨⟨Z159,Z6534,Z159,Z159⟩,⟨(R u32 Z1574 32),(R Z7624 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 (R u82 Z2555 82) 113),Z3849⟩,⟨⟨Z404,(R Z6832 u89 89),Z404,Z404⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7782 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2959,Z5006⟩,⟨⟨Z747,(R Z7032 u119 119),Z747,Z747⟩,(R u112 Z2071 112),Z3207,Z5253⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7415 u77 77) u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2314,Z3519,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z6622,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1643 96),(R (R Z7699 u89 89) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2646,Z3878⟩,⟨⟨Z518,(R Z6869 u116 116),Z518,Z518⟩,⟨Z1942,(R Z7814 u119 119),Z1942,Z1942⟩,Z2998,Z5069⟩,⟨⟨(R u82 Z927 82),(R (R Z7103 u83 83) u119 119),(R u82 Z927 82),(R u82 Z927 82)⟩,Z2141,(R u112 (R u96 Z3306 96) 112),Z5287⟩,⟨⟨Z1383,(R Z7453 u77 77),Z1383,Z1383⟩,(R u48 Z2361 48),Z3613,Z6130⟩⟩,⟨⟨⟨Z270,(R Z6716 u77 77),Z270,Z270⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7727 u89 89) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2775,Z4757⟩,⟨⟨(R Z588 u10 10),(R Z6936 u77 77),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1970,(R Z7840 u116 116),Z1970,Z1970⟩,Z3077,Z5138⟩,⟨⟨Z1095,(R Z7162 u116 116),Z1095,Z1095⟩,Z2223,Z3351,Z5531⟩,⟨⟨(R u96 Z1452 96),(R (R Z7479 u77 77) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2407 48),Z3668,(R (R Z6298 u77 77) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),(R (R Z6435 u83 83) u119 119),(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,⟨(R u32 Z1523 32),(R Z7611 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2476 112),Z3761⟩,⟨⟨(R Z347 u67 67),(R Z6783 u77 77),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1845,(R Z7758 u116 116),Z1845,Z1845⟩,Z2866,Z4933⟩,⟨⟨(R Z694 u10 10),Z7000,(R Z694 u10 10),(R Z694 u10 10)⟩,(R Z2027 u119 119),Z3157,Z5213⟩,⟨⟨(R u32 Z1215 32),Z7380,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2285 112),Z3445,Z5879⟩⟩,⟨⟨⟨Z187,(R Z6554 u119 119),Z187,Z187⟩,⟨(R u32 Z1579 32),(R (R Z7629 u83 83) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u51 (R u49 Z2576 49) 51),Z3861⟩,⟨⟨(R u65 Z447 65),Z6841,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1911,(R Z7791 u119 119),Z1911,Z1911⟩,(R (R Z2971 u50 50) u57 57),Z5057⟩,⟨⟨(R Z773 u77 77),(R Z7055 u83 83),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2084,Z3234,Z5258⟩,⟨⟨(R (R Z1333 u10 10) u18 18),(R (R (R Z7419 u77 77) u83 83) u119 119),(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,Z2338,Z3525,Z6070⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6646,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1649 96),(R (R Z7706 u89 89) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2734,Z3882⟩,⟨⟨Z530,(R Z6874 u119 119),Z530,Z530⟩,⟨Z1951,(R Z7822 u116 116),Z1951,Z1951⟩,Z3009,Z5077⟩,⟨⟨(R u51 Z954 51),(R Z7131 u116 116),(R u51 Z954 51),(R u51 Z954 51)⟩,(R u74 Z2171 74),Z3319,Z5302⟩,⟨⟨(R Z1409 u89 89),(R Z7458 u77 77),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2375 112),Z3617,Z6162⟩⟩,⟨⟨⟨Z283,(R Z6725 u116 116),Z283,Z283⟩,⟨Z1749,Z7734,Z1749,Z1749⟩,Z2780,Z4773⟩,⟨⟨(R u74 Z595 74),(R Z6964 u83 83),(R u74 Z595 74),(R u74 Z595 74)⟩,Z1976,(R Z3104 u116 116),Z5144⟩,⟨⟨(R u82 Z1138 82),(R (R Z7303 u77 77) u119 119),(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2231,Z3384,Z5603⟩,⟨⟨(R u21 Z1474 21),(R (R Z7581 u83 83) u89 89),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2429 112),Z3679,(R Z6318 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z6446 u83 83),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1534 32),(R Z7616 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2487 112),Z3810⟩,⟨⟨(R Z352 u67 67),(R (R Z6807 u83 83) u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1853,Z7769,Z1853,Z1853⟩,(R Z2892 u116 116),Z4973⟩,⟨⟨(R Z721 u77 77),(R Z7010 u116 116),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u48 Z2044 48),Z3175,Z5227⟩,⟨⟨(R u96 Z1235 96),(R Z7385 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2302,Z3452,(R Z5970 u77 77)⟩⟩,⟨⟨⟨Z194,Z6574,Z194,Z194⟩,⟨(R u96 Z1604 96),(R Z7689 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u51 (R u49 Z2586 49) 51),Z3868⟩,⟨⟨(R u74 Z501 74),Z6856,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1923,(R Z7797 u116 116),Z1923,Z1923⟩,Z2988,Z5061⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7069 u77 77) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3260,Z5262⟩,⟨⟨Z1360,(R (R Z7434 u77 77) u89 89),Z1360,Z1360⟩,(R Z2346 u77 77),Z3555,Z6082⟩⟩,⟨⟨⟨Z260,(R Z6665 u116 116),Z260,Z260⟩,⟨(R u96 Z1658 96),(R (R Z7714 u89 89) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2756 u50 50) u53 53),Z4124⟩,⟨⟨(R Z538 u9 9),Z6881,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1957,Z7831,Z1957,Z1957⟩,Z3032,Z5097⟩,⟨⟨Z999,Z7145,Z999,Z999⟩,(R u74 Z2180 74),Z3326,Z5306⟩,⟨⟨(R u32 Z1425 32),(R (R Z7468 u77 77) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2385 112),Z3632,Z6261⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6730,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1763 u66 66),Z7741,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2785,Z4821⟩,⟨⟨Z622,(R Z6982 u89 89),Z622,Z622⟩,Z1993,Z3115,Z5152⟩,⟨⟨(R u21 Z1149 21),(R Z7330 u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2238,Z3393,Z5695⟩,⟨⟨(R u21 Z1484 21),(R (R Z7585 u83 83) u89 89),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2436 112),Z3701,(R Z6329 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17641 ok17641)
