import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s40518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 9002902898769591320590) (lf 57349)) (node (lf 855771900802154638) (lf 8043681219631762702360) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 57729259987013) (lf 9297996782744185028662) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353229) (lf 1157533969039278148) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3408193) (lf 9076743921558627172372) (lf 1155085)) (node (lf 3288703017) (lf 7527172387765978988572) (lf 3288703017) (lf 3288703017)) (node (lf 100948774286038799349235726) (lf 8855355999663247949896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528037642313) (lf 5239505895649074839560) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 945864778902454322) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 7822338308443889827870) (lf 16711622839) (lf 16711622839)) (node (lf 64327135043605) (lf 88520216551438) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618382004) (lf 9002902895471056437256) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118207768879251) (lf 7822194185559232315408) (lf 9224317901636362715206) (lf 118207768879251)) (node (lf 499769) (lf 9298077842039919706156) (lf 499769) (lf 499769)) (node (lf 5973401673) (lf 78073983467534) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 9002893890470824935436) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 172037) (lf 3162395) (lf 1107963581578412046) (lf 172037)) (node (lf 160532187676712) (lf 6862900449926877265948) (lf 160532187676712) (lf 160532187676712)) (node (lf 972891882211819656) (lf 9372026953419035902006) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 14967070927) (lf 1157540566243360838) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720901) (lf 3457353) (lf 82470620250134) (lf 86321394720901)) (node (lf 1378133375436881971) (lf 9372062967922403770396) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14966972559) (lf 9372081006510169096264) (lf 14966972559) (lf 14966972559)) (node (lf 17114734767) (lf 7231763262812585050120) (lf 17114734767) (lf 17114734767))) (node (node (lf 115458788458643) (lf 3277179) (lf 1126015363751493682) (lf 115458788458643)) (node (lf 12752224443) (lf 9150566932148176764958) (lf 12752224443) (lf 12752224443)) (node (lf 134705007206597) (lf 891801246032773128) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672215) (lf 1107960283043528712) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210772) (lf 7822320286348798918672) (lf 1107996566927245386) (lf 84628054252200188107210772)) (node (lf 1450145) (lf 7379508373079091216430) (lf 1450145) (lf 1450145)) (node (lf 16711885001) (lf 909808497246945300) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 945832894810177548) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1122313) (lf 3522847) (lf 882786895388885012) (lf 1122313)) (node (lf 101166882300040) (lf 6641602571436743295004) (lf 101166882300040) (lf 101166882300040)) (node (lf 8634004080183119200394) (lf 8043699252721969889338) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 106390194915959185433296928) (lf 111061479817290) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25839664226311) (lf 3227987) (lf 9002902903167637831702) (lf 25839664226311)) (node (lf 134153036562613) (lf 8855220868584682405918) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448465) (lf 9150539936938691559502) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 666607518889443336) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86321931657349) (lf 878288799225069596) (lf 9076689904751377694788) (lf 86321931657349)) (node (lf 12685107357) (lf 9371783751342576058408) (lf 12685107357) (lf 12685107357)) (node (lf 65426781003847) (lf 882794047046451212) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284664) (lf 7231790286609372577804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107389981) (lf 8043483061248158040088) (lf 9224480037820018114642) (lf 6107389981)) (node (lf 117111747322053) (lf 7600959377255090946100) (lf 117111747322053) (lf 117111747322053)) (node (lf 104576584825608357357961290) (lf 891801246972297238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 7748299121773691174926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001325701) (lf 3326251) (lf 7453376399873705295892) (lf 92919001325701)) (node (lf 12617908397) (lf 9150395794262824747036) (lf 12617908397) (lf 12617908397)) (node (lf 100344827939109294114897932) (lf 8855401027962940342330) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925349) (lf 141303619682408) (lf 1925349) (lf 1925349))) (node (node (lf 96217938927759) (lf 3473761) (lf 1125982378402840598) (lf 96217938927759)) (node (lf 16577454263) (lf 7527109338470707314718) (lf 16577454263) (lf 16577454263)) (node (lf 120410819158163) (lf 9298140915524447191126) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675405039931916340) (lf 74774038855688) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 17044108140551) (lf 7379400270195359711248) (lf 1126007667170279492) (lf 17044108140551)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 122609976631447) (lf 725162012908371982) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857179) (lf 9002686724887965515788) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 990879889489035404) (lf 7379508360984463310872) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5302198343) (lf 9150539922645040398388) (lf 5302198343) (lf 5302198343)) (node (lf 6241869901) (lf 141300800766002) (lf 6241869901) (lf 6241869901)) (node (lf 3358983) (lf 78072573739022) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 909805197034340366) (lf 1204363)) (node (lf 8191210140627843072142) (lf 9371864807339775852568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 9371846809433940754486) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1826911) (lf 141300398358596) (lf 1826911) (lf 1826911))) (node (node (lf 42334217707533) (lf 3522881) (lf 1107966880113295380) (lf 42334217707533)) (node (lf 7583703081) (lf 7896125283639350624284) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 8043708267617806041160) (lf 14027448523) (lf 14027448523)) (node (lf 13282196226605859799080) (lf 7231754255613330292744) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 114908697059469) (lf 3252619) (lf 1107994367903711282) (lf 114908697059469)) (node (lf 12416524441) (lf 9150503881753393463326) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400518164) (lf 17247862817) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 909801898499457032) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 7379508356586416799760) (lf 1098987168515063878) (lf 100615985488019)) (node (lf 1564861) (lf 8043744281021662281772) (lf 1564861) (lf 1564861)) (node (lf 8120901717) (lf 1098966829294845966) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245789) (lf 7748524300655548481548) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000343173) (lf 3293467) (lf 9076897040647423164430) (lf 10000343173)) (node (lf 12282355881) (lf 7822131141761518780444) (lf 12282355881) (lf 12282355881)) (node (lf 1486237360290627659) (lf 7527172404258653405242) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114587351) (lf 108862456561734) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 3195211) (lf 7305793441184017317910) (lf 95118293049477)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 9371900864724097204300) (lf 5436465225) (lf 5436465225)) (node (lf 17114456239) (lf 639585920856735752) (lf 17114456239) (lf 17114456239))) (node (node (lf 46732801155093) (lf 3391869) (lf 137447141605426) (lf 46732801155093)) (node (lf 16778756283) (lf 9298239963929923944478) (lf 16778756283) (lf 16778756283)) (node (lf 9003002018649834406084) (lf 141296371826696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 9076897037348888281096) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462613) (lf 9371846788543219826704) (lf 1126010965705195594) (lf 101715094462613)) (node (lf 1614019) (lf 7600878312461798129716) (lf 1614019) (lf 1614019)) (node (lf 6241869907) (lf 81371108483092) (lf 6241869907) (lf 6241869907)) (node (lf 17114783967) (lf 76973062553612) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 40133852209159) (lf 3260709) (lf 81370840186900) (lf 40133852209159)) (node (lf 19998818348) (lf 7600833263271384809500) (lf 19998818348) (lf 19998818348)) (node (lf 44535388921925) (lf 9371864826031473524794) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105567) (lf 1157560357721391178) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 3391829) (lf 909809595080851478) (lf 43433863553039)) (node (lf 1098981675520925844) (lf 7600869293167915466782) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16174948553) (lf 9298140911126400680014) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 7231799291609604079624) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 1144021519950659638) (lf 909834884116725828) (lf 117108257235077)) (node (lf 16980091061) (lf 9371864816135868874792) (lf 16980091061) (lf 16980091061)) (node (lf 103367511432038939215151174) (lf 909815644810723340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056315) (lf 666609717644263436) (lf 2056315) (lf 2056315))) (node (node (lf 155037179789340) (lf 8043492068447412797464) (lf 1108019656671527016) (lf 155037179789340)) (node (lf 117111478853765) (lf 8855355988668131672116) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245066955) (lf 88520753217558) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 675618012786769934) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187435657) (lf 3162419) (lf 9002902902068126203924) (lf 110511187435657)) (node (lf 103365905588364) (lf 7379517370382741323804) (lf 103365905588364) (lf 103365905588364)) (node (lf 112713566560397) (lf 8855419042361449857082) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990851) (lf 134148204101665) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697611) (lf 3211625) (lf 9076897045045469675542) (lf 113811198697611)) (node (lf 3825655861) (lf 8043618172535514284062) (lf 3825655861) (lf 3825655861)) (node (lf 8043744303020015894674) (lf 9298276023513268551766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576181) (lf 7305793433487435923464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830433718279) (lf 6346391609265000529936) (lf 9224471022924181962820) (lf 47830433718279)) (node (lf 12819325103) (lf 7527109346167288709164) (lf 12819325103) (lf 12819325103)) (node (lf 135804653068487) (lf 882794047180668942) (lf 135804653068487) (lf 135804653068487)) (node (lf 138004481663163) (lf 909804095509250060) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1302559) (lf 9297969744653746339864) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 8855419039062914973748) (lf 4899528711) (lf 4899528711)) (node (lf 8389369941) (lf 10805379122) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 7305793436785970806798) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 9224281842053018107918) (lf 1089541)) (node (lf 270361) (lf 9150666008041444212760) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 8043708257722201391158) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376087583) (lf 1098986072023400516) (lf 6376087583) (lf 6376087583))) (node (node (lf 9887797121270329483268) (lf 3227973) (lf 1125981278891245588) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 9371864809538799108124) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 9371909869724328706120) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930637) (lf 630578721601978376) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6493974569610265067656) (lf 3424633) (lf 111057922768946) (lf 6493974569610265067656)) (node (lf 499771) (lf 9150512888952648220702) (lf 499771) (lf 499771)) (node (lf 134705007206611) (lf 725156514947497992) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 9224281838754483224584) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003801809042) (lf 7379517363785671557136) (lf 9224471024023693590598) (lf 819742003801809042)) (node (lf 2105535) (lf 8855419034664868462636) (lf 2105535) (lf 2105535)) (node (lf 8120901657) (lf 1125988427059118094) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 9076689873965052117004) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 7305586274501646270484) (lf 13221666949)) (node (lf 1491118) (lf 9150296715071022415900) (lf 1491118) (lf 1491118)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114587295) (lf 1157559257941311558) (lf 17114587295) (lf 17114587295))) (node (node (lf 6346382602072256233604) (lf 3342667) (lf 882787997585014806) (lf 6346382602072256233604)) (node (lf 7852171315) (lf 7895981169550786134046) (lf 7852171315) (lf 7852171315)) (node (lf 7583965261) (lf 9371927886321861476428) (lf 7583965261) (lf 7583965261)) (node (lf 139654084542638) (lf 9224011622776840503304) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10182981059645284720644) (lf 3506557) (lf 1108019656671526962) (lf 10182981059645284720644)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 9003002017000365523092) (lf 1125988426656464904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371592886) (lf 7305550241306580729868) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 119307280490633) (lf 8043744265628499492880) (lf 115455969525842) (lf 119307280490633)) (node (lf 1613893) (lf 7379535397975390371892) (lf 1613893) (lf 1613893)) (node (lf 67626341195859) (lf 1157559254585868308) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056895) (lf 1098955282677858316) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40134926016521) (lf 3424553) (lf 1125981278890770452) (lf 40134926016521)) (node (lf 401453) (lf 9297933718055750565916) (lf 401453) (lf 401453)) (node (lf 42336231399437) (lf 9150512904345811009594) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105565) (lf 115459526328402) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3408215) (lf 9224281846451064619030) (lf 43433863667727)) (node (lf 65425170161715) (lf 9297969747952281223198) (lf 65425170161715) (lf 65425170161715)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 675614717875765256) (lf 16846315731) (lf 16846315731))) (node (node (lf 117110136283269) (lf 1144052856904466556) (lf 945863680867319876) (lf 117110136283269)) (node (lf 9298010295745849426076) (lf 9372080988917983051816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 119311441748167) (lf 141296640262156) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 9224038646573628030988) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6241361941) (lf 7379454317788934766616) (lf 6241361941) (lf 6241361941)) (node (lf 125908377182341) (lf 7896134304032744914996) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224371956933029675210) (lf 1098966829831716886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 675618016410648590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803498022609028) (lf 3309875) (lf 909808495569223700) (lf 900803498022609028)) (node (lf 1360121175547961358) (lf 7600896313666168111132) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 990906280989769924) (lf 9150666026733141884986) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974953) (lf 137449758998636) (lf 974953) (lf 974953))) (node (node (lf 927837190414786698) (lf 3342701) (lf 909834881834975282) (lf 927837190414786698)) (node (lf 3825639449) (lf 9371783745845017919518) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 9372026973210245202010) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 882780301003620360) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47832447049751) (lf 7895918111459421437968) (lf 909835983628353606) (lf 47832447049751)) (node (lf 17114325175) (lf 9150422824656682041388) (lf 17114325175) (lf 17114325175)) (node (lf 9076798002144061571270) (lf 891790800202547214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034554964132026) (lf 1098955282677383180) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4228112399) (lf 7527109335172172431384) (lf 4228112399) (lf 4228112399)) (node (lf 5839052807) (lf 9372026952319524274228) (lf 5839052807) (lf 5839052807)) (node (lf 8389369885) (lf 134148203626529) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 882783599538503694) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 9076743918260092289038) (lf 4630585349)) (node (lf 1319065) (lf 6198817663272125448220) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 8855401025763917086774) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523604047) (lf 1157562556342026308) (lf 8523604047) (lf 8523604047))) (node (node (lf 112709673787531) (lf 3211591) (lf 891795194289471510) (lf 112709673787531)) (node (lf 11879653521) (lf 9150566931048665137180) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 9150666034429723279432) (lf 13893197967) (lf 13893197967)) (node (lf 1639378441600868396) (lf 9224002615577585745928) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 115455700910130) (lf 7674638256168252833928)) (node (lf 483379) (lf 8043744273325080887326) (lf 483379) (lf 483379)) (node (lf 134704470319253) (lf 725162012505718792) (lf 134704470319253) (lf 134704470319253)) (node (lf 8523800631) (lf 9076743914961557405704) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386419851410) (lf 8043618164838932889616) (lf 9002956974950468698186) (lf 963870386419851410)) (node (lf 2105533) (lf 9372026947921477763116) (lf 2105533) (lf 2105533)) (node (lf 14564384921) (lf 141297176690708) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893577470046) (lf 909804097791148044) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 675621315213967380) (lf 1543626759)) (node (lf 7046766601) (lf 6862945485923151052828) (lf 7046766601) (lf 7046766601)) (node (lf 129206375243915) (lf 9371846811632964010042) (lf 129206375243915) (lf 129206375243915)) (node (lf 761945) (lf 1157562556476244038) (lf 761945) (lf 761945))) (node (node (lf 7527046286980775231620) (lf 3359055) (lf 7453376400973216923670) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 9297933719155262193694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965201) (lf 9298276018015710412876) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695729) (lf 7305577260705321746440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 3408255) (lf 7748524331441874059332) (lf 117108257235091)) (node (lf 4094009373) (lf 9371765736944066543656) (lf 4094009373) (lf 4094009373)) (node (lf 48934106587159) (lf 725160913262510092) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 9002650696090946486284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822190145161576584) (lf 6346382606463792283672) (lf 1098993765584830546) (lf 7969822190145161576584)) (node (lf 1459212463857270853) (lf 8043618184630142189620) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 67626072694859) (lf 88520752775190) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 666610813532012558) (lf 2105599) (lf 2105599)))) (node (node (node (lf 79791760605869319544422404) (lf 3195179) (lf 882786897804951572) (lf 79791760605869319544422404)) (node (lf 892973) (lf 6862999529118679597084) (lf 892973) (lf 892973)) (node (lf 59928551661581) (lf 8855392020763685584954) (lf 59928551661581) (lf 59928551661581)) (node (lf 1777825) (lf 1157560358258262098) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105864873598982) (lf 3318163) (lf 9076743922658138800150) (lf 9961593105864873598982)) (node (lf 11437512784544570728470) (lf 8043600158137004769310) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 185823505580115) (lf 9298276022413756923988) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867061) (lf 891787497708077064) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230218758660702340) (lf 5829873768000938803216) (lf 9224317900536851087428) (lf 7822230218758660702340)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 119311441649815) (lf 1107974028415385612) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140467) (lf 7453160222693544607756) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 9298086853637220974644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126020867820241098) (lf 1157562553255018518) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3449251) (lf 891790796242960398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597722763) (lf 3424567) (lf 9224281845351552991252) (lf 9597722763)) (node (lf 1433743) (lf 8855274910680699322396) (lf 1433743) (lf 1433743)) (node (lf 1695823) (lf 9372062984415078187066) (lf 1695823) (lf 1695823)) (node (lf 7584161865) (lf 1126034058066739316) (lf 7584161865) (lf 7584161865))) (node (node (lf 9346855575561) (lf 3441009) (lf 1098986069003108402) (lf 9346855575561)) (node (lf 8120639513) (lf 8043681222930297585694) (lf 8120639513) (lf 8120639513)) (node (lf 46734814781461) (lf 9298276037806919712880) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 7453376393276635529224) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238889312262) (lf 6641584550441164013584) (lf 945864780378947654) (lf 10256777044238889312262)) (node (lf 516157) (lf 9150485875051465343020) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 945844441963970574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 7453367388276404027404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882882575) (lf 8855274908481676066840) (lf 52228882882575) (lf 52228882882575)) (node (lf 113263121064130) (lf 7600896327959819272246) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853149) (lf 137449758998578) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7453376396575170412558) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 17314136068) (lf 3490065) (lf 9076689875064563744782) (lf 17314136068)) (node (lf 999887088878010510) (lf 9298059816646293913624) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832738461) (lf 909834887673495620) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740152582149) (lf 3440961) (lf 9224317874148572020756) (lf 24740152582149)) (node (lf 3288702993) (lf 8855337961075482624028) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 9150503904843137646664) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528037642281) (lf 5460866824533992112136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 108858631045170) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 7896125284738862252062) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400632900) (lf 88520619204628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9150688575524852891828) (lf 9076689871766028861448) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100615985504407) (lf 8043555114444149587984) (lf 108858899759174) (lf 100615985504407)) (node (lf 466993) (lf 9371864818334892130348) (lf 466993) (lf 466993)) (node (lf 8120901719) (lf 141296774479886) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 9076680866765797359628) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630683653) (lf 3195163) (lf 1125977980356329486) (lf 4630683653)) (node (lf 160531650772996) (lf 7379409283991684235292) (lf 160531650772996) (lf 160531650772996)) (node (lf 972891882211803272) (lf 9298276005921082507318) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114587355) (lf 108862456528966) (lf 17114587355) (lf 17114587355))) (node (node (lf 112709673787525) (lf 3490121) (lf 1098960780235522070) (lf 112709673787525)) (node (lf 168228903354419) (lf 9372080982320913285148) (lf 168228903354419) (lf 168228903354419)) (node (lf 8191291231262545068174) (lf 8043708269816829296716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114685647) (lf 7305550239107557474312) (lf 17114685647) (lf 17114685647))) (node (node (lf 1220629) (lf 3309947) (lf 7248609330) (lf 1220629)) (node (lf 137451705696443) (lf 9298140884738121613342) (lf 137451705696443) (lf 137451705696443)) (node (lf 121510330671253) (lf 1157533965012746248) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672183) (lf 1125974681821446152) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210760) (lf 7896107262643771342864) (lf 1126010965705162826) (lf 84628054252200188107210760)) (node (lf 2105521) (lf 8043618181331607306286) (lf 2105521) (lf 2105521)) (node (lf 14564270233) (lf 945844442366623764) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 9002956940865608237068) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 891794094777843732) (lf 13745036271623)) (node (lf 3959808045) (lf 6862963500321660567580) (lf 3959808045) (lf 3959808045)) (node (lf 8634058123378647646346) (lf 8855355991966666555450) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1827037) (lf 141300801044554) (lf 1827037) (lf 1827037))) (node (node (lf 43431850270727) (lf 3277139) (lf 9076689879462610255894) (lf 43431850270727)) (node (lf 1098981675520925844) (lf 9297942726354516951070) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027432137) (lf 9298113889528636407886) (lf 14027432137) (lf 14027432137)) (node (lf 16174948529) (lf 9002677715489687502856) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516339658901) (lf 878304192388087836) (lf 9224263857341322543172) (lf 99516339658901)) (node (lf 16980091067) (lf 9371846801737359360040) (lf 16980091067) (lf 16980091067)) (node (lf 47834326425623) (lf 1157532865769537548) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 7305577262904345001996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389983) (lf 6641539518842936737816) (lf 134148204101736) (lf 6107389983)) (node (lf 125907840344261) (lf 8043681235024925491252) (lf 125907840344261) (lf 125907840344261)) (node (lf 121510733439179) (lf 1157533965952270358) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 666610817155891214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370117) (lf 3457327) (lf 7748524305053594992660) (lf 110511187370117)) (node (lf 11812577420) (lf 9297969746852769595420) (lf 11812577420) (lf 11812577420)) (node (lf 114912724082885) (lf 9150548933142830039098) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990885) (lf 135250735710312) (lf 1990885) (lf 1990885))) (node (node (lf 113810124972175) (lf 3490145) (lf 1098960780235997206) (lf 113810124972175)) (node (lf 16577388695) (lf 7600896314765679738910) (lf 16577388695) (lf 16577388695)) (node (lf 120410953375891) (lf 9371927891819419615318) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407238955171892) (lf 1098953083654127624) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 30238650343447) (lf 7822122127965194256400) (lf 1107993268392394820) (lf 30238650343447)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 135804116164807) (lf 1157507577135939598) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578857147) (lf 9224047653772882788364) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 990895282853224596) (lf 7822230218754297856024) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 43435608825863) (lf 9298113875234985246772) (lf 43435608825863) (lf 43435608825863)) (node (lf 8389369947) (lf 115459526115378) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 1098956382189010958) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 3293461) (lf 909805197302775822) (lf 1597579)) (node (lf 1318945) (lf 8043744270026546003992) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877768) (lf 7822338321638029361206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376087639) (lf 107759387836449) (lf 6376087639) (lf 6376087639))) (node (node (lf 24740957888517) (lf 3547567) (lf 1125981278891212820) (lf 24740957888517)) (node (lf 7583703057) (lf 8043699236229295472668) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 8855365006862502707272) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056427) (lf 7305541231908302716936) (lf 2056427) (lf 2056427))) (node (node (lf 114908697059465) (lf 3277175) (lf 1126008766681628722) (lf 114908697059465)) (node (lf 16711622825) (lf 9298077834343338311710) (lf 16711622825) (lf 16711622825)) (node (lf 119311307530437) (lf 141303619682337) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 909801898767892488) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171532435) (lf 7600869285471334072336) (lf 1107994367904022598) (lf 118208171532435)) (node (lf 1564857) (lf 8855401020266358947884) (lf 1564857) (lf 1564857)) (node (lf 5973385241) (lf 1157559254183215118) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 891789699013197836) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221568645) (lf 3326235) (lf 9224480000436622770190) (lf 13221568645)) (node (lf 12215238824) (lf 7895918118056491204636) (lf 12215238824) (lf 12215238824)) (node (lf 181424653697099) (lf 7600959380553625829434) (lf 181424653697099) (lf 181424653697099)) (node (lf 14967038111) (lf 108860309078086) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 3244363) (lf 7453367393773962166294) (lf 112710479093893)) (node (lf 3825639475) (lf 7527046288075924013086) (lf 3825639475) (lf 3825639475)) (node (lf 7583965263) (lf 8855419052257054507084) (lf 7583965263) (lf 7583965263)) (node (lf 139654084772046) (lf 639585921125171208) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 46732801187861) (lf 3416479) (lf 134148204101682) (lf 46732801187861)) (node (lf 16778772667) (lf 9372026940224896368670) (lf 16778772667) (lf 16778772667)) (node (lf 8117540287063797563540) (lf 88519813726216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050661371822294) (lf 9224479997138087886856) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 119307280507029) (lf 9150503874056812068880) (lf 9076897073632771997770) (lf 119307280507029)) (node (lf 1630403) (lf 7896026217641687826484) (lf 1630403) (lf 1630403)) (node (lf 6241869899) (lf 88520619032596) (lf 6241869899) (lf 6241869899)) (node (lf 17114783935) (lf 1098955282677825548) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13745036271621) (lf 3309861) (lf 81371108622356) (lf 13745036271621)) (node (lf 19998916652) (lf 7822194192156302082076) (lf 19998916652) (lf 19998916652)) (node (lf 59928820162635) (lf 7822347331036307374138) (lf 59928820162635) (lf 59928820162635)) (node (lf 1826977) (lf 1157562556744679498) (lf 1826977) (lf 1826977))) (node (node (lf 25840603750407) (lf 3424597) (lf 909809595349286934) (lf 25840603750407)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 9371927887421373104206) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 7305586267904576503816) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136316053) (lf 981891933633462330) (lf 9002920942854914785348) (lf 117110136316053)) (node (lf 12684992669) (lf 9298140890235679752232) (lf 12684992669) (lf 12684992669)) (node (lf 103366625961301253300994070) (lf 945844441829752844) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979483) (lf 666609717912698892) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 155037179789342) (lf 9150296712871999160344) (lf 1126034055449444456) (lf 155037179789342)) (node (lf 125907571875973) (lf 9298077846437966217268) (lf 125907571875973) (lf 125907571875973)) (node (lf 138003676356819) (lf 141297311350806) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 7231799294908138962958) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261177481) (lf 3195187) (lf 9076689878363098628116) (lf 110512261177481)) (node (lf 1433647) (lf 8043600157037493141532) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 133056612303042) (lf 141303619682412) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 113811198828687) (lf 3178861) (lf 9224470997635414523926) (lf 113811198828687)) (node (lf 3825655833) (lf 8855274911780210950174) (lf 3825655833) (lf 3825655833)) (node (lf 8929188018558074372242) (lf 9372081014206750490710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 7453367386077380771848) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47832447000599) (lf 6862900443329807499280) (lf 9224480030123436720196) (lf 47832447000599)) (node (lf 17114325179) (lf 7896044227642150830124) (lf 17114325179) (lf 17114325179)) (node (lf 122609976533143) (lf 1157532865903755278) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134042) (lf 945832893065084940) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 2080563215) (lf 7379517368183718068248) (lf 2080563215) (lf 2080563215)) (node (lf 5839118407) (lf 9150566944242804670516) (lf 5839118407) (lf 5839118407)) (node (lf 6241820701) (lf 17247830066) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7453367389375915655182) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 872488965) (lf 3293463) (lf 945833994053369870) (lf 872488965)) (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 9371873831031705026614) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376054863) (lf 1107993271278157892) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887797121271134789636) (lf 3260741) (lf 9076897043945958047764) (lf 9887797121271134789636)) (node (lf 16174686383) (lf 8043708243428550230044) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 9150566955237920948296) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 630578721870413832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 1098989367538040882) (lf 7674566190327676371080)) (node (lf 8254890043) (lf 9298086841542593069086) (lf 8254890043) (lf 8254890043)) (node (lf 121510330785941) (lf 725157614459142152) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 945830695518486536) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191877664914) (lf 9371765723749927010320) (lf 9224480031222948347974) (lf 963857191877664914)) (node (lf 1548473) (lf 9298140892434703007788) (lf 1548473) (lf 1548473)) (node (lf 14564384981) (lf 1157562552718147598) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 9224263826554996965388) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 7453160227091591118868) (lf 1006706695)) (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 8855337977568157040698) (lf 113813212455051) (lf 113813212455051)) (node (lf 778333) (lf 1107994370789785670) (lf 778333) (lf 778333))) (node (node (lf 7526974222789667537028) (lf 3391821) (lf 9002893895968383074326) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 8043555122140730982430) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 9150666036628746534988) (lf 5436448785) (lf 5436448785)) (node (lf 139653681889454) (lf 5534689829625983565832) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 10182981059645553156100) (lf 3539325) (lf 1126034055449444402) (lf 10182981059645553156100)) (node (lf 8389107771) (lf 6862963506918730334248) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834291348) (lf 1157562552315494408) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050111280234678) (lf 7748272099076415275020) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 6789122479188201341064) (lf 9372026932528314974224) (lf 1098993765584797778) (lf 6789122479188201341064)) (node (lf 46734412161093) (lf 7600896326860307644468) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087635) (lf 1107974028952256532) (lf 6376087635) (lf 6376087635)) (node (lf 1056893) (lf 1107962482066817036) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 7305793440084505690132) (lf 40134926082057)) (node (lf 3288702989) (lf 9371720694350722990108) (lf 3288702989) (lf 3288702989)) (node (lf 59929625469003) (lf 9298086856935755857978) (lf 59929625469003) (lf 59929625469003)) (node (lf 1810593) (lf 141301337915474) (lf 1810593) (lf 1810593))) (node (node (lf 9961448981879765196806) (lf 3424599) (lf 945838392099880982) (lf 9961448981879765196806)) (node (lf 65424633258007) (lf 6863008537417445982238) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033618231379) (lf 9298140914424935563348) (lf 50033618231379) (lf 50033618231379)) (node (lf 1126035163149394130) (lf 9076473698983914684424) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 6641530511650192507012) (lf 6346364587667236257808) (lf 945863681135755332) (lf 6641530511650192507012)) (node (lf 4228341815) (lf 8855220876281263800364) (lf 4228341815) (lf 4228341815)) (node (lf 135804250415315) (lf 141296640294924) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104186) (lf 675616913275142156) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 6241361933) (lf 6641602569237720039448) (lf 6241361933) (lf 6241361933)) (node (lf 8412670172896167502018) (lf 8043708256622689763380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 999920078253867210) (lf 1157559254720086038) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326211) (lf 675618016679084046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294115631236) (lf 3326259) (lf 909808495837659156) (lf 900812294115631236)) (node (lf 1450159) (lf 7822257242551085383708) (lf 1450159) (lf 1450159)) (node (lf 8117504253868195217548) (lf 9298239979323086733370) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 860231) (lf 141304022384748) (lf 860231) (lf 860231))) (node (node (lf 927837191354318991) (lf 3285391) (lf 945863679390810162) (lf 927837191354318991)) (node (lf 8120639541) (lf 7527172388865490616350) (lf 8120639541) (lf 8120639541)) (node (lf 48933972369477) (lf 9298276025712291807322) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641074869) (lf 9002893888271801679880) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832446984199) (lf 8043492064049366286352) (lf 9002920943954426413126) (lf 47832446984199)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 8191327264458147414166) (lf 1157533965415399438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 1107962482066341900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6375596047) (lf 7822257240352062128152) (lf 6375596047) (lf 6375596047)) (node (lf 12027664488512367419398) (lf 9298276004821570879540) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14832853205) (lf 134151224066098) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 9002893891570336563214) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1409392645) (lf 3473689) (lf 9224317870850037137422) (lf 1409392645)) (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 9150548930943806783542) (lf 119310502109321) (lf 119310502109321)) (node (lf 6375989279) (lf 909835987185123398) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049483) (lf 3342663) (lf 909809593067388950) (lf 95118293049483)) (node (lf 16174686377) (lf 9298140883638609985564) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 9372026963314640552008) (lf 14966972615) (lf 14966972615)) (node (lf 1639371844329504812) (lf 5460875831733246869512) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10134659219) (lf 3187075) (lf 115455969345586) (lf 10134659219)) (node (lf 8254873651) (lf 9150548917749667250206) (lf 8254873651) (lf 8254873651)) (node (lf 134704738771141) (lf 88519813251080) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 9224317867551502254088) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 8855274904083629555728) (lf 9076743951245441122378) (lf 1253401)) (node (lf 1515697) (lf 9298276000423524368428) (lf 1515697) (lf 1515697)) (node (lf 14564368585) (lf 882794047583322132) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 9076707888363561631756) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 9002686729286012026900) (lf 4764852231)) (node (lf 10920940896786848227336) (lf 7379454319987958022172) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 120410416439435) (lf 7600977394952135344186) (lf 120410416439435) (lf 120410416439435)) (node (lf 761937) (lf 1157540566511796298) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582788) (lf 3457359) (lf 7748524306153106620438) (lf 7527046286980976582788)) (node (lf 134702591025301) (lf 9371720695450234617886) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448525) (lf 9372062994310682837068) (lf 14027448525) (lf 14027448525)) (node (lf 62129454063665) (lf 7453151213295266594824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 3473791) (lf 891820485338775620) (lf 99516339626131)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 65426915254343) (lf 725162012774154252) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 9224011624975863758860) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7969822190145161560200) (lf 6641530511643681980440) (lf 1108000964973789266) (lf 7969822190145161560200)) (node (lf 1459208065542299652) (lf 8855274923874838855732) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6107586635) (lf 141297310908438) (lf 6107586635) (lf 6107586635)) (node (lf 2105597) (lf 7231790287708884205582) (lf 2105597) (lf 2105597)))) (node (node (node (lf 84122371432581) (lf 3244331) (lf 882786898073387028) (lf 84122371432581)) (node (lf 7315234829) (lf 7379508363183486566428) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 9150539925943575281722) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105553) (lf 1157562557281550418) (lf 2105553) (lf 2105553))) (node (node (lf 87420906365067) (lf 3375457) (lf 9224317875248083648534) (lf 87420906365067)) (node (lf 12416639127) (lf 9297978755151535980574) (lf 12416639127) (lf 12416639127)) (node (lf 185823505596499) (lf 9372081013107238862932) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528305913909) (lf 909801896485994504) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230220957683957892) (lf 6346382602065745772560) (lf 107759388131396) (lf 7822230220957683957892)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 135804250415255) (lf 1125988426924900364) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140459) (lf 7748308127873434304524) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 121508719730837) (lf 9371720692151699734552) (lf 121508719730837) (lf 121508719730837)) (node (lf 8412670172895966150788) (lf 7896161325630509187124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1126021967331868874) (lf 107762944606258) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 909805195020877838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3522871) (lf 945837292588253204) (lf 13624254603)) (node (lf 3288719405) (lf 9150422815860589019164) (lf 3288719405) (lf 3288719405)) (node (lf 44535523139599) (lf 9372080998813587701818) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584161833) (lf 1157562559563251828) (lf 7584161833) (lf 7584161833))) (node (node (lf 44533509398537) (lf 3457393) (lf 1107993268392067122) (lf 44533509398537)) (node (lf 12416639157) (lf 8855337962174994251806) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158293) (lf 9372063014101892137072) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 7748524298456525225992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044239291965446) (lf 7379454313390888255504) (lf 945864780647383110) (lf 10256777044239291965446)) (node (lf 516153) (lf 7896125292435443646508) (lf 516153) (lf 516153)) (node (lf 9076798001593970114710) (lf 1157540562485264398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084797) (lf 7748515293456293724172) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52231030431767) (lf 9150422813661565763608) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661167575234) (lf 8043618185729653817398) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832804045) (lf 141304022384690) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 7748524301755060109326) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1138821) (lf 3522833) (lf 9224263827654508593166) (lf 1138821)) (node (lf 999903581619609750) (lf 9371846792941266337816) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729259986953) (lf 8043681236124437119030) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980353181) (lf 945863684692525124) (lf 16980353181) (lf 16980353181))) (node (node (lf 24740957921293) (lf 3473729) (lf 81371109064724) (lf 24740957921293)) (node (lf 7583703085) (lf 9371846795140289593372) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 9298077857433082495048) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129453998121) (lf 5534653800828964536328) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 108858899480626) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 8043699237328807100446) (lf 12416622745) (lf 12416622745)) (node (lf 102762089264516544363790356) (lf 141301337702433) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 9224263824355973709832) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171548823) (lf 9371720687753653223440) (lf 1098987168515031110) (lf 118208171548823)) (node (lf 401441) (lf 8043735273822407524396) (lf 401441) (lf 401441)) (node (lf 5973401625) (lf 88520216379406) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 9224254819355742208012) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 565253) (lf 3244315) (lf 1107963581578444814) (lf 565253)) (node (lf 160532187643908) (lf 7526983236581629083676) (lf 160532187643908) (lf 160532187643908)) (node (lf 1663051) (lf 9372062982216054931510) (lf 1663051) (lf 1663051)) (node (lf 14967070879) (lf 141300532576326) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 3539273) (lf 1107967979624480790) (lf 112710479126669)) (node (lf 168229171789875) (lf 7379454321087469649950) (lf 168229171789875) (lf 168229171789875)) (node (lf 1712209) (lf 7896161338824648720460) (lf 1712209) (lf 1712209)) (node (lf 17114685615) (lf 7453124191697502322696) (lf 17114685615) (lf 17114685615))) (node (node (lf 29139004497941) (lf 3342715) (lf 134148204068914) (lf 29139004497941)) (node (lf 137451705696443) (lf 9371927861033094037534) (lf 137451705696443) (lf 137451705696443)) (node (lf 134705007206549) (lf 945844441561317384) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775308983) (lf 1098953083654602760) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107194376) (lf 8043681215233716191248) (lf 1098989367538319434) (lf 84628054252200188107194376)) (node (lf 2105505) (lf 8855274920576303972398) (lf 2105505) (lf 2105505)) (node (lf 16711884953) (lf 88520618999828) (lf 16711884953) (lf 16711884953)) (node (lf 17114816735) (lf 9076743917160580661260) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 909808493555761172) (lf 22541129293831)) (node (lf 163831125229612) (lf 7379472334386467536924) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058124478159274122) (lf 9150503897146556252218) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1827033) (lf 1098989367538040865) (lf 1827033) (lf 1827033))) (node (node (lf 25840603766799) (lf 3293523) (lf 9224263832052555104278) (lf 25840603766799)) (node (lf 134152768102548) (lf 6862999530218191224862) (lf 134152768102548) (lf 134152768102548)) (node (lf 16174948557) (lf 8855419053356566134862) (lf 16174948557) (lf 16174948557)) (node (lf 140753663295664) (lf 9224038644374604775432) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 117108525703317) (lf 981891931620196380) (lf 7748542345840383574084) (lf 117108525703317)) (node (lf 12685058221) (lf 9150503887250951602216) (lf 12685058221) (lf 12685058221)) (node (lf 65426781003799) (lf 891801246301208588) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315055288) (lf 7453151215494289850380) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 155035032076316) (lf 6862900447727854010392) (lf 135247849947240) (lf 155035032076316)) (node (lf 112713432342661) (lf 8855337974269622157364) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003542139091) (lf 909815645481811990) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 666610817424326670) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261111941) (lf 3506479) (lf 891794097059708948) (lf 110512261111941)) (node (lf 103365905588364) (lf 9371756723147742019612) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 9298122885732774887482) (lf 114912724082829) (lf 114912724082829)) (node (lf 1876163) (lf 141303753916520) (lf 1876163) (lf 1876163))) (node (node (lf 113811198713999) (lf 3514795) (lf 1107967979624955926) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 7822257243650597011486) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 133605092909203) (lf 9150666042126304673878) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 1107960283043086344) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 1126007667170312260) (lf 47830836387863)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 118211661586583) (lf 88520215904270) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791643) (lf 882782497342373900) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 990895282853224588) (lf 8043591147639215128600) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5839069255) (lf 8855401024664405458996) (lf 5839069255) (lf 5839069255)) (node (lf 6241869853) (lf 141301337702450) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 1107963581577969678) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3326229) (lf 9002920913168100835342) (lf 1597587)) (node (lf 270367) (lf 9150566928849641881624) (lf 270367) (lf 270367)) (node (lf 99135754527527676485861384) (lf 7896125297933001785398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6376087631) (lf 107762944933956) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217805837) (lf 3178821) (lf 1098959680724369428) (lf 42334217805837)) (node (lf 11879702701) (lf 8855355975473992138780) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 9150539933640156676168) (lf 14027448519) (lf 14027448519)) (node (lf 1925323) (lf 7453115184498247565320) (lf 1925323) (lf 1925323))) (node (node (lf 97316510998665) (lf 3375481) (lf 945866977925742642) (lf 97316510998665)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 119311307530389) (lf 141303753916449) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827109511255) (lf 9002920909869565952008) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145171) (lf 7822230214356251344912) (lf 1126008766681940038) (lf 118209782145171)) (node (lf 1564849) (lf 9298122878036193493036) (lf 1564849) (lf 1564849)) (node (lf 8120901705) (lf 1107974028549603342) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975708) (lf 891789699281633292) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 675621311321653268) (lf 10000375941)) (node (lf 1425576) (lf 8043492070646436053020) (lf 1425576) (lf 1425576)) (node (lf 181425459003467) (lf 7822320309438543102010) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114587343) (lf 141300532609094) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835717) (lf 3260747) (lf 7748515298953851863062) (lf 112711552835717)) (node (lf 4094074931) (lf 7600833264370896437278) (lf 4094074931) (lf 4094074931)) (node (lf 5436465169) (lf 9150566957436944203852) (lf 5436465169) (lf 5436465169)) (node (lf 139654084772014) (lf 9002650693891923230728) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 10182836931263069331460) (lf 3441021) (lf 135247849947186) (lf 10182836931263069331460)) (node (lf 1548349) (lf 9298275992726942973982) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406036) (lf 141296371859464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050661371822262) (lf 639588116256112652) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 119307280507017) (lf 9371864802941729341456) (lf 9224471026222716846154) (lf 119307280507017)) (node (lf 1663171) (lf 8043600170231632674868) (lf 1663171) (lf 1663171)) (node (lf 8255152219) (lf 1098966829697499156) (lf 8255152219) (lf 8255152219)) (node (lf 9445881521099733975230) (lf 1107962482066784268) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 1098959680723894292) (lf 22541666230281)) (node (lf 19998916654) (lf 8043555121041219354652) (lf 19998916654) (lf 19998916654)) (node (lf 51132458688581) (lf 8043708259921224646714) (lf 51132458688581) (lf 51132458688581)) (node (lf 1810649) (lf 115459526295634) (lf 1810649) (lf 1810649))) (node (node (lf 43432789794823) (lf 3539285) (lf 9002920917566147346454) (lf 43432789794823)) (node (lf 31339772796951) (lf 8043591150937750011934) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 9298276019115222040654) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 7453160220494521352200) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108525670533) (lf 1080971125435793466) (lf 9076707919149887209540) (lf 117108525670533)) (node (lf 16980091053) (lf 9371927866530652176424) (lf 16980091053) (lf 16980091053)) (node (lf 103367511432038939215151126) (lf 1157540562351046668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 9002677717688710758412) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 9297870665461944008728) (lf 1126035154961088620) (lf 1286173)) (node (lf 125908377247941) (lf 9371864822732938641460) (lf 125908377247941) (lf 125908377247941)) (node (lf 138003676356811) (lf 88520753250326) (lf 138003676356811) (lf 138003676356811)) (node (lf 3285391) (lf 7305586271203111387150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261243017) (lf 3227955) (lf 9224263830953043476500) (lf 110512261243017)) (node (lf 3288719375) (lf 9371765730346996776988) (lf 3288719375) (lf 3288719375)) (node (lf 114912724033677) (lf 9298140900131284402234) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547845) (lf 141303753916524) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908618) (lf 3244397) (lf 9224480004834669281302) (lf 783713206245908618)) (node (lf 8120639543) (lf 9150422816960100646942) (lf 8120639543) (lf 8120639543)) (node (lf 8929206032956583854226) (lf 9150666044325327929434) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 7748515291257270468616) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650327047) (lf 7379409277394614468624) (lf 7748542346939895201862) (lf 30238650327047)) (node (lf 12819292335) (lf 8043618180232095678508) (lf 12819292335) (lf 12819292335)) (node (lf 135804653068439) (lf 891790796242821134) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034555501134010) (lf 76972793675788) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 4228112407) (lf 9371765728147973521432) (lf 4228112407) (lf 4228112407)) (node (lf 47834057990151) (lf 9298140896832749518900) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389369933) (lf 10805411890) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 7748515294555805351950) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1409359877) (lf 3375385) (lf 945833994321805326) (lf 1409359877)) (node (lf 1319071) (lf 9298275989428408090648) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 9150539923744552026166) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523604055) (lf 1157560357318737988) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720907) (lf 3293509) (lf 9224470996535902896148) (lf 86321394720907)) (node (lf 11879686313) (lf 8043735265026314502172) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 9298140907827865796680) (lf 14966972619) (lf 14966972619)) (node (lf 62129722466349) (lf 9002641686692668473352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 1107996566926999602) (lf 7674638256168252850316)) (node (lf 4228341811) (lf 8043735266125826129950) (lf 4228341811) (lf 4228341811)) (node (lf 134704470319301) (lf 725160912994074632) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 945830695786921992) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386017198226) (lf 7379535378184181071888) (lf 945866979402203210) (lf 963870386017198226)) (node (lf 1548465) (lf 9371927868729675431980) (lf 1548465) (lf 1548465)) (node (lf 14564384969) (lf 725162013311025172) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 7748542315054057996300) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 7748308132271480815636) (lf 1543577607)) (node (lf 3288670217) (lf 9371657643955939688476) (lf 3288670217) (lf 3288670217)) (node (lf 129207314784459) (lf 9150485882748046737466) (lf 129207314784459) (lf 129207314784459)) (node (lf 778329) (lf 1157560357452955718) (lf 778329) (lf 778329))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 9076680872263355498518) (lf 7527046280383705464964)) (node (lf 7852236853) (lf 8855211861385427648542) (lf 7852236853) (lf 7852236853)) (node (lf 7583965257) (lf 9298239989218691383372) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 666607514997129224) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 3359103) (lf 1126035154961088562) (lf 86321931657363)) (node (lf 4094074909) (lf 7379508369780556333096) (lf 4094074909) (lf 4094074909)) (node (lf 1761367) (lf 725157614727577612) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 639588119879991308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7969714099905612644488) (lf 9372080975723843518480) (lf 1108000964973756498) (lf 7969714099905612644488)) (node (lf 42336097181701) (lf 7822257255745224917044) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087627) (lf 1125988427461771284) (lf 6376087627) (lf 6376087627)) (node (lf 1056889) (lf 1125976880844734476) (lf 1056889) (lf 1056889)))) (node (node (node (lf 79790579942186610048679940) (lf 3522857) (lf 7453367392674450538516) (lf 79790579942186610048679940)) (node (lf 499757) (lf 6862972507520915324956) (lf 499757) (lf 499757)) (node (lf 59928551710733) (lf 9371873833230728282170) (lf 59928551710733) (lf 59928551710733)) (node (lf 1777873) (lf 1098993765584617505) (lf 1777873) (lf 1777873))) (node (node (lf 9961593097067841052678) (lf 3539287) (lf 945838392368316438) (lf 9961593097067841052678)) (node (lf 65425170161687) (lf 7379517371482252951582) (lf 65425170161687) (lf 65425170161687)) (node (lf 1522266157846528083) (lf 9371927890719907987540) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007157) (lf 9224047651573859532808) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 7379382255796850196496) (lf 9002956971651933814852) (lf 7822122132367603810436)) (node (lf 4228341807) (lf 9297942734051098345516) (lf 4228341807) (lf 4228341807)) (node (lf 119311441748119) (lf 1098966829160628236) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702428837122097210) (lf 7231799293808627335180) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736230924) (lf 6862963498122637312024) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7822338331541218279556) (lf 8855364995867386429492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1126021967399051474) (lf 1157560354231730198) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3350935) (lf 9076473702282449567758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652502148) (lf 3391797) (lf 9002920916466635718676) (lf 900812294652502148)) (node (lf 12819226767) (lf 7896044218846057807900) (lf 12819226767) (lf 12819226767)) (node (lf 990906280989769868) (lf 9372026955618059157562) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974919) (lf 1108019659557224564) (lf 974919) (lf 974919))) (node (node (lf 927837191354310794) (lf 3375473) (lf 107759119401010) (lf 927837191354310794)) (node (lf 3825541145) (lf 7600959365160463040542) (lf 3825541145) (lf 3825541145)) (node (lf 51132995625029) (lf 9372063002007264231514) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 9076680864566774104072) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856673923078) (lf 8855148803294062952464) (lf 9076707920249398837318) (lf 10256632915856673923078)) (node (lf 17114325167) (lf 9371783753541599313964) (lf 17114325167) (lf 17114325167)) (node (lf 9076798002144061571222) (lf 909815644944941070) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372076526007534436538) (lf 1125976880844259340) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6375858207) (lf 7896044216647034552344) (lf 6375858207) (lf 6375858207)) (node (lf 118211393167559) (lf 9372080995515052818484) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853197) (lf 135250735710258) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 9076680867865308987406) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 106501) (lf 3490073) (lf 78072574181390) (lf 106501)) (node (lf 3557138473) (lf 6420178592157042720796) (lf 3557138473) (lf 3557138473)) (node (lf 972891882211819716) (lf 9371909859828724056118) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523603999) (lf 1157536168196784198) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3375433) (lf 945838390623223830) (lf 112710479093899)) (node (lf 16174686353) (lf 9371927859933582409756) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 9298276015816687157320) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441399271468) (lf 5534662808028219293704) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14161191059) (lf 3219847) (lf 1098993765584617522) (lf 14161191059)) (node (lf 8254873651) (lf 9298122870339612098590) (lf 8254873651) (lf 8254873651)) (node (lf 119311307415701) (lf 882794046778015752) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 74774039298056) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 9150422809263519252496) (lf 111057923014730) (lf 13745439023113)) (node (lf 1515681) (lf 9372062976718496792620) (lf 1515681) (lf 1515681)) (node (lf 16711885013) (lf 891801246838079508) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 9224281840953506480140) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 9076473705580984451092) (lf 4764917767)) (node (lf 11879653513) (lf 8043537106642709839900) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226456770) (lf 7822338323837052616762) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 729169) (lf 111061479784522) (lf 729169) (lf 729169))) (node (node (lf 1171471) (lf 3162451) (lf 891795196571336726) (lf 1171471)) (node (lf 134702859460757) (lf 7379481342685233922078) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448521) (lf 9372081008709192351820) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132188794928) (lf 7748299118475156291592) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117108525670547) (lf 3506559) (lf 891820485607211076) (lf 117108525670547)) (node (lf 8389107741) (lf 8855274917277769089064) (lf 8389107741) (lf 8389107741)) (node (lf 52232641470535) (lf 1157507577001721868) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554777) (lf 5534689831825006821388) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959676957) (lf 6862891440528599253016) (lf 1126015363751706706) (lf 3959676957)) (node (lf 1459212463588810756) (lf 9150422829054728552500) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8255135827) (lf 882794047717539862) (lf 8255135827) (lf 8255135827)) (node (lf 2105593) (lf 7305577264003856629774) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92918464454789) (lf 3260715) (lf 9076680871163843870740) (lf 92918464454789)) (node (lf 7315234829) (lf 7822230220953321111580) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 9298113878533520130106) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1712289) (lf 17247862888) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387275) (lf 3408225) (lf 82470620692502) (lf 96216999387275)) (node (lf 16577405111) (lf 9371765731446508404766) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 8855419057754612645974) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 945830694041829384) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957885309060) (lf 6641530507245635469328) (lf 1098986069003403332) (lf 7822230220957885309060)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 122609976631495) (lf 1157562552583929868) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140443) (lf 675616916899020812) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 121508719730829) (lf 7379481339386699038744) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 8043735278220454035508) (lf 1630279) (lf 1630279)) (node (lf 1810525) (lf 108856349179937) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 945833992576712718) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3350935) (lf 945837292856688660) (lf 13624270987)) (node (lf 3288719401) (lf 9297996768450533867548) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 7896125307828606435400) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121032777) (lf 1126035157578367094) (lf 8121032777) (lf 8121032777))) (node (node (lf 82208726765350394861289480) (lf 3482023) (lf 1126007667169984562) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 9150485867354883948574) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610133) (lf 9372081028500401651824) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513108) (lf 891787499989942280) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 87421443301523) (lf 6862963493724590800912) (lf 9002956972751445442630) (lf 87421443301523)) (node (lf 516145) (lf 8043699245025388494892) (lf 516145) (lf 516145)) (node (lf 1777753) (lf 78072305164302) (lf 1777753) (lf 1777753)) (node (lf 68727732019293) (lf 882782499758440460) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431759) (lf 7822320290746845429784) (lf 52231030431759) (lf 52231030431759)) (node (lf 117661570228418) (lf 8855274924974350483510) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353237) (lf 891820489163980868) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 891790798524825614) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1204357) (lf 3178773) (lf 7748542316153569624078) (lf 1204357)) (node (lf 999903581619609742) (lf 9150503878454858579992) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298154428528259072156) (lf 107762944901188) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 42333143965709) (lf 3506497) (lf 1098959680724336660) (lf 42333143965709)) (node (lf 3288670225) (lf 7600977378459460927516) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 9371864833728054919240) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500509225) (lf 630578717978099720) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79724190736521) (lf 3342709) (lf 1098987168514752562) (lf 79724190736521)) (node (lf 16711622837) (lf 8855355976573503766558) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400632852) (lf 17247830049) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040562678857908) (lf 7748542312855034740744) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782161559) (lf 6862999522521609830416) (lf 1126008766681907270) (lf 118209782161559)) (node (lf 96718788214909369626001440) (lf 9371900847131911159852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 5973385289) (lf 141296774512654) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 7453376395475658784780) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9463472261) (lf 3277083) (lf 1125977980356362254) (lf 9463472261)) (node (lf 160532187676676) (lf 7600770212876601507868) (lf 160532187676676) (lf 160532187676676)) (node (lf 50033081294923) (lf 9372080996614564446262) (lf 50033081294923) (lf 50033081294923)) (node (lf 14967038159) (lf 108858899480609) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 3162443) (lf 1125982378402398230) (lf 112711552868493)) (node (lf 168229171806259) (lf 8043537107742221467678) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465229) (lf 8043735291414593568844) (lf 5436465229) (lf 5436465229)) (node (lf 15772278959) (lf 7748272096877392019464) (lf 15772278959) (lf 15772278959))) (node (node (lf 46731190542357) (lf 3375485) (lf 135247849914418) (lf 46731190542357)) (node (lf 137451705696443) (lf 9150666011339979096094) (lf 137451705696443) (lf 137451705696443)) (node (lf 134704470204565) (lf 88519813693448) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 1107960283043561480) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84122774184073) (lf 9150485859658302554128) (lf 1107996566927278154) (lf 84122774184073)) (node (lf 9445588753034933305504) (lf 9298239972726016966702) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1794139) (lf 141297177133076) (lf 1794139) (lf 1794139)) (node (lf 17114816703) (lf 9224317869750525509644) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 22541666164743) (lf 3227941) (lf 945837291111596052) (lf 22541666164743)) (node (lf 163831125229612) (lf 7527046286976412385308) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 1827025) (lf 1107996569813041226) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 3342675) (lf 7748542320551616135190) (lf 43432789811215)) (node (lf 134153036538004) (lf 7379508364282998194206) (lf 134153036538004) (lf 134153036538004)) (node (lf 14027432081) (lf 9150566958536455831630) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 675614714251886600) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 878304192522305566) (lf 909834883848290372) (lf 99516071190661)) (node (lf 12685058205) (lf 9298077839840896450600) (lf 12685058205) (lf 12685058205)) (node (lf 65426780905495) (lf 1157533965281181708) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410180837560) (lf 7748299120674179547148) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 155037179559964) (lf 7379409281792660979736) (lf 137447141638248) (lf 155037179559964)) (node (lf 125908377215173) (lf 9150485879449511854132) (lf 125908377215173) (lf 125908377215173)) (node (lf 138003542139083) (lf 945844442500841494) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 9002677718788222386190) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001391241) (lf 3522863) (lf 891794097328144404) (lf 92919001391241)) (node (lf 12617883788) (lf 6863008536317934354460) (lf 12617883788) (lf 12617883788)) (node (lf 121509793849541) (lf 9371909862027747311674) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990891) (lf 141304022384744) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3539297) (lf 1125982378402873366) (lf 96217938911371)) (node (lf 1515577) (lf 7896044219945569435678) (lf 1515577) (lf 1515577)) (node (lf 8929206034056162730178) (lf 9372026971011221946454) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 1125974681821003784) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238247673863) (lf 9371648630159615164432) (lf 9076897070334237114436) (lf 30238247673863)) (node (lf 12819325111) (lf 7379535393577343860780) (lf 12819325111) (lf 12819325111)) (node (lf 135804116164759) (lf 141296774037518) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578660539) (lf 891789696731332620) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615890572) (lf 9150395792063801491480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47833655336967) (lf 9150548929844295155764) (lf 47833655336967) (lf 47833655336967)) (node (lf 6241820749) (lf 6979731489) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1125977980355887118) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 106662426919044) (lf 3211543) (lf 9076707889463073259534) (lf 106662426919044)) (node (lf 270365) (lf 9371927857734559154200) (lf 270365) (lf 270365)) (node (lf 114912455614661) (lf 9371864823832450269238) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523604059) (lf 141300398391364) (lf 8523604059) (lf 8523604059))) (node (node (lf 9887652997286160605188) (lf 3195205) (lf 1107966880113328148) (lf 9887652997286160605188)) (node (lf 11879702697) (lf 9298077833243826683932) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 8043744296414825070664) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846250187) (lf 7748263089678137262088) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697043081) (lf 3408249) (lf 111057654333490) (lf 114908697043081)) (node (lf 1531963) (lf 8855364983772758523934) (lf 1531963) (lf 1531963)) (node (lf 121510330785989) (lf 141304022384673) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 9076707886164538376200) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782210711) (lf 8855247882485865283600) (lf 9076897071433748742214) (lf 118209782210711)) (node (lf 1564833) (lf 9371909854331165917228) (lf 1564833) (lf 1564833)) (node (lf 5973286937) (lf 1157560353694859278) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 9002902897670079692812) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 7231799298206673846292) (lf 13221601413)) (node (lf 1491112) (lf 8855148809891132719132) (lf 1491112) (lf 1491112)) (node (lf 181425459019851) (lf 7896107285733515526202) (lf 181425459019851) (lf 181425459019851)) (node (lf 14966972575) (lf 1098987171535028294) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552966797) (lf 3293515) (lf 882787997316579350) (lf 112711552966797)) (node (lf 3557187605) (lf 7822194193255813709854) (lf 3557187605) (lf 3557187605)) (node (lf 5436448841) (lf 9298140910026889052236) (lf 5436448841) (lf 5436448841)) (node (lf 131957100495022) (lf 9076437670186895654920) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 10182981046451145187332) (lf 3473789) (lf 137447141638194) (lf 10182981046451145187332)) (node (lf 4094124085) (lf 9372062969021915398174) (lf 4094124085) (lf 4094124085)) (node (lf 9002984002601856041108) (lf 1098966828892192776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117028513516011702) (lf 7231763265011608305676) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 101715094446217) (lf 8043735258429244735504) (lf 9224480033421971603530) (lf 101715094446217)) (node (lf 1728707) (lf 9371765743541136310324) (lf 1728707) (lf 1728707)) (node (lf 52232909905995) (lf 1098959681596850196) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105473) (lf 1125976880844701708) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3408169) (lf 1107966880112853012) (lf 40133852274697)) (node (lf 1417261) (lf 8855211860285916020764) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 8855364999165921312826) (lf 59928551710789) (lf 59928551710789)) (node (lf 1810641) (lf 141301337882706) (lf 1810641) (lf 1810641))) (node (node (lf 43433863536647) (lf 3359063) (lf 9076707893861119770646) (lf 43433863536647)) (node (lf 65424767508503) (lf 9150395795362336374814) (lf 65424767508503) (lf 65424767508503)) (node (lf 8855378520966094717072) (lf 9372081009808703979598) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577880275) (lf 7748308125674411048968) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 1144046259834699888) (lf 9224281871739832057924) (lf 117110136348821)) (node (lf 16980091037) (lf 9372026945722454507560) (lf 16980091037) (lf 16980091037)) (node (lf 103367511432038939215052822) (lf 88520082128908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 9076464693983683182604) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1946329101) (lf 6641584554839210524696) (lf 9224480056511715786868) (lf 1946329101)) (node (lf 117111747289221) (lf 7822347327737772490804) (lf 117111747289221) (lf 117111747289221)) (node (lf 138003407855819) (lf 141297311383574) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 7748308128972945932302) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756688309946753156) (lf 3277107) (lf 7748542319452104507412) (lf 756688309946753156)) (node (lf 4228243471) (lf 7379535384781250838556) (lf 4228243471) (lf 4228243471)) (node (lf 121509793800333) (lf 9371927876426256826426) (lf 121509793800333) (lf 121509793800333)) (node (lf 16376438980) (lf 137447141638177) (lf 16376438980) (lf 16376438980))) (node (node (lf 927828394321764490) (lf 3309933) (lf 891820483057057842) (lf 927828394321764490)) (node (lf 3825639465) (lf 9297996769550045495326) (lf 3825639465) (lf 3825639465)) (node (lf 8929206034056095482002) (lf 9298239996915272777818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 882780300735184904) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836371463) (lf 7526983229984559317008) (lf 909835983359918150) (lf 47830836371463)) (node (lf 12819292319) (lf 8855274919476792344620) (lf 12819292319) (lf 12819292319)) (node (lf 135804116066455) (lf 891801246435426318) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501002938) (lf 76973062111244) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 6375596055) (lf 7379535382582227583000) (lf 6375596055) (lf 6375596055)) (node (lf 5302181895) (lf 9150666023434607001652) (lf 5302181895) (lf 5302181895)) (node (lf 6241755165) (lf 17247862834) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 882783599270068238) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 73733) (lf 3408153) (lf 9002956941965119864846) (lf 73733)) (node (lf 1319069) (lf 9372080980121890029592) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 9371900852629469298742) (lf 119310502125705) (lf 119310502125705)) (node (lf 6376054815) (lf 1126007669787672644) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3342661) (lf 882787994900512790) (lf 95117487743115)) (node (lf 11879686289) (lf 8855419025868775440412) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 9371927884122838220872) (lf 122609439694991) (lf 122609439694991)) (node (lf 68726792233005) (lf 9076428662987640897544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850312) (lf 3506553) (lf 1126010965704917042) (lf 7674638256168252850312)) (node (lf 8254906427) (lf 9298113863140357341214) (lf 8254906427) (lf 8254906427)) (node (lf 117112149942421) (lf 1157506477221642248) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 9002956938666584981512) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419859607) (lf 7822257235954015617040) (lf 945866979670638666) (lf 963870386419859607)) (node (lf 1548449) (lf 9298239971626505338924) (lf 1548449) (lf 1548449)) (node (lf 16711885015) (lf 88520618557460) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728959) (lf 909804097522712588) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 675621314945531924) (lf 4764803079)) (node (lf 7046897705) (lf 6641584557038233780252) (lf 7046897705) (lf 7046897705)) (node (lf 120410282221707) (lf 9298059835337991585850) (lf 120410282221707) (lf 120410282221707)) (node (lf 778321) (lf 1126008769299300422) (lf 778321) (lf 778321))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 9224254824853300346902) (lf 7527046286980976582794)) (node (lf 7852171285) (lf 9150359766565317345310) (lf 7852171285) (lf 7852171285)) (node (lf 5436416017) (lf 9372026965513663807564) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695761) (lf 7231790284410349322248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 3383707) (lf 7453376426261984362564) (lf 99516071190675)) (node (lf 8389107765) (lf 7822230227550390878248) (lf 8389107765) (lf 8389107765)) (node (lf 48934106587207) (lf 1157503178955145228) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 639588120148426764) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822190145161576596) (lf 5829873772398985314328) (lf 1126015363751673938) (lf 7969822190145161576596)) (node (lf 46734412128261) (lf 7896044232040197341236) (lf 46734412128261) (lf 46734412128261)) (node (lf 8255168603) (lf 1157562553120800788) (lf 8255168603) (lf 8255168603)) (node (lf 1056881) (lf 9224470992137856385036) (lf 1056881) (lf 1056881)))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 7748515297854340235284) (lf 79791760605864921497911300)) (node (lf 368653) (lf 7379481341585722294300) (lf 368653) (lf 368653)) (node (lf 59928820162629) (lf 8043735281518988918842) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105561) (lf 1108000967859552338) (lf 2105561) (lf 2105561))) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 9002956946363166375958) (lf 9961593105863934074886)) (node (lf 11437260579666835947542) (lf 7600878300367170224158) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 185823237144659) (lf 9372026969911710318676) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867093) (lf 882780298319118344) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822230220957885309074) (lf 7822104113566684741648) (lf 9076743947946906239044) (lf 7822230220957885309074)) (node (lf 4228341791) (lf 9371729710346070769708) (lf 4228341791) (lf 4228341791)) (node (lf 135804250415303) (lf 1157559254048997388) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936633724986) (lf 7305586270103599759372) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 103914386137229) (lf 7527046284777389129752) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 9150512901047276126260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126021967399051466) (lf 1125988427595989014) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3416479) (lf 882783596854001678) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294652559497) (lf 3359031) (lf 9076707892761608142868) (lf 900812294652559497)) (node (lf 1564847) (lf 8043618171436002656284) (lf 1564847) (lf 1564847)) (node (lf 990906280989720716) (lf 9298276008120105762874) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121098345) (lf 1157560360539963508) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 3408241) (lf 107759387836466) (lf 1187857)) (node (lf 8120639529) (lf 7896107270340352737310) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158341) (lf 9372081016405773746266) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 9224254817156718952456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044749778950) (lf 9297870661063897497616) (lf 9224281872839343685702) (lf 10256777031044749778950)) (node (lf 17114325151) (lf 7527172396562072010796) (lf 17114325151) (lf 17114325151)) (node (lf 9076770979996205891734) (lf 1157536164438687758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 7305793435686459179020) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 8043618169236979400728) (lf 34636696838159) (lf 34636696838159)) (node (lf 963883583378350274) (lf 7379535399074901999670) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980353243) (lf 141303753916466) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 9224254820455253835790) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 4630618117) (lf 3522841) (lf 1098956382189453326) (lf 4630618117)) (node (lf 1315079681447624708) (lf 6641539521041959993372) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 7969930299079227113608) (lf 9371927874227233570870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14967070935) (lf 945864784204152902) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835723) (lf 3424585) (lf 82470351814678) (lf 112711552835723)) (node (lf 32439284441139) (lf 9372026939125384740892) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893165199) (lf 9372062992111659581512) (lf 13893165199) (lf 13893165199)) (node (lf 17114734799) (lf 639585917232857096) (lf 17114734799) (lf 17114734799))) (node (node (lf 14161207443) (lf 3244411) (lf 1108000964973576242) (lf 14161207443)) (node (lf 1007675) (lf 8855419026968287068190) (lf 1007675) (lf 1007675)) (node (lf 134704738771093) (lf 1157532865501102088) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798732086666477617206) (lf 1098953083654569992) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 31337759301641) (lf 7527172381168909221904) (lf 1098989367538286666) (lf 31337759301641)) (node (lf 2105529) (lf 9372080991117006307372) (lf 2105529) (lf 2105529)) (node (lf 14564368537) (lf 909815645347594260) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 945832894541742092) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 9666409158693288476679) (lf 3490079) (lf 9224047658170929299476) (lf 9666409158693288476679)) (node (lf 12416524425) (lf 9371702679952213475356) (lf 12416524425) (lf 12416524425)) (node (lf 8043708269824413548682) (lf 7896125300132025040954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1056857) (lf 141300801011786) (lf 1056857) (lf 1056857))) (node (node (lf 17043571204103) (lf 3195219) (lf 891795196839772182) (lf 17043571204103)) (node (lf 103366442524820) (lf 8043564129339985739806) (lf 103366442524820) (lf 103366442524820)) (node (lf 16174948559) (lf 8043735292514105196622) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161131920359472) (lf 666607518621007880) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117110136283283) (lf 3539327) (lf 9002902928456405270596) (lf 117110136283283)) (node (lf 12685107381) (lf 9297996775047603634216) (lf 12685107381) (lf 12685107381)) (node (lf 52232641470487) (lf 88520081686540) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315284696) (lf 666609714020384780) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107160605) (lf 7379400274593406222360) (lf 9076897078030818508882) (lf 6107160605)) (node (lf 1459212463857246212) (lf 9297996781644673400884) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8255135819) (lf 1157532866440626198) (lf 8255135819) (lf 8255135819)) (node (lf 2105585) (lf 7453151216593801478158) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110510650499205) (lf 3309867) (lf 9224254823753788719124) (lf 110510650499205)) (node (lf 103365905588364) (lf 8043591149838238384156) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344827939109294114947084) (lf 8043744288718243676218) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9445732885817342951584) (lf 134151224066152) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431691) (lf 3440993) (lf 1098960780235964438) (lf 113809185431691)) (node (lf 12819292311) (lf 7379535385880762466334) (lf 12819292311) (lf 12819292311)) (node (lf 118211795902611) (lf 9150566962934502342742) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407239156768852) (lf 74773770420232) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1237015) (lf 6862891436130552741904) (lf 1107993268392362052) (lf 1237015)) (node (lf 8523341879) (lf 8855247897879028072492) (lf 8523341879) (lf 8523341879)) (node (lf 135804653068499) (lf 725160913396727822) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067032763) (lf 675616917167456268) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 846764701413179532) (lf 6862999526919656341528) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 8855392017465150701620) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241869909) (lf 108862456250418) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 78072305303566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 111060205011083) (lf 3375425) (lf 9002956945263654748180) (lf 111060205011083)) (node (lf 3288719377) (lf 9371783744745506291740) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623686) (lf 8043699260418551283784) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 7047028777) (lf 1157562559697469558) (lf 7047028777) (lf 7047028777))) (node (node (lf 82209907356971112272592904) (lf 3506545) (lf 909835981346619442) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 9298059819944828796958) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045637) (lf 9372081032898448162936) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513076) (lf 891787500258377736) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100615582834835) (lf 7379472327789397770256) (lf 9076743949046417866822) (lf 100615582834835)) (node (lf 1056831) (lf 9150503889449974857772) (lf 1056831) (lf 1056831)) (node (lf 5973401685) (lf 88520216346638) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019261) (lf 882782500026875916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550765582) (lf 7896107267041817853976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 9150422830154240180278) (lf 1646665) (lf 1646665)) (node (lf 14832803997) (lf 891820487016497220) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 891790798793261070) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p40518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d9260ec7b90f7e308425c87bd184a16441088651074a0e6404081050ffe20043ec87db1032221447081a50346048c0fd81e314d907ee0af87bb0f72309c3d78649074a0e442f8833d0c820e1c0fd820515b9051e3dc87bd184a1efc61087bb184e252432d86570ca23974349869116ca303c0a3931d262a11c423b807b0102029c057899314da084c14585f1067a4c3c3fe87d7105e075409193110a56160c2c88c1d13da137c91d9316828f1ee43df8c210f76309c3488c0f0d262d943de8c251292195c1d283a3073e0e6417c82f3263627b45d781bb24da051c134811b25054c7669487b90f7a309460b85890f76309c36b87af0e7624443ec87ff0f7e308472e8691181e1a4c5b283a307324c64134930f8102029c4c98213261d4c6e17b82f9167201b44f6531985120a2c59c806b13254c5e3dc87bf18421eec61389490cb6195c32883a5073e06ec696814902721a4c348800f16ca303c04f8476a62b1ee43df8c210f76309c1e09313981e1a4472e53118f721ef461287bf18421eec61387af0cb6195c32883a50732048c29981e30daa29b439d9309039e244434986910fb22d9460787ff08ee029c4c9828b261f12e4082530d851612e4360530b866e1e1a984c33d0be21cec3c39307921e4c164958928a607196c1d283a3014e0462426c8972446089a10fce091b4e0084426821ea603212c918c8d9112921364269231077d4bfe3ef881e983f38fc73387b90ca219242e88e4f0b72307a97ecc130c362b7297dc2571aa5355e3dc83990ca20e940f38a6d1aae073c6d852f98ca20e941cc81e4a5ef079453647718d161dc2656c7bf0f7a32b43488ceca5eb0c6c90752f389b6230e00188c311e61f2a928c7bf0f724942978c65b0cae00bc0138422a5df000c02c87c10fcb246c3f252ed8ce23972975c31f25d307ac57452e78aca48fa8eec2b723b94b962dc84d8a5c70c6c15252e18cfe0ef296fc7b90c5a197a96ec5f903c94b6e3da85830c161902964c4c325914a9e95381d4a56319243dc92b0a5b30e443248206a54319049508508a5ab190496a879ca5af190492792d5a536236a969c347042e04ec0f152c7842e17e496349358fc624d492752d1842e078a967cbf702e230ba95ed2bd0ba54b36364866aa5970a3413252c98782107a963c6210cbd4ace1d484bd0c424b14959865f0862166c1ed528b8f7e4a2a6a1cd411a860e9a362c7bf0d894b162f985f507b54b0e3669256a58310c425152bf91020e1a959c4bd2566197a95ec4e909d61b442eb52bb886211d295cc28f04814ade1d483d8a56b1b1c3964203842a080a959c41109454ac6251868d0d594abe366872aa55b0c6c15352ab8fbe239a954c7d912214a9e320882f12562372951c5df0c164a8a952c2170c0602bc0f252a38afe134c32085052543237494fc92b1191238e3ee88e30c814a7632284a2916f239445b529b926e24d294cc4310ba5208e411880f923a203a94bc92b10e94a562d08744a5271364948c1cb118220964848824a51f1934211528d8b121422945c4c90d89273629382c09397273436c89caa5130c6469f4295852a0d1412f5287843249b432b83a6a50b1b343355283813e003a940c345058149fe1c68260836708640d94201842a080293ec4c324f70f042115279839649d4125527786ce0c82922c3a92489489e26d9227101d49d6413927391e62172938c59f24d949be21591f5a3ea092a0dcc2190b4606e2936c219037149ae23e9138a4d30044007526789b24996216926391562302930c1cb0eaa20a492fc8d91245497648487f6a4b7047400752598756124422252578d1619aa92ac7a30e651176213845c87ef0eac1fb52538f46494634586aa8f431ec430c87a0a49f1ec43d0524d8f6617c41c381d51102492e495882ea4931edc35f9247870e23ec47e88848d331ecc3db8698a48b145c27647cd8396209c3e688ad085d490e460891f9212247a1fec00b07f9233e49b88cea48324dc45c523f87560ff291ec85711d7246c475481191e6204291dc65b0ca2003c015802708ed48e61d18399005e09a291bd1fb085d48d6917824c8f8f1f1c0015233a3f22092905c07924151f563ea8860a4631f5444b522f90be1f3e00187d10f9d48b621791f5049948ae0f581cb01b2208c3fac91d0fe948a62b2819891332264913c91d117d22ae48488aaa44b0094113485b804a1f2642d82230f92211a911c7d5109948861d6802f08d20f6a90fd20510ad487644688bca3cb000c8f28226900f246c403521b839e072290cc6d90dae485e152920d09b1485646c88c4a42723cc46152118236003a907c4db054e483646288d910e139de73b84f71c29482e017800ea413073c00d8132a40f21a4902c91b1085480e15882a48fdb246c3f652018f7a1eec28c86fca3ff23cc43751fd885a47ee00188ab23f324243e351f780f203c25d3c02504452d4e3df87bb174e2d4a8f7d1ef077547d642f91f391b222ba8f8c44f085947be453888d923622328f6c7bd0f72158c39551eb80f2041c0784ba78f7e1eec34a8697174d2d4e5aa869116a547a611291e780064796421891b0f81478e010825d08aa47860e78092a3bf01e400751dd8042089a8edc91d11314766484885aa3af159427751d58d2a1a5c67751d3896a0a2434286bea3a3196c32b83f50839) (ReplayFast.packedGroup 6 0xa40a5807504660aa456e8c251c1e38b47298025044a0f9e421884b0f861f443e088bd112a000c26b83e707792e0e1d48b82989327b42038c48990f192432b85710f72321c6488d579c5a394c2a08e6c990f1efc3dd87b919421a4464d4c258f7e1eec3dc8c25190e33f260ec5b925e92d0e0a78c1d1686327e3dd87b9193e1a4434a8d2d95ba2e7a64fc7bf0f761ee467e8add18492d0e32d865708461efc3de87b91686397467d8c9b0d0e2d3a029cb510d02014a5a1c65b0cae108c3de87b91cba383c69684071686327a691ce15089e39225a1c6831685347e3de87bb028a050c3834cbb80a234a265bc7bb0f721ef467f87bf19fa196c32b842319421a040278d28996315cc3954ca98e2a339a643c695173d30963df87b9184931262018e24984f1efc3de87b919f6284c5a78c9b0d0e014e0298d28984b1a4434b8b9898431ef43dd813d02761c1a5c1c52718252d961cf8399139a0afa5a4c3bf15234c041124a6d8fbe20124d6c1eb1b05053e56e87b90f7a32ec3dd8cbd0f7e32dc32883a507460e7c1cc8b830d2639743408683190e2d24120804100d601944d68a6d152207943df87b9196e26b425c87bb197a2e0c3498d0906760a143d78081016a053c082807b0ffa2d943eb89290f01307e3de87bb0cae194437f87070d9614aa60bc65b074a0e8c05d80b900f2045a607c3bb18134c041114bcd873e28261cc82c0829f1ef43dc8cbb0f7632f41cf83990daa1b6436b8bcd19520b24091814f02962a44504820f0be20cf40ea859105f206945d7c82f1256205a5b2c7490f721eec65e86510c920e641c883270bae31243a78cb096731b541644add87460e641304a6d839a093c34980850176354a532c241045d27b66918d1f080234a24c9c73b081a24544a4c8fd11411c1e38386630e01087e0af821e91f304a40938a6487b3009c007421f8c920e941c8820483f700ac12041478f721efc6108147181212d43de8c250d021eec613899316ca1a4c3d782850d8223ec3ed88e1110a23e43ec8819043e39ac36c8baf129227b417c821107b216341cf83990592048c0a781a103f629b24c9c7b90f7e30843de8c25028e302434087bb184e4c4c3dc87bd184a25244f682f90422051c604858d0f7e308425a8add262a02bc0538a6d13260a2c98787ff10021f643ed8819110a23840fd81a290ab1f7c42a4add8f7225244f68147181201040279303132525261ec87b90f7a30941d183991672305c4a4814b028a2ebc53682f315ba09a24a4c7b90f7e30843dd8c27043e305c7358691181e2ce41ec89490cae19441d2839f0a6614b40db9239023e003c04f8d56982f087c1ec87b90f7a30943dd8c27073e0e6436c8baf02960b0a59cc7b90f7e30843de8c25028e302434087bb1672309a56ec0810f721efc61087bd184a051c60486810b1a1eec61387af26124c5c3488993014e303a10fc6d507b213c43dc87bf18421ef4612814718121a042c687bb184e196c3288e5d0d261a445b28c0f15ba11dc04080a7015e264c536931705ee0be417989ed175e052c10f4add8f721efc61087bb184e1ef4612814718121a0472e8691181e0f641cf83990a4e14543368add08d2307c36482bf0dfd2b763dc87bf18421ef4612814718121a046d38651074a0e646a881e7039e29b21ecc7b90f7e30843de8c25028e302434087bb184e252460b86d715ba0f6491c8b3996ca1a4c72e43d987b219b47304add8f72305c328865b0f721eec61387bf1842051c6048add181e11dc040847100f61ef4612868112920e7c1cc8e5d0d262d9405380ad015e264c536931905f20bcc4f68baf001e04dc15f4add8d220ecc70741478f721ef461287bf18421eec61389490cb6195c0a380411672303c3488add182e1b5c735842318271ef43dd839f073219b438383db00620afa56ec65b028e010432b842126220f241d887b90f7e30843dd8c271672303c3488d09096217b40a380410f5e08c4609808115ba118498d88b30fae237447b864125ee264c14586bca5ef1ee432d83a50746045c07280e125f9304e3dc8b39181e051c020865b074a0e8c08c92f713252b763dc87bf18421eec6138b39181e1a440a380410cb60e941d1800900f24b6408b8d8715ba264c0f580c71b9e304c1fa8198a623051c02086570cb6108a59cc1470082196c32b927b0f721efc61087bd184a4c4459c868305ee051c02087bb184e25243d7865b0cae19441d2839f182e1b5c2c485e90e76243c3eb88c9263e1a4c5b29303132601344f681bb24da048c08d8509076211c423b807b015a003a98fc7b90f7a30943df8c2126222ce43418e5ca63b01ec007531b828e01043dc87bd184a252432b83a5073e16444f681bb0272003a98bc7bb0f72309c2f887bf184212e414582130f7a30943d783a5262d4c663dd87b9184e17c43df8c2109720a2c10987bd184a1ebc1d286d70b124c5e39d89110fb21ffc46f81010c8207cc05e92d915b94c460a38041183b0e8c1cf8240828f1ee43de8c250f7e30841d1839f028e1a0c59c8c1d04814bde3dc87bf18421eec61386910ca20e941cc8d53010e4bda60ec7b90f7e30843de8c25028e1a0c59c806b132601b44f6931b263219441d28399183a4c4498a8b65010a4bda98ac3a3073209a2988c7bb0f72309c3df8c2107460e646a9869304d2)) (q (ReplayFast.packedGroup 6 0x2fc436c815f03162cac0b18147073e0e4417287090e6e243c3eb892910ea0cdc16c894f0ca20e941cc81e302460ae40fe800f027a335c2f487830e920c7473541fd8f761ee43df8cfd0f7a33ec04b8bf10db2026c04e8b99029e19a40fe47c391be486204bc8190f861ee43df8b4f073e0e645e682bf012e4cb240cc7c310321ee43df8b4f0cb6195c1cf8399084601041178bcd0daa232415f48c584222312464c7b90f7a1efc67d80ff1426164410887af073e0e44091809726361c24172481985b203fc03a8c26812f048c16c87b90f7e062c59587bd19f603fc50982f90b2208443dd8cfd129e1ebc1cc839102be046c0d0800f10321f64190888318ea0ccc1ab8387050e0a044d9809717311f0e1cf8a092656048c11982a90f721efc0c58b2b0f7a33ec07f8a130b2208443d783a3073e0e4436a8669088e4c8499687c302c6051c17287092636210e02082408f871ee43de87bf19f60be42c882110f7633f43d781a11b7636fc40b881d004a2d243eb87dd044a17a446489171086141c39b87c309a21c244348ca905454cb63dc87bf03162cac07f8a130f7a1eec1cf83910cda2d9499486fd0d8e0b940a3816319514c86334812305b21ee43de87bf19f603fc50982f90b2208443dd8cfd129e057c08d81a1001e205c04e87d7153e05542f8852726414cae1cf8399057d4ad63de87b9256932a63dc87bd0f7e33ec32b86491baa15d465453298f7a1eec28a86cb0df94c9e1c381a311064c8e489881885b30e8c1cf80270482009c07f9326831723e407f87bf0f72253c1d1839f0722062c16c82e50312003c01392f10482309a16cc18b0c920e941c882e30409062e0a388f90f721efc4a7818b001e009c16c4ce7953e17c4092930f175e0682486c883070d0b661d1839f14c9062e3dc87bd0f7e33ec32483a507220b6438a8ce70316081247cc3a500f24b6216cc649074a0e4416c820490ef19441d2839903c50b660af87b90f7a1efc67d80ff14260be42c887bb19fa1ebc32883a507320e4408d88f903c61b5454f87370be20cf4486890f0fc61f5c43b892905b21e0c1a9932291f31eec3dc87bf19fa1ef467d86570ca20e941cf83990236047c161852d03c62fc466b88f90db236c2993d2f1184d4c963df87b90cb64ac435852198bda1902685c211034a0414488c81912261ffa440c2111222245c3ec87dd0ffe220c40e8101070e07dc0d040ff81fe22040af87bf0f721eec67e87bd19f61ebc0be8c9b030205fc08f8b2b153e339c0a387310b061c54176835d1cb237dc0df81bd24321cdc48c82d910f71f7c43d488199e21efc3dc894f074a0e641c8800f00f2220496c8a9f1a162caa991c7491cd70c9c63a4d1f924e24dc43b4d0b837a0c8463a4cf18cae0e941cf802d004e06ea07fc3a3073e0e641c880ff250d326e32883a5073204d40f148818f761ee43df8cfd0f7a33ec32883a50732027404d81e3029e19a45cc81450d2e335c36b8e6a81ff009c04087bf0f72253c07f800f074a0e7c32b81b702461eec3dc87bf19fa1ef467d87af0ca219241c8811d027204dc09a820519ae2fc43838a9f165617a436b83371a164c3c41a81bf0fba33c449885d50e921e0a07fc3a5073e195c0db81230f761ee43df8cfd0f7a33ec324839100f2082459580ff153e051468f809d0136335c0a78b990dae07f634b8e6a81ff083404087bb0f721efc67e87bd19f61ebc1cc85f1067a4c3c41787d7110203fc5cc81fd169e0bdc140838706ba0d5c0a3927718e907f63dc87bd0f7e33ec0368067193626cc14181fc81ff1eec3dc87bf19fa17c41068081261e20bc3eb87fd067a01043de8cfb0f5e025c04f89b3029e12cc08280ff050e2d3c0368c9b0b1a07cc95341fd8f7e1ee43dd8cfd0be212dc3d7858d041e2374320861719ce22043fe833d0cae0e7c08281010082013c0fe8a13070e49b41768187028d4c8632d8651105e4c3c98fc08108ed4c6e17c8737034a245c98cc8e510394c5e03e800e99771a1465d53138f7e1ee413c86aca623061c936530f867a0752985c11d09d5312636c930a93db31244f68e01080a3822718c6731c614c2632081010fb62382981c83911b54c0640c891311bd1f6e3ed8800907324dc41c52fd8cae192408e811b0ae54bde3dd87b919b6196c32b8e0f07661074650489580620f6a334cb831cba19a43e8c6731c5919a65c192fd0cc6225433487d1023a13ac8f68565192123160d28baf03a91f4697e86630cc222543dd87bd0e0e0aa43dc8e531bde397497b872b0e5a14d416582a310e21f4446284db0b4e1dac2de8e72a5fb22543dd87bd0dfa1b1c6438b83993e053a334c7bd0f76199433486fc912b053c44a8c9f0a3213c47298def1706397497b87bd0f761ee4363872b0e5a1bfc29a82cb05524bb626b920d05452e0e28c84f10cc2198c72e8e5325da2e0c97bc6711cd92e0e3de87b917054bb66f787bd0f761ee4648872b0e5a14d416584d7118a1f4443882a7061e1db418d8e729923373c6f7839f07220b9473682d3028d321e9768e6c970715bc39548959706196c32b841d11292d0e0d3811b032922560a78b831686225428c87bd0f72195c3248c910cc62b746128e0f1c5a39742008c871c2b1cac39682e30ae532465c1814f0f7a1eec37f86c7190e327c7078e2d0802397244ac51909e2) (q (ReplayFast.packedGroup 6 0x40221cc57919d50f161e283c91825027e04f83a50ca20e640f1843888bb178422e44398f721eec21c8bf5013e4caa3c0c7bb0f7223e403c89ad166119a61208b5088731eec3dc8aa30872027c36a87bd19fe025c3d783a50cae0e7c15482f3183e0ec43348a17037601043eb878119411f5e25a86810b1a264a3c0c439013e307c1d2839f0cae06ec01587bb0f7a1c1c3dc8aa3078201a465e89b5010e2b7405d88c88cd31ef43dd809f0f7233fc04b81250cee369a21cc7bb0f7234b43dc87bb08721bec5fa809f074a19441cc878103c619a23c0c7bb0f720e8c1cf8241043a2d42334c66900a6093c336865b0ca21e04238807b01621eec3dc8aa308721bec5fa809f0f7a33fc04b87d719421a046d3821d024a2d440338a168faf1eec3dc806b08722d4437d821d17e91e0612787bb0f721ef467f8097197a305c05d86951cba1a043418ca100d62d42334c66d013e1eec3dc83a50ca20e6498a8c2703ce2e7c65e88c9011a2a8a029c7bb0f721ef467f809707460e7c9788cf1004e328450b824100a510e61cc809f073e1eec3de82bf0e0d04de09381e31545027e3dd87b90f7a33fc4a880970cb6195c3288669013e10e409b86610cc619b454f8471083a00b403d8ca1001e1a0408e811b25fa3894380ce4f1b96150c67541378f761ee404f813708722e7c3de8cff012e196c32b841d19421a0409fc2591cb904de04f843902461eec3dc80970f7a1ebc32b86510c920ec4612852719b61bf436486c70baa15c467b8ceb09a6355c6828e4f0d6e4a8a04fd3150cd2048c36a87bb0f721ef467f8951012e0e943248391010200b404f80a7015e26d4551828b09721e04234800f023a046c1028b31028e1b1c09f8cdb0e02162409b8a1705f232dc0208d0a827f046c08e81470e12025c25c828b02461eec3dc87bd19fe1ebc09f813917ea285c17983350b22220439b47818f721eec33480af1546027c01687bb0f7225441d286510c920e44007811d0236174c1028cf7037e2cc221cc669087202043dd87b90fba01ec04e80990f022e7c12c8e5d0f761ee43de8cff0cd2025c32d865107460e7c341868116a23284120841308e11e0636a80970f7a1ee43d783a3073e1f645508a5312ce0a1419d8693042612e43c089290fae1ff447b8105261a01043418241147d1f6633481230daa025c3de87b90f5e196c328820f0be20cf40ea8bf110621a4c3ec8471173a232c1d88527251a2e1a3eec3ab0daa10e4016812301021eec3dc87af0ca219241d28391001e308408e811b016208145428b9f14a60cf410785f103aa20d43ee89310f061d242ea8b40950b10e404082591509051e3dd87b90f7a33fc32b8649073e0e442ba82e519d6051c38a81711ba92a161c88649074a08143de87bb0f7232446f78e530d8e1cb439582cb0a6a2a145518b31037e06f49074a858676048c36a87af1a122fc43de87b91542025c1d1839f1cba1a0c3408a3f150a01ac1204bf18be24c3c5f88786995315940c948c99192053a63cc3ab0056104c1eb4c278cb6194423b4c258cda4ca25f8c9311733239441a4b658d8e19aa5a7c41300e92cae1e78476953f196c32887e30cd510e621c839907220c8253fc66d0cd521064208a9f169d1f8e3368476887310e451a8a7e88731f8c3288399074a079421c83ab0f7a1eec3dc865b0c920e8c364876d0cc21a3c37e85d308ea099426e84e113660fec007805f023129fe1cc83a304be025c3dd87b918f62dd434992fa8fc71f8c3dd87b90d921dba3f1c65107320e940f287b914fe28d463787e325b22caa3f1ca350ca20e641d281e514fe10e43f148b9878211da3f1c0bd0f721eec63d833d0be231bc36a83dd012e1ebc32483a5072206fc5788205172a2d9472d87830b7616cc4938e4b0fc6124c45c8c55095612025b2c3ab0f7a1eec32d86510b7e16f471d8493087e111433086670dfe1bf45b28476972b0eac08f86cb23ad28d618f8a3494ff1eec3dc8aa3153a29fc3a78a35863237ea21cc3a30732099421c4841946a2a740e18a7e8fbf1f7c4204b4f98de2cae0df8af0887310e43288399074a07945954b418f722aec0df8b94965701f41d5865b0ca20e941d18475029e26cc612811901be390c6a983f908a2104c70744398ca20e641d281e50cb60e8c08a931500fe26cc2198439141126ce0a78c2513651e063dd87b915461ebc32886490f0e1e042f187490bae2a72360d2470d812c9604b87bd0f7231e43418b40953f07040de8b2494270c7c1254a098f7e1ee435549b38f720e8c1cc8d5304ca26cc4b3808d130926ce043808914a5253e2098070919330946a9487582460b22417c029001d20660638d8685b30cf42f88783260e1cda0fec4dd0a55025e04b87bf0f720e8c1cc8269173209643dc87bf012e0e641d1826925f62e620c5cda7039e354207fc657074a0e7c0c08139036d025e3dd87b90f7e33f43de8cfb010203fc50982110b220be404b8bf10316339c32883a50732078c0c587bb0f721efc67e87bd19f6025c5f886d905b2253c0fe800f023630846e9418b8f761ee43df8cfd0f7a33ec04b8bf10db2062c59580ff14260be42c880810f5e0e7c1c8815f02c6051c17287090e6e243c3eb882f10ea206454f4875842217c4092930e90331ee43de87bf19f603fc50982f90b221ebc3dd8cfd012e) (ReplayFast.packedGroup 6 0x1eec3dc87bd19fe025c1d2865b0cae19441cc814303ee336c2c481e70d021a0c6508b51084201ac036804109fe26d450b82130972040c17c880111fa206c0d28123026d079e0f381430f761ee44a88e2503f2369c01883c9001d07e63dc87bb03ee336c3de8cff013e398436d8bf5073e0e6443a41f783ee1ce40a181f703f2079c3dd87b912a210e6018800e83f338943dd87b903f2369c1e4c11b023a4bf438041f9813e39843dd87b9073e0e6409181f883ef079c0a180a9017a027c3dd87b90f7a33fc4a880970cb6195c32886810d0632845a8842107820f24035804109fe01b465e800f136a285c258821305f2164408188051002222c47e88e710360694091852d09be13846758cf70bc24b6a0f3c143015202f43dd87b90f7a33fc04b83a50cb6195c328839900f20794551820f03ee1a043418ca116a21084035804109fe01b44da8a1709720be42c88103100223f440d81e70349102e23a83d48287050c04b87bb0f721ef467f8ca10d0207da0a1c413028507e61618deb05662fd20a1c7bb0f721ef467f809707460e7c1208b510d0607da054c7bb0f721ef467f809707460e7c054814303f2360c340868319422d4417bc413048107e60a180a9013e1eec3dc87bd19fe07e40f18768856b30241de41f9828635ac04f8d8b0f761ee432b86510c7635ea0a1c1430152027c3dd87b90f7a33fc04b86570ca20e8c1cf839903f20b2439c8bf50d062d44120841300da207c2998a170252336a0fcc1430f761ee43de8cff012e07dc3418b5107460e7c12080a908261ee43dd806b136a048c27f82f700821ef467f806d142e164417c84391a1507de04f8e610f761ee41cf8399058237ac1588bf4828702a41ee87bb0f721ef467f8097194212d4340858d0cd2102c45088fd1036341c39c81230286285c17c81a482871ee43dd81f717ea025c3de8cff19421a0433487391a0e34a425a858d01520f74205889f1226237c3d783a50c920e440d3814b028608246e58cdb15462cc40fc85eb0c8107de33480970f761ee43de8cff19421a0469487390052048c683809f1cc212d42c680a907ba102c45088fd1036228c472888712a21ebc1d2865b0c920e8c1c882f30db60ad40d28cdb142e04e40d3800f0412372c3c08b3103ee04541c3828b13691ce604f8e610f761ee41cf83990e7119a63dd87b919420e9432d83a3073e010408b89b500a219a23b4cd8b1b061cd46c7463b8a5213dc66d443981021eec3dc865b0ca24be423b8aa3010e32f20f1c6cf23d902a632d81e30cae108405487b90f76196c1d183a503c6045c4da87bd19fe025c65086811b0634a407c8d5081531eec3dc83a50c920e4440e80a90cb60e8c1d281e3022e1eec3dc8657087200b431d844d083e27b4650463b8f761ee40548aa30cb61efc3288649094606fc0de8cf718f6175c3b486aa889b11a403d80b288731eec3dc80a91546020432d83a3074a078c08b89b50f7a33fc04b8657073e06ec50b8439076211342108ca0889b164425c828b04261a040278105081a201444588a488731ee43dd83a5073e195c0dd8a17013e196c328841f0a66328466d804f024e345a054c09f0f761ee44a886570ca210e42268b310c76003c017802d015111361d292d8815302ac0548533089a2e7a21cc43910ee025c3dd87b90f7a33fc65086810236220231dc7b90f76196c1d183a503c6045c4da80970c9201ec04d809d09462e7c65e8ccf0d2a206221cc65b03c6195c21041e38f761ee43de8cff012e0e943288399008210e4340868319422d4427f806d00d6285c4da82f90b2212e441a8d0b0246078c091809f0f761ee41cf83990c7523161648bf4906b020404b87b90f761ef467f84390d0232843418b5100d626d40368a1700ca196c32b841d013e079c40f8835179a4be40ae483581021eec3dc83a50ca20e641e08cbd010e20c60f28aa2903f027c3dd87b9073e0e646d882c917ea0ac46cc41e7813e1eec3dc83a50ca20e7c1cc812303ce18ee1648aa3024a2fd2226c7b90f7632f404b869525ed0bde020809f0f761ee43de8cff012e0e9432d86570ca20e8c31e863b097212c44da8cbd022a01ac03480a7014a02045a88a17173e2a8c17b8339118a049c41a4439889a13fc04b87bb0f721ebc1d2865b0cae19241d1841d08721afc25c84ab096226d46678cbd022a11a42514439813e398402087bb0f720e7c1cc88fb11fa10e450b8881034e1ce66d382c9056e2fd221cc81b122a341c71287bb0f721ef467f87af0cae192417c85910e72068c384854702be10e227fc0970f761ee4144828b16a201ac4da444d8082027c3dd87b90f7a33fc04b87af194212d42c68881089a285c0d38e611b4e13fc20688a311ca23fc35f91d305162d4403389b489ff027c3dd87b90cae19441d88501106111363dd87b90f7a33fc3d782f919421634020888102be08440d18097096a207c44588e7074a19241c8844d0c8213fc40ec207166113fe0f98d82889b025c3dd87b9194212d402087bd19fe16340af821105f2068c40f888b114a10341d887af103a239448b873b0336027c4a883a50cb6195c32883a309fe336c2998029023601c40078115013201ec65e844d1c7d22063dd87b90c920e441d282091662360c0f58dca906b048c418c53319b5200e47f87dd91ca200a3ecc28b0972)))) (q (q (ReplayFast.packedGroup 6 0x39ae8ec88ab11c209242158c098d3609ac6044e53855e00846824e43859637be118822f1a5b09ac1198d2c9bab341411382cb108e08c48ec826b0491374e67e8db18b76240c18c88c1241e47646ccc2cb1b17093413582309af70ffc23c83f89a5b1f24124491b8d921e243b9490b89f2246a38fc6af0d5609ac3ca82490e3e242c42e4d17806603e400987c70fde0242684c84b10be339a683c2b11a0b0a8c67fd207044d33f633886750a6a1c7467b9103247e0fec23c85bb085e33ec67e841321e933f612c8ceb002e3b7a67dc259089e0094675842a99ef096418c8c2699d7229c45892050faa339e1118ce38492336e119826b0459335e00e8222999f0ea43648a7e98930abc01991e497e3069c0aa4b4f91c624f249bc27110c61f02495c023077d247612d84550d39246e011891389ae48741df49098d5e1ad434d49058b760c6421782a710e622c2481c5bb09b523f62fa85d491e7083c953440b8752102a16cc7b305b104de108813691db083c5f848e98f6a4c6a472c20f24991f5e3da87d68deb162c37a48018052200246cc02b169d17862f385e08e031ecc38048d78f6a3122445c20f261d1cee3da873a83ab083c0ea479d8f621e723cfc7b10f3d1e663d887988f371ec43cd40fd842603f239bc7b50e6d041610981048203084c08041a5842206920d0c2110341068e10881a28f071ecc3c147878f661e1a3c2c7b30f091af63db86bc90cf222c4334837911620da451c8e511ad21f647288a2907f239441f47d390fa1f4a439c87d10e520ae43e882a901b21f440647f390fa1fca3f5c87d0fd520a646c882890272364409480b91b2202a3f8c8d90fe11fa646c87e8917723f445d48b591fa22d2431c8fd10c5234e48988d29197244c465489f9226227a43cc91310f122ce49588b2807f24dc01f48e791e62412413c8f3104d2026479880891c3242447647ef92121fba46fc91d11d11f9e48e87e691bb246c481464191ce190246dc8e10c81221e46f8640910b237432047e191b619021c3c887070d1f064428386807f1f8401f40038f82000a3e9c7d300051f163e2800299970ea490541038426040a0ffc20d03fd1dbe10b876e8f0318843c04cbd8f7a4a5239cc21b0e711136017844c813f086404f40a9875a02a21e2c3a9078907e619b81f88fb3084c3ec48958752225265bc3af261532c61d492c4995b166c9644cab842e4b72650c3032501046610d81188227086c08941118436044208bc21b022d0f5e1d483d6822b086c08a41e1842e07820efc21703bd079610b81e488830eb42204209842a0822102c21504090f561d483d487b70ea41ed44eb875e13aa274c3af09d1139e1d784e699231edc8e943d387520f4a1fdc3ab07f50fe61d583f889db0ebc27644ef875e13ba21ec3ad087911161d68444837708640dd41b5843206d20dbc219036d31ee3659200887f0eb421f4443875a110a3c9c7bb0f251d1e3de87468e8b1ef43a247438f7a1d0a3a0c7bd0e811cfe3de873e840f085410347ad8f721eb23c8c7bb0f211e3e3dd878e8f1b1eec3c64669843219a2633c5f925a531561a592a4910708ec1c3888310a3244c4284c27854e21bc1254c138eee1dca604c6b508f21aba444c3870c824aac444487f90fe0e1a5fac387111622225e6c2a7049a21be939886e973f127c91f4b8780f2041c05a4b5188d209a25a6c2cb054d2d061718cb0966319d473f4b2b856613ec5e74aa3883a2a860158420915f1d5c92f88ae918b363c2a38d628f971f2c00141e78f761ee40f348a1914223243dd87b911891fe646c87f8874b0e9432d83a3022e009c08a4a9f8a6a0b2c3984a858f761ee42e7876a921723cc485492191e6248251fc0c901a225c250bce251cca150472749b58f7a1ee404b8cf50d062d324d6c6510c92175a4c9c7bf0f76025c677874d18d123e63dd87b911f22324633874b18c9259e32d86511655254671f89298b7e10ba47cc7bb0f7223e462f49158eae490c26d486190c21d5c43e892491f71d343a5922c91f333843a68ce291931d443a78052918b2284665874d199122966568cf291431eec3dc8c4d18aa1d2c62948818f76053c623874b188121de5b488759486021c4be48358e962dca418cb6d0e9a2e4a40fcd5d08aa39ca40ec0c701922afa40dccaf19561a4c5be47f783d600e406c800323f21fda40cc5010e6a2f8237ac20f024e0bd40d246e78dce1bd433548058c5215c2400c1af02b11e0625d92c08edf009c01481e08ed3130c2fa865e8d7f1edc35f473989960452380c33d0f09057641c881482af057400381568cd3061c17f809e8c77190c32384748bdf165431384bd0cbd17861d984af08c113fe320930303fd12d610980870bde0752258c20f067202140ea43c9872e0e5426380a5023107e63d985e90dba1e1a0fbc2b1056e410a0a3c003246607120a1c6cb075e047428c84ec826f0be42c8864126020682054c07b087d027e2cc81b680a704dc04f8053015201e43dd87b912a20e94328864907320e44007811b023a0c841028c7b166228d40a386cd0eda1dbc34785d2813f1eec3dc8877013e2a8a09bc6510cb604dc23b814283cf1b343b6409f826e027c3dd87b90cae19441cf83990a66336c40f812b1189050e3dd87b9074a19441d18399197a09945cf88c9011a20c209bc0a9017a) (q (ReplayFast.packedGroup 6 0x339c3688ccf230a397c9818a3f1dfa005c6f78c1325f213c428b906523ba0adc423884923b239ac473824b04921b84371830f04d61c443bb8691045a1dcc17e824109ba0e5414d82c917c9304e01780311f16419415b9218947f19c433a868b04b21b440158a3f25f213c426e851720ca477415b884710924764473824b18261b8a97cc25907aa111c735842d108e169c8ee84ed023a419251fc6750ce2388c712868b04b21b4497c84f10a2e142c83291dd056e211c424921923b2239c7c5824b04921b84371830f0e221ddc3b9876d0b4e172c27093610f4e10bc665810f040e28fc7fe52f9a6c6139c22392f8a60719d4338868b0da20ebc3358259078e4c0c77e80171bde0b2c67b9102a6b732dc8328e5322054c0e33a86711c4638943688709083610649af9361061e13b4125811f10ba42f488191ff24bf0b4c1534e5f914e22b4458920523fe1f54125824904d6497c881460799ce1b441d7868b0cd609643388e5f0cde475c30383ff26b64c0c020935d25ce48fc857855108461324357826b04924cb442f535d88f212341fa842f0846169c2cd84e68c0f1b4412c91d70d160fe41fd8479091a126c2a88cfb085610bc7048e07088e11542d3865f1efa144448d87890ed6181c3d381dd06414d6e36883af0d1619ac72f866f04b20ffc9ad8a09247e15449818e071dde10549b0814320b200846f790f5059633da981c25926054d6e12c91d708f2123424d83f519f610bc7048e071dde169c20b938109cd475e4588ceb0faa00941258e91863243d272fc6d1075e1a2c33582591cbe4d6c74880171bde0b2c9ae83f907f611e429a85510aca10ac21791d7088e11542d384ed07a24db29aec68b04b21b449bc83cb0822103c1e183c714124b9c91f853523ae13b42d39361085a4d7422a8d4ea3af005c08e8d0720924b6484f4e9184b2475c1fc83fb08f21544215842f088e11542d38e9100564e549b6c50f26da4d746a7536d891a1a2c368936f25be1eec3b54e919a52349c9bd8e90a3af1b441d7868b0cd6104c1e591d700420adc6ea8edea6b71b441d7868b0cd6229c45688b119d648148ff87d50022008400b801d04960924135925f23ae0fe41fd848d093615446f48deb1eda4df49b751d788260f0c6948d2726da3afa72fc68b199e1b441d7866b04b2398472f91d719d637bc165935b08f24b9c1fc923f21be104c1e583c30a6a3c7c9b692d9210d4d6e72f8e610d1610ac217844708aa169c7d5802f26de4db4209937926b6421c78f92e70a6a4b6486f51d79cbe39843688011004200748438fab0a2e4db465b846f08da15449bf4ce799ce19d49c4868b0ce209648bc91d722a1497e158925f05454d1e1fc934707f54e269c48671272d4e6642391d904954e5e9c99118a72b104c1fc8479085600ac22383d4a72709649c8c2b1271f0c649c6c24b271721bc15253898d16333c9c3c67123654e1620983fa851b02cc146834b04c14e0e0e180d8a703144432f537f8aba197a9bec46f0cbd4dee017936ea6f31a2c23c83f5085e169c9ad53778b4e13b42789375a5fa0efa9b9c11d0a2613b29b8c66d0a2a0f6a9b7c3f909360f541fc850f0a16123432f536d8da2047428b8cb709da0f542a8840f26c14dae1dd8d7b9af610aa9afd36126bd4da69a984eca6cf1bec3375365897a10742cd859509cd4d8e1ea800709d54d862e285cb0cbd4d7e368877526b618a42bc865f023e143c276535d87420e5c10b821b04c202ea9adc6d1075e139c1e3866aa6b319b41eb53578a2a4d562759353800e0f6a9a8c6d109dd4d3e44683baa69b135c46088bd115622342158d7b07714d2e97e83baa69300d400a87caa4c710bc93184d891ef47fc153471f8d16333a144c25919d610ac23c8def05961d243458e6b108e088c1138233045a09ac124885711d61a6c34e86b5051212ac19b871f0d7e1b6447b5347893615d29a2c4fb09ad4d0e15791ff05494d062dd8dd2a67f498c21747f98ff2217a99ec2d326014cee46184d6a6730f6c27884d88fe71fcc44b5337a47e0fec23c83ff266b47bc21553338faa0922998c02b08264ada997c40f07f14cb600b9200a657203c0bd532984860a9a990d21309b520fe41f8386a63711e498ac1e901e94c3e2d3842ea61b121445d88daa617169c26d48f78f064c1447b5307805201d2981c44f004a0eec7358890a6030ac415152fd911a000a97cc5a708594bde12c822698270c3c60952f1846608ba96ec7350dc14b6e01987d2a5b3067400a803525a705e440887caa59300cc3e752c58f9e21c415152c18fa622c421552ab8d921a2c3ba87730f4e1e2c1d352a785660a8a487c90f260a1e0a952c46f07b54a8e00a87cea52b0964940528d897e0a6c362492b889e13e449552818472005c1115273859608c292fc2cb053e08ac1198220a49b240c21792478a6a11e491f52438b760fe41fd84790a6a374e21792631205339e6e98ce70ce219d4881521984b2115400e8e6b248d33f62dd92651205339e90c867119fa374c12c924319cd491e4238226a487009487a52199ba633f433882592432339e48188c1117a47649028ce6a467336c1115219802e3b7c20985bb12060fe4460920b88f222ac2175201806a1f3a8fcd215109547b613c822ca3af113c67d80251cd611e444883f907fe0eea8e9c49f07f1) (ReplayFast.packedGroup 6 0x4741e682e5146a06dc968847726ca098405888e912ce05ac96789ed278a041c47c88c51ae5259e24c8d6291d3195c32485790722081432d83a3073e0e6405e811700ea08cc4748dcf2752370c6df840104b2303a474c39107320c9c0f5816b95ce2b4c0b589c487a319849eb43cb8cc22822056c661015a282219dc69116d1062e03d8469088102b608f8661150a19943df865b0ca219241cc83910316159419180ad001e01f403d843b146a4ac410392cb03ca4bec5218b6d037e2aa2056c18b0aca0e641c88661150a159c191811f0cca1efc3dd87af0cae19441cf800507960f4426e844312ce48ec65680ad01560204678802d0a660afc51a86d513da30cc61b8bb116ce29bc4f786930676049447643d187961984542866309da10c41e846fb8d2a1a4c62343d18f7a1eec1cf839923a20f444f68029057e1c1c33743d1946a0e641c883230f7e1eec6198c3718521a4471a8e5c87970e641c88661150a0c8c3df865b074600bc1e581fb247200ac08c92fb146a2d9c5b7897d19762cca0c5c11f0cca198c27784eb0876003c1e8811f0cca198c277843b001e196c32b8649072219bc0c5849307f6081c21180630325062e331811f09d6146437d86d509de10ec2188661150a0e641c88327146a0e641d182610cca003c551865125a21efc32d8649072223a49588207074a062a474c3990746098432892d10cca003c33087bf0c9223a49dc80e50317066405b822925f62ccc5218b6f16ce1a140c548e987320e8c13086650f7a0e7c116824119360174020806125f626cc5ac8a4316d627545b88b67041e04942c0870d11d12e060278d0a9683098405847d18ce631ec5c0802f0cb6195c32483a307321f4422383d708422d042518079020e098405a47d18fa22d063dc87bf0d561a2c71c86670d621ef4328864907320e4471a872d04520c8c2eb89b48fa32d0470e87d10cb6192423c84a30856229c4758c1f1c721de412c869c983f1a2c9894b8196821f4470e87bf0f72196c3288475190211e43398d471702115412d868b183e2cfa640c7bf0f721aac345867317030e8c1cc82650f76351c71c825b08aa1de45c04b41968238c263dcdf70fa2196c32884710cae107470e8c7b089e19cc7004c7b87460e6463d826116ed31ee3df87bb19021a4c6424c1f84d61ab25a0cb410d8e38d25a0cb4118f6309460f4b418f7a1ee432b86491c6a2d0495a4df78f7e1ee432d864919da37dc34586ab2626128a70ec6731c3937de67693df0ce638e2676d3df1bee33b40f18cf299db4f7c6fb8e5b0ca219242e88e4b0cfa1efc3de86790b7633b26fbc3ff27da4fac36683fb0a6a19c47248e591b6237da9f6c6d127d70eac92b4c79888e31e49f053e984b239ca9f3c6cd0ae94bee12c92faa7cb1eec3dc86510c920e642e992770ee14f86725844f1c314f7e3a48679012e4f7c3a5867d27c14f8e32d8651256e0f4c0178474a7c31efc3de86510c92175c67653df8cf21efc3de87bb0cfa33e20fdc3a3073e07ea9eec025077d33ce6798e66a5b31eec3dc876b0eda169c187922c9b9734a46e592d91b4d4be615b8224981f00946074aa38cb6195c55151ef8ca2192426e85d099e719c473f4b4b804a47ba59fd2f908552c964c9867719e526d659f8b25119226d259fc7bf0f7a1eec5a588c90e9631cc63b8683167d2d2e3dd899319e61a0c5a5874d167533ce3de87bb19e61d346354c9787320e441934c3991921eec3dc8c38992b1eec3dc8c31192e1d3464a4c3998721d2c61b4e358ce219cc71a41e787320e449ee8e251cce19d40f38e64a7bb0e641c886710ce638d471c81e78642079a542c6d115094f6e0f580d8909b21341dd4b49804a2d229ecc233174d4f5e3df87b909221aaa430c86104994f56490885ca7a70c3c3b65321a642224a9e8c871054d4f3e0c48204a79b11e48f5485b90b6092a9e5c4ab27934c1444253c78b72136a60fc39f07320afc60f49358ade1cc247ac93511e94f1671c8e190802399a9e1c0250802303a9e0c31b184d326e1d1839f0482009c08380710166326c00753bf86021d129dec1e103ca0d1c0ac53bb8be6175a9dcd3b301d6039c22053b781d64eca9dac205040e046c98b4a8f961606f454753b386e6081a9d8c06d061206ea9d7c59b0b260fda6b5cd691ad6197a9d6c29102314eae1359272a753372c6e483a6a74f0ccc3c193a5a60a4afa9d1d1d91cd54e8622783bf085a13c42d384eca73f0b2c117539da45e092a9cdc26b05962f32951c03525454e5e27884e6a72b00e472f53898f96209c0e35381840a03d26a6cd4d1a960e9a262c4c50d894d362b8819287730ee444888ab085611e49a6923ea6ff16642b8537d834e05629bdc5e311114de6127824aa6df12fc1fc536d8632483a9b1c8ab08594d7e01192fd12554d762d384d887730ee41ff83fb269b14d49a6535b84b60242999c4d707fe4c0e29a83faa5f34ccc4584b4d969a08c290cc3191799475e1df84f109d939ae00c80350f8d397e3e3934b115635ea673c2a7017747fc3e540b78176001405b4c138da213b4275855126c128fe246932e91cf1dd43b583430f251b8e18c82a68c0f0c043a142898c0e339c368868b04b219d433886e32276475c22780251cd610b46f7889105960efc27885df26b614d414446e38ce219d4303868b04b2))) (q (ReplayFast.packedGroup 6 0x396a4b3c26b169923e6643814f1ce623e409f49518f7e1eec40d8b7d17261a445c8481b849e1efc3dd91d51035053e49a85bf0e92194432485d712a2053c3a4839907220c9c5924951829e1ef43dc80970cee33d236fc91f23b2092c34b8754829f24d43a4813f015a39740a78479247e14d44a88b551326111c64f84551aa200bc1ed84f123de259c727831f09aa23048ec891f0dbd259e09f83f9082634a491f85350f7a195c1d1839f07320e4426881e325ce145c4b38e65275249b46e5819d0e1e28324c9c951126a10b445887d5115a24844a887490ca219242eb899296ab254472e89350e92196c328864907320e442388e09089e0c9c2eb831f188125462df8934829f254449a87490ca2192445688b112421f540a785d11c9e16e44c9c31f0dbf39743a4839907221d5412586930646264a0a7c8b10faa229c46e8e5d027e1ef43dd81e31cca053c61286df1cc21de4029870b1999053e72e89350f7e1ef43dd865b0ca211c4704844f029e1c2c65c8cb30e9a1a4c12546df827e078c7328e5d015a1ef43dd8c251cc21de4029870b0e2e33a436f83f509e24f8a450c31f04991f460ce89f6827f228405687d1027e02b43e8865b0c92128c989868b1cce09e411882cb278237aa450cb5524a202b43e88e67135a325c4504b55815a1f4471289350f7e1ee423e86b104f2360a5a9c0171bdd23ee3dc8b570f762d543df86ad0d621a2c23c8b3f11f62d4c7394935926a02b43e88e3e936b48c41de49359c7e1efc3dc89350d5a1a2c725866704620b2c35880ad0f7a0e641c88df70ce239240f1872b1c763784191853507ea30e497a4935815a38fc6fb826b0f7a1ee4328864907320e443388e4903c638ec6f088f91c961744191831b136a0934114885f0e621cb490a85350cce136c50483f5187123e605686cd27d523d63de87b91269220663681bd153502b644080ad0f721eec330866311ea1db472588f91c921efc3de872d05961ab41358de116d70c6c5e648f5910219840568b87015a220464b87b90cc21efc355865b0c9202f425188f516d523e6056888111f12e1e9898d7696d7392447cc6711c7d23262b284ee910319843df87b90d5a09ac35584790cc64b64440844711f22cfc2158b6b27d222c409f87d5049a0c3c46489930cf23252440c6610f721efc35584790cc61ab413592d9170e2cfc21593e911621f541268b6b11012e1e33087b90f7e1aac23c86630d5a09ac96c80ad170e4fa45bd82490cda217c42b8e7b16d647cc902842f23ba16ec6db8e5b171304749224b878cc21efc3dc86ad04d61aac23c8b7f8b7e0c7c9164b7ba7c239ca440c30f119222025b5c0ad13592d9e3498b5c91031eec0a78caf0e9a22025acc1bf1555206e3df87bb10352d1e1d1839f07320e445a384551a86113c5a3ce0f08a2354a599c259089e303a598c027170d2a8e9028224950b1ef43dd8cb90d262dfa50bc02125f125f62dd84d892cf369c28b8e4e91f302b432d8651078611c247ac7b90f761984331876d061e1dac2d380ad0f7a1cac39681e30a6a0b2c71d920f1bc123a601283ba918b47fc1514877a3ea10b23bec7bf0f7a1eec65a8b470d0632e20f3d3d703cd02b656e866127ae02b229bc02d0967199490840ad8966198c05688e91c6a3892259c6610f7e1ee43568663015a23a447a82590c92195c05686630cc223a42b8826b10ee23143df87b90d56126423c88f91aae150429e85371b1e00ec124885910be215c3fa882911d6035c06c8967012e1a6c259877c92cf02b46ab87bd0f7212e43be8b9d0cee285a3becd0d0cc619843dd87b90f5e0d94927893d11c617c42f1877d03924f4c73f48f98f7219843df86ab0cc61eec5c58b8f11ea1a445bd84310ed62e243a58b3091eb19d473648778cc21efc3dc86ad0f761efc47a8b970f7a2e6c02980ad0cc619843dc86570c9209ac4748571171a1c3435584991b1e11e443b48f58ce604fa474c7bd0f72195c3248e14918b02b433093d71c4219cc727487780a600ec3de87bb04922e6c42c87f501b2035c33a867706ca187414584b911ea1afa41ac5bd25e920c613580f49047238434d43d18e921eec1d183990722110c03d832704ca20c44648834879701f407a43a583d600e40e5882302f502b605683cb11d210ec1e883a30732098424c83a50cca19441cc80b924b64b421d2c65107460e6401683a525a2098405b40ad879623a42d3866107a211e40568a8507320e4446280bd064e1244992826b146a0e8c1cc865b017a045432881e511f20e8c1cc82651b9e34f412d887691f300e491548c58cc20f2c0568a850cae19241d1839907220c9c13288f9093212446b98d871b2634dc2bc831f118a096c5b548f98f7219843df86ad0f7a1ee4331872d059619845428a35079609ac24c88f891d319841e883cb08f202b454286630f7a1ee432b86490886002403e84ef09224c942bc826b0e5a28d41658aa312cd0f461e58479015a198454286630f7e1ef43dc865b07a223a439682cb146a25f405e92b104d62a8a3fcc7f901b12a8e5518bcd1b752a8e12689ed90b21fd44d9c03927b525f647483d112cf1ef43dc86630e5a0b2c1e58499264a09ac47ccbcd1acd23a63308a8507220e641e88327015a192410283cb086610c422386630cb6195c32883a3073e15e427784e7000e) (q (ReplayFast.packedGroup 6 0x5463df87bd0f76078a0a5c0a7088e014c0af88f9029e04fc49a80ad0f7e1ef43dd8657073e052c2a2815116f6207c63c8e5b005e49b469983db0a2e36dc0ce81e394221a4450a415191f2052c1448934829714d40a7813f03f614e40a881e3029639fa0a8ce5b02a239620fdc14f0a6a07ec47c80a7193e185449a845308961ebc471893d0f3107ee6878d0d02a31ef43dc92ae829704fc05693ec8277195c32486d127cd029e52780530cb619440538471027623e43df87bd19662a140a787bb19722e0c68783a3073209940408c97188a0ccc1ac8e670f7a196c32884710f7e32cc47c8b83029e1ebc32b86b90d6e108c020814b127624fc3ed8bf5020a26ac0358069168a0bd4503414b8ce21e6a09dc14f027e02b43de8c8319da399a053c05302be23e40a7813f126a02b43df87bd0f76196c32886490722399c6fb813b07f2320c64e8c9908f211d43498b79014e127c4d382091b262cfc0628afc827704fc209813b049e325c0af8657073e49b40af8649072208140a780530f7a37ec51a8aed184e058c4fd413b992e014c47c813b146a1efc3de87bb18ee1a4c638413b80a61ef451a8b7081ff18741b2888880a704ec029815f029e196c32b86510c920e7c1c8814b01fe07ec23881510d8e1b242ba82e51cfe2dec16c4151815a1ef43dd86570ca21bf437f81510a5507ee09f80ad0f7a1eec32b8649073e0e6401883c5057e0fec37f86c70ae903fe10f813b029603fc3de87b90d9a4f9439640ff829e24d432d86570ca2192473d8e5b0ba203fc23885291c322dec27b85bb194d03fe47c814f126a196c3288031247200bc0fd8e6708ea207c07f877c843f04ec0af839f07220b9410f81fb045d087e1c8839f02be0b940a5821f00a623e432d865108e21a9c3858d228d4f194432b852902be19242ba82d91cb239dc5808ca502e2302a16cc70d0e1e30320a5c053029e04fc0f1814b0da20b620a5c13f03c6014c0a78a0f05b104ee0af8053043e04ec353814b149e053c3de87b9135a276c72d8a5310362a7c0a78e5b135a24d409f881b0a6a48fc23c89051bf5206e49a85bb11f2053c09f80ad0cb60e8c26d934119fa230423c844718f24764059881b022e20c41244a53829e396c49a813f0cae19242ba8e7f247e1c3423c934093b7325c0a7813f03c639fc387813f03c6053c47c87bf0f760e7c1c88a3505ca37ec6008bfd0d26309a454d29b0f3d1bee5458b05037a31020a5c13b043e22a409d86a70296087c37d89da941f02b49f5813e93b70e6432887bb0f7219241c88a0e8df7276c1d1839904ca196c328847511f224d4056839109c20c841ed8b470df51a9e09d821f0d4e293c45446fb8f7e1eec4a88a530df6310a529c7bf0f762a3c3498b07037a2a324a8cb69148e06f455548fb96b2291a454c14f1aba24d440f86510c92175c32d847511f20e8c1cc839104ca0c9c4a8825b153a070c5b446a78276087c0a7813f0f7e1ee4328864900f2293c64b85d71b2600e40f588a90cce1a9c91f86b10a6a09ac47d93e9153923ee0a787bd0f72093c1248859101e05ec165872d19e51a9e52786510c92175c35388fb029e093c11882cb1bf628d461348fb91f223ec5298a9d94362acc0e08aa894a71efc3dd824315d61a4c57748fb91f224d43df87bb11f62b0c3498ac0915324d447c814f027e02b43df87b90d5a2824135847901b21fd442c88a9049210ac127844718f2305a527c13f015a1eec3dc86510c920e641c893eb0da2283e19085d30ee1283626e85d2827704fc05686510c9204ec4ed93ed0ba5276e3dd87b907320e44190877082772b7432886490bae0e640f292d1029e087c47c87bb13b6283409d814b00f202746c981eb15721a54585413b829e24d43dd811d0276308472d8dfb1cf616ec1588bec941b276c32886490bae0e640f292d1029e087c47c89350d221a4c506814b023a308409e8e5b1cf616ec36b8b84941b01e404e8d9303d62aaa4edc6510c92175c1cc81e525a2053c10f88f90f7e1eec4ed8079013a364c0f58b29160e1a5c55a49db829e24d43df87bb13b633bc0a585bb023a396a4edc14f126a1efc0a5811d0276308472d8e7b0b761b645f44993820e01c24c2c691149d0b663858e7e829704fc1d5800e81ff1efc1cf83990daa1b6416480ff16be1a5c5e440ff8d221a4c5ad409796ce2f7a029c15f0c920e44029820505b1014e32d865111f22e0c2388475005e020404b80530d26053c09f83ab015a1ee432b83a3073e0e641c89287036e104c09183fb27c603fc0a2814b130a0cf42f881d5173224c43c186d925062d8a4c2d28314a50b6632d865111f22e0c2388475005e020404b80530d2604fc1d587b90f5e0e6416c92d1013a31540528abb13b62614007820d03d607b417c828b0fb204ec3ee8b63066e0e1a16cc65b0ca223e45c18471029e04fc05682d9184a264c506873527da39ea506c13f029e02b49f68e66932704fc0f1814f015a4fb473f42d980a6053c3dc86510c92174c420830f141a0b6436b8993126a196c32888f9170611c409f87b9248616ec1e08cd4941b24d447c8c9f02be04fc32b86490e1215d491f8479085622b48ff925f1bca15149a042d98ca219242e98053029e24d43dc82d90b76264e72c89930d9a396a16cca9d141e0be42c882d8932704fc0a780ad27d6) (ReplayFast.packedGroup 6 0x3504008812707792e6e0038219042a23dc4da81611a760644002821b017e010c69a8d1101da08a403b4b35800e086410a88f7136a058469d81910436085c0de8961166a27741148a3a936b23dc4c48d410022086c10b8c0d136a06f44b089dd1742000a4dacc0d11ee26246a080110436085c5cd896102ce049c69f89eb136a21c25cdc8f713ba30344c48d410022086c10c8b9d1a2201dc09f8b9a973b303447b8011173a059c05d8bc8981b004469c80291a222e740b381bd19ce34fa5e4c9eb1a7d2e864469205077a04a411249eb824a0a824eec21b043208cc02680771a2123de4c48d41000e086c10a8217043225544df89c702ce2e8469f89eb13ba08a403b89d11a2201140de8bc905c634ec606853507f635142a18d4b0d9e13ac27888f70022224c1de4c0d80224b4a5e4c219042e26fc10a89c7037a059c4f58d3f1792169c003839d071e356417281930a6a483c6a585650cea35120b3c007042a086416581911a76059c9788c0c82cf085410c816d02ce271a606c0070432085416581911a7626246a08011181a34440148d39027e271c5e4817113fe07f44fe812b23d130361d0839d000e086410a82cb032234ec421821504322a940b189d0981748141de822517bf13c415481569743001410d8215174107f632c865303f92f2610c8215138e2ebe0df8a00974309ac06280ed1a6904fe0938125027d2e7610d8217043225844df804d14762e6e59a82290432085c4df82151446001c0c88a6902c634ea59ac217042a288c10d8961000a2cd24c4c007000a086c10a8217043200ac01780311a7234444c48961144626fc0ce804d1a7628ec0c88229166b03b45d78a56931300ac0178d11131208cc5cd4989805600bc68880311a72001c002839d043608541cb8219173a06740928d3b03220afc4c48ac7166a08a40768ba1175f031469a4b9d805e00c45ce4b9b805e00c45cd82391a9d2e7669c839d072e086415f8d3f055e27825cdcd39073a0e5c10c89d1024a0afc59a4b97880e100469040e5898203925c9ceed1e26100477d42fb86060bec1174049901648c43e7813100920ef2506c5f30c3e2832133c5bd09b5098e131839504cd2e4603a806f0b2a132c1634911851612e435f457b85f216440d18911020515de2bd86450aed2e3e32e865908392e3617c8736971716f426c4b878b36164c1fd4b858bb2175c3108b838aba48fa5bec7330e5a155c3a34b7b89ae2de690e83bc96eb01e413a80ed06de08c25b8c07d09261102358d23f0d5e1ac4345876896cf4a2c9b786c496c70fe491f859508452d7e347928496b71a345acc49908812d5e2cb873e96ab0b7c1184b538a86135a5a6c2ff045d2d1e21183fa968b0ddc3188206967f130c947847681cb0a440728114966f10041dd4b258c461d9c3d64b078ee21dd43648792960b18b41b887ac95fb1aac56ec6b315830a4c3624abb87f248fc1d1c61f07452ad631593b2956716e49314a9fa7921e0a548c82b11612a3e07c8056951b09e41184a8b8bf60b1a542c56f0329298e03381ba94a71cb43998a4f8b2e1d1a3f5c7eb112d291620183ba946f0c240c84a35833a016250ac5b91ba52846310862709dd0e8e2ca83a2941f119c20882c6941318bc31886b2940f203446349db877e26b690e84d8935700c40aa49a78c56080a4bfc5931277189c16349358f461caa47cc6ad0d664a3411648f58b9e110a452c44f08550ad601282b4903f01e40838027166202cc40dc34b25a11efe35580e50d591ef618087468c0f1c9430347bb8b2e1d123dcc11f0ace1b3c27547af86161d1a3ccc2f30db21cda3b4c6290ed11df6079818f8c56063c1b782048ed30dc439487ac8e1f169418681ba8dd31ba4043808d12fd1ba6522808912c11ae62ca85a303291ade2d281b685734a5c98282b9063a1e0a353c1d7005a054a333c56f247d197e5d781a08cb716943a34657939e2cdc0938a368ca31ba41a4866b0d161e42324c1b1083601c22f7c5cf0da2110c00484ec8ba317d42fd84ec852f02e40598297022d144e32681d90a26056c0aa830524d9114e01c87f5101e0364923817a80a7014c95543d180a6304a1d3c05326c10e8e02987688733014c2f7432b80a64aca194c053258d0b1e029865e858b014c1d341e786520e241954181858e0e4c16240ad8302027a029c053015a1a3c3a481e687234bf41de433ba4462e9a123c3ff07e504ee12c8b52815b28d4056866700a64f5c09d8e2d0ce6397209dc3a30732098412c80ad0cce1efc3dc86ad04d6014c504849927ae04ec1cc8391048e215c42e88eb12420cec22387810d3a0c8c5ba874b16d90cee056866700a604ec3df839907222e0c1e885a70eaa0c8c19d8b6e878b169c23c8444873f220459142d997c627a40938a62843f06fc53e40ad80a60eb405681fb8d1a19aa0a8d1f909b1053e43982a48297009409fca91077904ee09d8e3900a61a349eb413b8ce6399a029ca4f029e014c6ec813f19e60b8c47a40a784b60922029c053014e1ef43dd813f02be05440a58ce9015a04ea053c151029623e4053805302be04fc05687bf0f7a1a44672813b82764faa0f1c61d06ca4b520a8c0a7088e014c0af88f9029e04fc49a80ad0f7a1eec32b86510c920e7c5bd881f18f200bc9368d3307b605440ce8db70a2e175c72d85bb1149))))) (q (q (q (ReplayFast.packedGroup 6 0x1af457581bf14f10c4e3a4864b071e0e7c3d687090ca60e5c3c8821b042a082c32e83a104321b144e0831315d2266463689f718d631a43d9833d05f2164414584b9173629b497f8bf503e207b418bc7d9039e0682189c21b042a082c1898317107e06f45908b2312e62ebc58f49c18436082c10b821914ee2a6c54c896513822a5c1898317175f1ecc17c8591051612e45fa8b9b9232240439b87790d792d3e0de85f1164520fe10a8217043227240de89c0873f194c1cb87490f22086c10a82170cba0e84420839f1736266441f828b173920fe10b8a770ca60e5c3a4879118da17c419e821515d218741b287b1041619741d0883f17ea24fc9278709169e2e763628c68969f082c10c89f70436266432c839d097222242c8874518d520fe10a8ae90c3a0d9410c89f7043626643d88659073a082c17582f905e22fec6358bb90f8231a425c8745148a1c243928c57249e317c2bf8b4e8f8319741d086c48ea3040c3ed87c08e9b058c175883f03fd0e7e10a82170ea21d341cf4b9b842a085c3a5821f843e2bba5a3c39707420982527c7a30e5a293c92a4b4187420e5c10b821b16812cd62fc92d0957b0fe491f83ff0a6a2dea552c5f9103529a612b822294b728145a34a578c3e15ca522c3070de61d1a28dc51b0a420b1a51dc2590495288e1718a8c940b0fec25e923e9407487c11347f98ff20932500c2670b7a4a424ffc825039527f622184bb0889278601583d493bb096c22a887693a31f2c40491ff0266271e0e082a4937f006452249b589e2056a4d4c6310f59268e01792a4934311a421f49898d1e239a4bfc411256d25ee25d86d10ba21b449a8897f09d925b627c84d892c3158c91f49558d1a111247bc2572412089c454c8091091214601391de835f06bc037484d800e02ca41ec21b0432009c038483b8a8a483a3c7c21b042a03ba32fc6590436197410c806f00ee00ac20e4391893203ca1c0c21b042a0de624980ee859310c40774235855e07f667f82a4833f00b40594167880600fa09fc2150432047c65440fd8cb2192c32e86531ad613e46bc4047804a213201fc21b042a085c10c8011000e2624023802d004e00fc4b0895512da03f409389a1027e07f4164413f843608544b6821912aa085c4b0839d072e0e841c781931346059468c8dbd027e08e49d440fd8436085401f821912aa085c4b08047004e00b44c48007002234546818d9b01fa0e440fe819f134236542f5858b03220de41c0821b042a25b410c8955042e2584105838f037a265432f89a90c3a07fc019816712f60bd411a833503421d7e991890c870320ec41e924b264607541c081a08cbf1ca4592437986f20dec32f81d48723086c10a896d042e2584164c1bf1349067e023802d004e3454008803f1312366c1648233045a09ac11a821b042a25b410c895502c2067c00380fd1a06085c4b0820b03fa26842f587c712f6476419a821d03aa2e641c3835704890b2610d821512da08644aa816102cd03f610d821512da08644aa8193134605946ca403f808e00b4013803f1a2a03f402680431312366c00881678436085c001934b240a111c0b3822281fb011c0168989007e009c68a80070022085410b8219137e271c0df8a01059217ac07e42c99b36085410c89fd077a07f444b81930fa600d46ca40fd808e00b401f89891b36086410a89c7042e26fc0df81bd13de0e4450082c90f1e1d7c07e8a0312622e64445478f8432085c4df8215138e06f44f78767872e0e3c19342c9873a0e5c32982190daa13dc1648da313c2173c36e878f14050e4610c8a01042a271c10b89bf0c96194c2eb87490ece1d7c5028a030c3a0d9444588a9105903f63a4875f1406011619e8782807f011c4c4803f0022001c0168027043208544e38217137e2ebc07e8219042a271c10b89bf11ee214409589fd03fa27fc4da89d1072205bc0228d18936b0e741d0824090a30e741cb821910a125ee00192050436085c9a58227088e059e12780b681fb347407e8167061e23dc6de92a3006a21c400187e500b208cc11782cb1bb60abc15048f78432085c4df839d042a0e5c0c981fd13fa04ac428c2bf13c1059e10c8215138e085c4df81bd13dd03f610c8215138e085c5d789be807f011c0138989000e004401f8d1d008606746de80fd055e376a07ec219042a064416592c51bb500fe0028007008e00b400888f702ce04944ee897b042a011c016839d072e00fc05f89b4807f013414382f501fa1fec3ff8851007e19cc11d49dd808e00b40b3812500220e7410a839712f605844dac2bf158d059e0088005000e011c016802711ee01341ce8217072e059c68d497b8436085c3e980032696225c9028447077a02dc094824f044d23de1ce8215042e0e5c10c813f144628ec47b8229032229a40b182bf042e296c1578db891ef085c10a8a23073a086c1cb80ed14ae03146b28167857e0abc52d40479312004410d8215042e350447b804712da288c4ee813f04360854023896d042e288c0b38ad511ee27745528229157a00140768d35018226246a080111a72085c10c87d30006225c605404791ee001c002821b042a08644da81611a7606445cd8b351a7200a46888033008e34d44bd822901d92cd600388f7136a058469d821704362e6c4b08d3f043208540c882cb166a0a9c43892311312) (ReplayFast.packedGroup 6 0xd744208a5514ce1a8437c8a7914f612e42bd804d045228e20b5c16b0cba0e840e88b9c83a7243c39d41d1843205ac4fb82eb18d6164417c8331042e29dc10d8999042a2ba4105839707420a2c25c81d303a20ce41308b6c83a708644fb821b1332085457481f103da0d841ae857b17462fec0268229167507460f984b9051622241c381d103a61f7498c87d903d606820f9c28b03ea07cc0f783870fba4c6418b42eb866205ac10c89f7042e086c4cc821515d203ec32c84b506260bd417582f116762fec5dc87c10df231a442084b90c3a1ebc10c89f7042e29dc10a8ae904161b5437986ef18ae22042f5858b153d0cc60b5865d07421edc5ce431382d6141425a8313043227dc10b8a770436266410a8ae901f619641ce820b070e4afc98c930506f62cec02686f518ae0cc43a3437b82d6141425a83130436266407d87c106f612e46344505842a2ba410b836506ba210437c8bfa896b085c0b58a77042a2ba41cb8653066a0cf45dc877f11010dee10c89f7042e29dc10a8ae90cb2082c1c392bf26324c143d7833118ae17ac2c58127111207bc0d043318daa1bb444085f10f050c4e10d899905161f04634416b81f6086c10a820b042e20fc0b581bd066225cc18986350c7e18e42c585850b222c5458c8b2106f616b442084b50b6e14145fa45b78cb2085417a82f1154e2b3437987ae896b19641ce8215127e24cc3ce87090e861b5437684b48b5b19641ce837f8e421d121bdc215042e0d4c1ac8ad90df22102189c21502d606f410d8973066220fc07d839d0416085c1cb8313154e013414382f506f621042d68b1f0f6e12e41bf835315b21be459086830b6e342c0828123024a1ffc56692a916721cea2dbc215042e0e5c1d08081010a09a454e437f85ea0a1c026838706fe1f742db45ad843608544b9820b0d3e1a8458680f3157e12b440e83551a021d421bdc83f05ea086c10a81bd12e60a1c026833104161ec41ac837f17ea0e1c0e7893f0fba041431b879e862708540b581bd043625cc41f80fb0416085c1cb86530b5a0c4c1bd82eb05f20bc456c8b21159a1f0458f84b90df2210438087090e4a2c6430a879d127a238c5a7877f8dde1e4a380c659073a1d1237cc659073a1c8c3a2431382d606f410a831306aa0d4c55f822915b10c4e0b581bd043608544b983130a0b0a2c28244b58f062c8a189c16b037a08541898acd107e086c4b9820b0b5a0cc44869323070e1f7437d87c1163e2e645fa88cd12660e5c32987010f261b5437c8b150bd6012a189c20b02d606f42d68331121a4c8c41f812506260692025c127034a12d4284804300964d2a380c16b037a03ec10a8217072e0e845a78b230e021d7e349826115391bee02784b7034a16de0e781048b5b08543db85058f822c7a189c21502d606f432e83a106261edc3628b1e862705ac10a81bd107e086c4b9804300961f4c463804f15f2010409282a90662196410582170cba2fd44868387119a4c8c5cc81a1096a1bec189927b16290c4e25a821b042a085c32e8653043213c42f58157096207540408d1708ee11d46af83b100fa0de42828d9d0a86136a0b5c83f073a086c10a820b042e0e5c32983a1043228b44b2835702d62a6c3c983130dde1bb452f8157152a0cbc17881290b16340c1bf8a3d0f822a5c145890d26460e7e42181a486ff0134143875f03490c4e3298397042e05ac54d87910f261b2410a8a2d06ae251441f865d07422a643628a9706261d6c1bf832f14be1bdc335437f842e086c4b2828b0b220be43da86d504162fd448c86770e750c4e10b816b1536194c1cb87910f261b24345877482d7085410b8a2d06ae20fc199816b15320be410b821b12ca082c32e83a10d8a2a5c14584b92492085c1d0865d0d8a19dc54b416b86661ecc10a8217145a0d5c10d8965107e03ec32c839d041619741d0816b10821b143a28747152e1c2436a828b0f3624e449f930517ea1e0c17885e914be1bcc54a416b8eee1964325839d071e05ac3d687430d161b243b9416b842a085c516883f01f60864391872114d6065c0b187a31bad03ee325838f0e920e7c3d683130e461c8407d831f042a086432983970e921e4410d820b042e19741d08ae9133231b453b89f718be2fec3d985f1067a161430b82eb06ba1b14634828b0972222207dc7490c960e3c3d687090ca60e5c3c88215041608642d685bd0b6e0dfc4e0821f0f6603ec0df8b9b02d62b9c2c2854d910e234c2a640fb8f66085410c81970436082c10b8a2112be299c53a816305d60d742c2854d1b9a2354467877f25fe21fc3f080fb03450dfe10a821717910c4e1cf8653072e1d243c88215042e0c4c1bf8bc9838607043a78a3286ff1d24325838f0f5a1c2410d821714f60dfc5e48b9b037e257c25c84ad14f21a7c5384bc99382164417c8653072e1d243c8821f0f6616dc2d6821b0416085c32e83a111c6245c36287370ef622245d781bf12be0a2c53c4baf843608544b5828b15d50dfe32983970e921e4410f89c10c960e3c3d68709175e0dfa53dc215042e2bb40df8a7a843f085410b821e975f086c10b8b9b037e0d844af8a5509721a8453c4b9b843608544b584b9095a2bac34f8ae29383085410b8219137a06fc4e2437f86fa0dec1bf85b70b5a085410582170cba0e842c888e3122e23fc36287370ef2)) (q (ReplayFast.packedGroup 6 0x4c2c22243d98cca0f624bdc5cf0df225ec2224a0f8be60b1a501c90f247d27061588225136f48144349202935316ec8fe4531954621a2297c5310c9a14ba4d0c7950ead264e16585350ded262618d895e92cb0c6405d920292bf09645018a3a928f0b2c39748d38f46234a4a2c3192405250e16586f692830c6490b48c980f6198c33088c9088524d6153875712230b2c3ca8732921f1aa4399490d88d60b1a47fc5d5009523de15888f5863a16f490b48ed84b24052472cfc10a02405a469c07b0b9e1be4464c46b131106e693681b9117316641fb488b876219ba440c15324e2056a43fc4f709f23f1a420c5a7108121f624888658882214e55d8444908700f42a1933a9083111c221483f8266477440ec1cd049e02e23a6c8c309b103fe3d880fe866708443a642b986660ae22f2c58b0bc90be610882f88843084c2104803803623da0f1c20d03c51f661d693b48f3f00945d0479b881e283a289c02d0a25014e0258052826f1ed409b4791867a23b233bc4bb0ced0bd614582f48f1f0074534477f823620ba324c0310c911d7e01389928eb719b49ab445d894e1172022c5f100891d462c88b8c86f301f41bc4701823e232237dc07b13411be634788f48bdf1a3c2f746f78d9a495237ac6cd12691bce2f8888a870301f41c046ef86ee26a232dc5a10f5d181e186865a8b2f165c30346b7861a1ada360c36b16491afe2d193b08d7b006420383bc8d3f0c240db469389820452341c3ab0cd51a0620088e88cef193c32a84bd07ae0f54328c66d0a59176e43e885285eb12e4080880305e917662ed86430bb118fe13982308c730b8c11846358b3a1d1a307c21105e24afa2f2c127034a142494f88168b6f1e7438487448b5b15bc1fd42f98b220be4993457b8ce21cea282c5f10f0d12d6368866a88430a2c25c86c086f74824403800286b306f452f4355842a08640038192866f01ec22143358f461dd2198c41d00e10cbe367856309dd0c5e24c89548627126422242f585161af2175c72905c9087e03e84990f1d07d6917824883a3107c01f416b80f21e3a07dc26b01d9012e32c839d043608541058217072e194c10c80fb02d6012c0e181c1136e25643e08a2f0f6e12e40e881f510820bd41ac87910f3e28cc49c929b0bc60ccc98287e10f06164436a8747146107d60e8821702d6012c0e1821b042a07044ac87c1145e12e43db894104160e5c32981f5043e244447f88e30bc6177c5198a290f221e4c3ad86e6843f05ac02581c3038207d40e88217043608544ac87c1145e12e43db80fb0cb20e7410583970ca6087c38487a30f2239c451985e306661a4c4428887153a4c1495487830daa1d1c51886830f3228646508a1e843f085c10a8659073a1d1433b8a3083eb085c10a8219136e16142c88a2b0b5a28c20e8c21702d6012c0e081c3042a25041cb865303a20ccc1978a33143e1e4c37b865083a3012c0b581c30382085410b860f1082183451386a9143a0d5410c89b70c1628ac2d68a3105f2086c4ac87c1145e12e4145820b0cee4922025c21b042a19741d081d112d60c4c3e0816b1382012c53d85910416085410b81d11442179417581f51082183c47188ff043625ac5758911042a07440b5804b14f619dc57541f58cba0e84362821503a20bac0b589c1009629ec2c882171442179410581f511c623fc5758baf0cee1afa0fac16b009629ec10a821703a2251c07d83970ca60e8430585b50c1a2b9c571869f15d61a8c18b81f50f2239c43af821e83eb1e8c0fa4317842a0fd42488adf0d0238f20fac6590c960e5c32985710af21b4408f877303ea13b2025c2eb042a07440b58217062e0cc4025860b0c1e2b9c2d6884085d708540e8865d07421edc1754331842a074410b8a2102d6270432c839d0b1616142c78ae515ce2b7c2d688410f822ebc19887450e8e291439286ed158a2b4c10f8337024a0bc41af88e48663085410d896b042e288432e86530102021c45c8ae0862f085410d896b0cba0e84189c4b905d5012e0b58215042e074451085e5041619741d088e3110a1904498924b253e29b497f804b05d71b14575404b82d6085410b81d11442179410d896b138203ec32c839d0516012c0f9c6d50e8d012e10a821b12d6085c51083970ca6011457787930dda1bbc5728ac505e20cd437d804a83a3086c10b816b037e257c3e08a79097208540f988410f62074430889c101f619641ce820b072e194c3cf893d05ea1e4410f85e311c6164453d82eb0e8d0bd61cb86530d162c1a175c6d512724c1449e820b042e178c3c188e3066e162c52c86f314e507ce10b816b037e19741d081f30d8a29e20f9c1d1042e05ac0df89c101f619641ce8215043207cc1758a7b0df216b4533819702c6375c3d1874485d7086c10b81bf12be295406284b905161edc30889c10416164417588e310ca09c2175c217072e194c2f18a7d05d61e420f9c1d103e605aa175c75b05d507ce10d8217037e257c25c87b70c22270410586a50d5229c406382eb03e629ec37c85ad14ce29d40b1858509fd07ce2c881f285d7085c4a183970ca6178c2ef8a7d14e607d6373879283e7086c10b895f09720a2c3db86590416197447187e10c8223fc9208a6d0d7e1214081868107ba01042108a6e83a3086c10b816b037e257c4e0821506fa0d940f881ed06c2) (q (ReplayFast.packedGroup 6 0x295c20e8911107a251e2e382c6826b001c004810f1c9604d405948e58ce635fc47249118236198c3398ae71fa2408c2a1831d122a244490748ed940e29a4004866108820cdc057821b09822a740038947049e02e46a38c67069e23b427087070e7a2b9a4a3c0090cc2110459d8337015e086c2608a9d0cc61984535867315ce394c809846b0e7a251a54ec621058e170c54d4a0794d219b46a980250012198419b85a7000e2a745ac824f017207346a8802509f225b41578a0702652a767dc84f915392d660128a6b167613e41578a551096089a057c007001202d4059834b015d29a6004866114d235ec5ac4e49801219845ac4e358ce645426e1c67321e929a653480070012198471a8d6f11163fa40c584691c9e04e419b8e4b0c42370a71acd7b14d238d47248139826a04e4226806913c1392653486610012110471a8e4f1c963922727c51d1c49392e003810f097a01c2724ca690012198422083370c4238d471e80071b870b1c1948523068b113405c834502ad22a601082b709f622a2534c6611b8629a48008d6f1f7a222c7f4846910fe20fc7fd4a6994d2198471a8e3d153621fe0c58469066e1884003887e9c7f106c1634e3d800e38ee0048b409c73222c7f64e359116354a718c6751fe938b6439892490ff170c270887f058e389620d89e094d3370c5358dc3111619847128469107e29a2712cdc30cc23fcc6bd883e93a31f4c4e888c709b1370e3308d7b020e001c00483371b86207a710d1f9142d22a609888a9142d38763398eee9c3319cc8a34e15807a150c51c4e0f9ac6190c3238645103e373c1e1841c9b9f041c0038dce9c1319cc83d4e018ce646526fdc673215d37de33990368e9b16ec3a64deb8ce641c26f2c6731e1137862dd84fb0e9937660038009020e09e4076862f040a0e241c682611a65374e2a193409b9f1d7c34fc69f00e50a36083800700120a345984d8f8fce363a3dfc0090cc21efa6dfc0091b7d208e41188909b970adc65c4dc38bf202ca6dfc1071ac618940774dbb806a36de8f392948f7f189431180f501de2b043df4da78a8a099a3f5c4f9004a08e402cc035033a101c35e87eb00b1364e00b80211d6d358e0048d6295bb19843d18add24a5363e01e8021080a08e451a4d87846647b26c1c24f01ee02d26bdc4690cdd20fe27d8021066e169c26c88bd100e48140038009056e20fa6bbc27923d535ce27c89da9ad719840c5866e9acf1af401a92fc9ac7041c8f580ef1abb0dcc10249db8932002433084450882169c22389da9aaf4d8c44848c38b76230c26a4d538ce63fba6a8c2591f89350e39e86f4815f4b440578d429a8f4b440528d438bf20cda69ec5930a5534de321864d0ae534ce05880b50c064b4252bc57314ae189c2224d29a046348e338902a9a1f18849dd4d0d8632480c434886d240a47641128cdb0499340e905923e9a03069c5a18ab5032133fe8098671203133d691891f31af623a2679d231242a33c699983bc99df15941fd4ced80f624341638487088133a60ec829699cb1114220861f11f9123e247890c868b04341a2826099ab0b041a38154997700b42cc859502aa02540384cb984b2479265ac3050b3249b2659c4070472052a657c217043602c2656c1cd039114c61198530995309646f74ca790e2480a3f4c7e91095329601e87ce8d0f009434340ff841a03fa64fc7790ea9326e47088469533198c54c4c99a41a135a64bc1d90171325618c88730fa605cc1534c87863200f4642c0bb0549320e201934a99030c6443b489980f60cdc22085a708f2136c44c83f298f7400427b8ffa98f30b8413b823098ab0c64623c259188b37bc620c2cb184d2e0e18c895e8eeb198c33087290eea1dac1a1c34324ed2436232890c9277123c5c148e594520b1a43fc07b08ca110426080b31037206c05a446b80f6138c2a9844308d624ea1b4c87f11c90d9e1b3836898730e241ca839305ca2992612c66318490d6661c8359143e0704566435983860d6261cca59177206fc5624417882e0fea612c551170e13aa0d4c1a70352061c1178c21a57208c260fc319054928c65189000927701ec22289fd1275305e5d983df176128de16d8a37045d0da61b482309827198413b823106e21aca606c7a30ed5302e11f822e97f71cd45de4bc9976e2b140b289de975f18941014ba185fe06da5cec1b513c52e6e10c821702a52e667ef86711fc92e3644b83be969f089442391d906320932115c2cb04552cee7ec8b398ce63f7a592c225118b2314424478d8bee1e32583c1cd01712b9e57390030ce23ff2573c6750ce64082570cd8d0cea35ba55fd22310e629da553c2b1056e3ee2551c2b114ed26b64d683bc8d0f481444688dd044a0ef434386e0953b3ee47ef896d08022de254dc673202525062dd894095331e8c3964a978b7610b253dc84b10e229de536822494eb198c397872d0b3218a42b94a71807a150c9794a55a462485452a4a6d84664e7c1514a6b9f7a19cc7e14a69a00219cc80f4a6785c618e42b7890f0ccd1ebe33182e30f461bdc117872d0ab61eba464c7a31191297e01188c7112e295626b83e50779291620a83f8947b17cc2fd844294731f4c4638902946716ec2174a3185623f62517c19b145700b40ac4a2980f612242328440944f05640cd8058943b15542754a1988f2) (ReplayFast.packedGroup 6 0x360c157878d1c9321c460f4d838ce64214488c31904b21e3441fc85f04950d1623480070689053e18c814e8f1b00ec3e744658ce6244423283dd0cc21e34724866d08d219fc01d883f00421f3c6c14e4988ca24443c686731c6338c48ad4e39863243f2718d0f51b1f0c6401082af12bd1e3633986750236057c3308c9b1a8606046c784692112412452b833705621ebc3c681e721160c643bc8bbe9b1f19cc08d90589b0733a48924d7b8042281a674c021055e29ea51ec2b723c9262601082af25ed24463398910868b12f4260867707aa04f4226413988d20cdc00380091312175409c8a3d03b20d124a3ce4f128d0bf611882fd0459244667483dd015e1264488827923da47dc6b9c299113135ae995886a9aa30c745004ce999d21b546b58d7b08f2354484f8a3ba7264372437d20310de28ea6a8c661066e169c01d854309b62a9c45f4ce999d213c401d8d5121be150c5a988bf1ad611e4553c1eb154d33a66a890df0076119400385430cc245746bd8ce89aa319d401d84650cc219b485790f522b6457c514854303d60c6412c8a010496458442c8add08f22a9a6a1d087193719b482c4c83804635ca235c46b20992bfe24c8fd08ab7421c08d90de88cb156c1ee846509f2009401d8ae68ab7156c01283dd08ca00ec33a867314ae1f1c8ec8aff0236427c63ec25918cf0c641254affa06e42241718ca895ef048c090455b804a19842ad833707ba11942a185a700764bca2adc55b1af52bce117939b0459242e165819b02f10f161e292f28ab7111c1ee8465007619840048af307fe100c200867507c20f94485802515ee4bcc2d385bd088a12542ad811b1b922bfc768455b9b4a40dc844908b121a1cf42ad4af7804a2bda607c2dd04612bfe330800700121f4c3e792f3118e212c2d384d7088a13c424a890d036201c403a80a50466055c154822495ef07ac3e28aa78fea203c5534af3888e0f74232803b004a4d2a50cc00914320fca573c7d314bd2a9e06c93ab02f5156e2ad86f49507198457e4131833604c2232c67f08ca02ba52bca5721b929a684f811b2091268600483ff0806100476f810723d61d7c07783730c4a05f4102446588ca00243308499122211143df89a094af046c8424a31a096046c85049a18cc20024222802509a2111c33a8673134226b601b8c8293433c8456e88fc9287150c97a4911893235da469cd7b0cfd2266116823105fa090241ec03d1d8d19fe72480ae88d7046c851413589ee26b2057c46b015e3ffc234867f1fd102be2358fd9026a3fec08e8fbd055e35bc00486630cc20cdc2208d470df202bc2d3862109c6170c534900509820b1c18e82a510da2b9c48f873d13421caa09ac46b107a19b47f48fff026a19fe223867e911f01c4411c06f07fe08cc60746858d361a145d3467f9ffa19ee12c84578cfe303c474867b104504d60048fd90cda3fa47ff888f1f7a046c7e680251ffa35bc0038661066e11042d38621026a3a8c4c48407047200d42e38a29058e115c26d88bf117a1f9c90280571b064a0222bc5350a8a350c80141358012198422083370c423f643368fe91ffe223c7de81351ade115c2e38899058d115e7de811b175e3f347ff8fe91ffa13446b68d710102001c00490050baa0c742ee864d03b217dc69b841d016602e4086824f0d8a115c469867f15e605bc63e48d3975e169c469891102de2bec3488afe92232bdc476c16d241d115e0128457269619fe33f8679174e239664d869a88af0c7433885a7004a115c46992f30a7214fc471893d11ca089c5d382ad0cf623cc54148e5908e212448f91ff0eae0a9c1af924e91a70ecc33f84d923f22e9a447c0250cc20abc27c888f12da169c2218447077e225c91192f6911f0abc45e920525ed20f62358fd90cc229a4800888b14623a8c7f4801708d23ff419b8d470472169c08d8225154e3f344258849242a47fc26d933d054614d44a1900288d711ac08e8a9b11a619b46a988d308d6046c08e883d088e119463388e50ce63aa47e88037080626fc2a1888f23b60fcc573847915b923963398d7f08ca2b9c56e8495121a22660d88910907b11ac08d8661107a19cc7548fd1006e100c2a1889888d7234c3368a5711da11ac7eb8fef1f763a847f68021055e08e408f82251f96363c422446b88d6234e469811d1536234c4458a69167635ec3308aa70236001c0048337088218842e3867311ca3f447f7851d0a8600f4674c3d507fe2262553c98908d23fcc7fb8ff1063a16f49018e2d193d262608e800700120cdc22086210baa193c67448d3911629a433186611a8e11a44c48aa71c72234c7184aa7911619845348d4708d23a8400b8ff3154e00dc7dd8fd709f627424c4c88b0cc229a46a384691d42005c7f98aa71fe23f5c4c48ff69a8f001c0048441015e130408b8297072a351a633c66d1aa62a6c012867320463f442de8a7096b300f49794a9d85c608ba52bca690cda354c534846b91da295c33990130b9e35fc331866115ce11ac37a86f109cd295e01286731f863f7c80e9023140f0abc4c448ed8cda354c3398b5904b2407241ec8ed023a2a6c004866108820cdc31088ed023a29a441e864d03621754488c6590c9a001c3308ae70e7a1e8c37a8a9911f208a45c8483d94d2198419b85a700121104476811b167604d408e86210cda)))) (q (q (ReplayFast.packedGroup 6 0xc646224e3f804a00f42a18e3f0ce6014451c919c9c7f00f40128e0984b20c649ce4df79bee047408d90d49bef41f408f90389a8f41cc08e91969937421408e91b094af19cc52b4b93a42a29ea52ad071023a465251ec673233925f62dd926510ab13dc4be483f8f461db2206c6731f2d02be01287d3112e22c4227842b07c223a2053c319011f096c125407383d6326a028c073081a014408f91f680a302bc0288073081a483412b801d014e198400380090bb6438c15b81cf1096234c40187f1101620a43c680370a02024c047812d088e03dc0cd84430882169c310921b063e378c7ee8edd21e6448424580710b8e38fa2edd09d0236411a206c0a700e6014405782b10bb6047c20682b10daa482c010831912be351a3f9c5010d0d176e05382b10bb6103600e8257044e21248ff8944814f01cc02880af014e483400e8257081a047c08e90a3205a19b40e7909f212e428422c84650fe6024a206c0511cca029e03980af014e20fc08f811d081a487400e8257046b0c6411a483f94aa029e0398051004a029c12b883f023e04746ea82af1bed20fe12b80251baa0abc3398287a1a6046c83d40a780e601440578b9280e70144057803d107e01cc143801d11a61f3c15b884b10be1e3c11980a7023a08b48f7904a814f1f3c42f822d04d6029c88d42879ed604747b78f3f04b202460108a3c80e720fc01e80af10aa0a1c00e87cf1096217c3c7823301220474039866d23ea44aa52fc6732245215642a883f807a02bc41f8a5f056221bc469c01d11a5297e41f803d1cb5234e12b91e4907f00f40578091023a20fc46986731c9d234e46991b31949234e425887111a6382450cc66d1efd234e4c48a5f0cda3d0241fc8d3004a329412b883e91a70094048811d015e19cc652884b11a502460288091143148ae8a9866d2371024601e8051004a176c652884b0ce602422edc051015e176a90ed02f0cda40ea906cf6b023e3d4a905d20b1eb6046c7a3520b823e047479e4b938ce63e7c08f8f5c80e701445c9801d07ba198400380092082073c87b87c7000609743f7920504464a04049808f04663b5c22380f7088201cc03784bd0b4610725c9c01d21ea19b488c811d2092449489182b7172547563178204a36700847a0866d1e9940ae902883c9c9f00746a182af1c9e19b45c991c29c9f00748ad8b9384ba479252ac051143319cc4dfd1b30cda4542048c025000622343e387ef07620f7400391b108b209749a589bf0122335c1ff8e4f1725176e3398f9e80a301448158a55015e370c3368dbb240e47dc08d8e67056e13ec401440d9ec219b47aa42879eca19b47b84051a3aa00f42a1902b0cc2001c337920b04ae00743e787c50f8e1f4c8f2884b23b61fbc463878f16a6286417784f10b0e0ffc1ea8447012212dc14380510ce610342ed823aa417295405792078ce63db28eac66d205629546e1502b94aa40ac08d91d523ef19cc84f51f5845a47be13580a6a3ab295442ac03d015e19cc7b69123003e000c12b87cf240a479442a82ef0f1d474615b912aa1c7095c8ee508985c637ba815ca55015e19cc8248f6d00363f2e27c8ae79f722b9a1bdc2b706f53f0e22c93749f83329441fc319107d3ee61f883e916f53c86790801f0036416a790cf7f00463d2a75fcebf003e006c82f4ebf9f0a008c7a84e7f84f223e273dc06f0e7201d273bc4f909ee4232451c8a3126139ce3d188f89c7b198400493750fa6111c463935d088529560578a55004a00744374e09928a3ec2437c6731efa19b418c8fab10de3ea26a3d0e31ebe0ac418c825703f92bfe90382a494ab1984004867314aa046c64892150f1a1f3c65283f109b6169c57f844499230c6442f88711b05295633980af0cc2002452a92150f1a1f3c1f884db0b4e111418c8c9104ae3112648c4991e69297e7a689891f61295642f884b11a6251e12b8901849223be66d878e91a73d244c48fa890ab23bc425867310a921fe1588a7a90ab1f4c00188970fda097422c82230d3623a44df8091050e324411d88551201119622c8b36868b13dc52a413989f2297a057c661015e19b42348e3d11a602f409c811d10fe351a09cc66108ca02bc33688d3017a39cc0c5834508d20cdc3108e3d0042005c70481390e9219cc7898947236d39ce2328e650cc202bc23483370b4e19b4469803b000e00243e787c710be209418c81c9039a4de405c4e71a1e6047472c4e6d839620a443848d387ba234a60fc2b3183d399e33990489ccb19cc88c40af815e19ba730c7cf14f5397613584790fed396e01289649cb300848204dbb8ce6449264dc54702f526860cd817492230abc11348fd84d6093241ec021055e089239ec6630e7a1caa3dfc0171b7519fe01b883c815f19cc330800907ba24440578499088a19fc23287bf088e446487a811f004a268484f803d26951efe3308a2909322a0c3ca8009088a1efc22384651936047447e8add1b7f19d48da4c9b88ca198400484451b7e326c6c7915a9b7f169c0128e59023e173c6df8e5b2116394c8e34e5b863a1d5c4918925246221cc47482a508060abc75f4e59a0f646c4729c2af1705393e11980f700e5360e4b3824c922311946c1811d0ce6454488c91b1004a24426c1c6731b0638c464d4d838ce600946c191230f1a392e12c884b10be338e6718ba69b07) (q (ReplayFast.packedGroup 6 0x41c32180b301da0d2c93f82048a7f0024083828d16ea03b48ea91ea878b355c1df423b804a0f1411d8a7b0a7e4b3c0c78e2b1fc14bde3e988c71162493229fc3c50476014488285bb0a7e13644638e2b992a36c229fc3c500a208ec2dd91051c4e38ac53d84f309ea36c429f8c95116210bc21684a726194bd62dd933f12d929ee53d83c500724bc63e992cf918e22c42dd924ca52f15a4943c49b247d29ee11d8051078a00e43e38825220a16ec464c1eb0632072a247c8c923190f1601283c514f6123c0c7823b201506be003823f035d29ee1e29287252e00e40f5823b09f241cc3e2880f0f8e20943e784f122220c6453d814703964ace15481cd09a6055c0cd8176a52308641cb8217073a0b040ab5287a5b20f124edc5c7123524ae6d5887c878b00941e2892b00a208ec8b8492b925608ec02889db1ffd24ae028823b12564a1c7ff43c5804a08ec0289171047601441e29104925713e483348638cfa1b8211dc863089e08ec495889111562a5a641c25919c5218e9488e4f19063f6c11d805121fe13e40118862a5234acc11d8039004613e494852b380a2393c11d8c8300724d7c87f4c8387621984941823b1c9e014493d8c831fb1358e330800910a50ee622783b899db21f4822497d8ce24422453cb9f093e15a46b1427d889e4aca11dc23b0cf609f2342c88d11d223ac902868484fb09f411d848f1c9e1efc76d927b109f4b1c7ed448f89a20ae213ec27d1c9e014487f8e4f00a249ec9438fd888af123c2e685c719d909f6268827d0476115c15cc15f154d09f67278051208508ee967844f004a16ec4be8a971352229c458803504b2481444688eb0faa21dc111822727ba1a74124827d05de13d415c884f04754b661d892d38cc24a0a967ce4f09a24b4c96752d580724d2a969c15f154e443a967ce4f259701448814863893e2af2419c863106535ce3a4831b0bb2079c153817115d11df65cf849f04f22a348f692c71ae61df2963cb9f093e09e454691ed0efa01ac1fc467b889e19ea95fc1cb02e20a9a95cc82703954ad61358452a5672a5c92188a707fe4d3a958c26b08f20362247c445091e110a955c1eb25254a96918921513ff27fc1df529780724a42429c38110a54a463e9928f918e225c678528d801248c490a8e3da7ba27fe42084d8831f00245cf8279151a127c0c780f4878b07ac01c83191c7a1f143e383c509a627fa553c6610012124443e923f0cba192c32c8ce515ba15d21e2c0390cc200241e28aa69c1300e470452878cc2001c0048279093223e460980f50c621f62941c0070012124443e84410ca619745a08476a4f7096493b4fbf851a08b222bc05120c20024338907704b2115c22c8f4524ee3efc24f827923da03c48f58c0f0532090293bc0250072000c3e3920523b2338a938c0390fa52dc62ab83fa882f155c20b485396e2124c4295265a12e046c82052638c9a1954238881ea4ab43cc08e9040a4a328241025247a21a047482252458c3e174a8f8c5bb23e13db684b811f21e53786850811f2235372e338915687cf19c48dd405180a219cc1f391229b77446c08e904a9aef13ec26c4ceb804614049ba4681889e25f2028c68100a20f9c92342b5a146047c88e40afa136047c88640518d0202bc33683e700a219cc15a4c09a136046c82242b5a21e427c892811b056a4122452c0211c291a061f388a50d0200843398b3ba23204748244681815e19b445286810ce600f41f39119023a372c82448a5807a0f9c1ee8543248a48749a088c708f211f43e98b3b003a005c3398f6d1aee3b7a340c3e71b750ad60108de107e20fbc9a040af87ce02bc6e182b5089e0f9c3308259114a1a0452b48a584b2113c01285bb19d610b2340c6811122476445588e10492302445252478ce6295e88c811f213d176e2ed811f023a40b215ac02507ce014484d811f02364434822910f09f210041de889123b209641248cdb056902be52b9245007a02ba922c3e700a248ee339910e9c1f08344714a5787ce370a51ec44716611bae3758a98928b494c56e86c32515120e3f0924109050f9e4a283e71c1e295c157923b09f625041f38051147948ee1f3923a94af25141f38a56a45f19cc82c50378ce64372643c8b511b5156e2ad811f0236415a2add0ad023a40ba143c287023e047481b43e7a7260f9a1f5c90307d610ba1f3cd8f128a156c1f38945190e046c6fd4c878ce6350a2adc66d0ce6156a4a2c945004232946744945928a321c3398c9a928b48bc64383e70ce625148e1523b87ce19cc8e1d15b0cda470a91cc26b263548be0288c87147948762a18902928b150c48188c710e62512905d3230349321e9c98c87007a0abc0108cb8990f19cc64351f58d6a494a8f7c17b03860a9a643c3e700a2350c08e89bf0a8636c48cf866d228d2b9e0118ae694ab0c6c12643e787ce29546438d8f1c1f19cc8f74dd99bb2383a8f7d1b1023e4372343c68710d146ce865811f232d41ee10782110259321e52a82af004a321a52ac3e700a2295471f83191bee009412c844f049649bc42f92310f9e0f8c1dd4e3f9c7e047408d90c69c7f41bc08f903294ab19cc1f38c9b007a02bc1f3805114a90f9e0288e3f055e13e41f38673128246721f3c4f9004a0f9c4c44e3f9c7e393c52b4f97a0e2046c8644e5b87da240a727c259004a) (ReplayFast.packedGroup 6 0x47408f903ca6d7436408d9080a6cb0b4c67b5363807207ac99fd33f0f954d862de831d257300e40f592b90f954c861fc923f07fe14d499088e8a6bf413c08d90a4a6af007c3e7534fa0ee046c867533f902205ea99dc68f08894cde32786470986175421f53338032359a64cc5451932497a6b9c1e91ae54cae192804a80b3008c02c53278d164b323efd24f03fe1f7c49f531b804613e455e52fba14e046c82852f989221a3443e923f0cd63394325865927cd4b6600692c322294a3624f90109f87007c7e152778b7e10b28d9c12b05491c0e38186ff0f1214aa272c00d09c94226227936a99db1b4492b4aa7839605b41534a35893e09e43588a8c8dfb00d451a43078e0a1bf418387ba88af1a3c22b40eba4ee18e407586670c5e4eca43ec68d10f913960fd84e51f291dde11d800d25850ee63bb83b8896b1a3c25a43b985521c1213ec56f0ac6048211dc05104fa0ee411d811b20ce0ee4028823b023609f40128c55208508ee028823b04fa42fc028827d0476393c84c495f92be046c08f906292bf42ec08e9030877309f402883b9220601441dc827d220a01441dc827d047642640118259211225f21dcc3b9023e09f4028866112be0abc8bd84f9154e4a347244aa7928245c233dc5bb089e0f121dcc27d047601444af90be84fb19ec11d83b9146219ec11d83b90bb60094330800700122a9c2598d9704fa33b2553c67b04760ee42ed84d123662a9c60451b38cf608ec1dc85db004a09f21dcc0250cf64c6c27c91b325b20ee497d52d9a36619ec89151b3a63613e40128abd09224c6c27c80250cf646cc55e847925a74bd488840eb8cce49dc0758638a3674c6c96c8123264e02f48d983b107724b4c33d92f8a64f4c6c1dc83b125a619ec3be8fdaa6374b6408f867b2636446a992c671223d46ce331856f24ee0b8c8d9531b8cf6047c6f18661001221f408f867b1c564432989d22324c54b6633d823b214219ec11d81230242134452b867b047636e4330800925b221f484d52d9804a19ec11d844f25b24cda97dcabd0922443a97cc67122294b663388563214924ae90289888cf72c1c495867b24ff0c642dd8db10a6a48fc23c8905275648b233dc23b1bee19ec14351b3968a1cca1dcc4f9077124ae72792d904764be43308007001246cc259892a85b70b6c60551b39c9e4b6411d92f924fe46ca97cc0070012432c2599072a5b30c648d9926310e60abc15251b38476393c96c91b2a56b1f5463e527f89a22a9a93bc2e30ade16b411786bf032d498e011925989f24a3a91ed069023a45f2815c53502f51b8e3e788710dc539b60e682969bb32a0c56e86290ae9373e91e869a9a6707ac18c87f89547111c00380091545342612c82489203095c2288cf51096217c4804aa3816a02e407b81cd01aa109c0e34823a44621cc5514685804a0ac4686428d84662bca11dc15f047604741468e6d0d0a448c8258fe11bb201448828d63222204746b1802507623b846998def10463dbc2288cf51a11208e1d880070a7e041c93184471b9e2e844114d33849e095c6998f6e9bb3009401a8407033a08e49774d33800e002469946858d0a38ac6ec4d338a7e041c9318d330162373c0ee841508e137666ec86851cda0a347dfc18f1fb538ae2278cf51c95376696c86859cda0a3411d811d02be014482191031fb209643df8ed91c5643fc6ec844f1ece1a148f188570fde211c6414e6d851a49ec7df91111cda009401c87c724ba1f3c42f884b03d6001c004939524ee251c223824f1ede02e405a81cd01ee051c12180d29f7f4b64736c28d00a249ec8824a35880e28d2466c2af06320a82146c28d04762334727818f023a3f14583c31914db0abc1528af310d208cc815495f804a394a466c11d004a00e40f580030f8a481493d895f107a08cc466495f804a00e43e281eb119a4b641199073004a000c9028ba7049e001c00483190f1e397c0a38f4b088e2c1a466c22f045a0b2c95a42b983aa20dc466428d84760474012815f00a20a3415c895f2306419c93f8319188a095c0288fff1dfe37647c6495f804a014422792fb1ca6419215cca6d04750a360af8a6d051a01447ff8e2b22e10a365368025023a0ae40af8051063209643df895f04960abc42b8fbd1d721a142238459051a3d0a715c661001209e424c88f9088a304c07a8623040929b608e802500a200e400187cb240a47fc9869067055e29b441e4ce98f9e33a215cc05120ca0abc18c895f230508ee736823b2236014488082b9221a38ac0c78fdc857308ec02882b922013e56248923e9cdb08ec97c8fbf1cda3e5492c9312893b15a424e923ea627063c80a5259804a00e43e7885f0f96209c0f5823b000e00249ca844708a20c6463381c5049e073405c8fa09f2b113c97d4e6d9f7e08ec7ca91971cda00e401287cb104e07ac33080090632072c2d392589f2b08ec0af930d0572401c63e82590f7e215c7838685088e116429f8f94a61b009470452fb98fa096434288569f7f08ec028917b004a4bec7fd8c7d04b21efc42b86851df64814223845904463e241198fbea5f7014411d927b22f54be6012823b18aa46c293fd32d0472212c41e4e6da32e358c80a4e2b804a113c9ca4d5780721f3a5bac5f70ba52a462168a91039529ee73682a6906320c4126428d800e00241468b31103e))) (q (ReplayFast.packedGroup 6 0x19ac36683451931210e0128b7a826b4b4c41d8843218602e409a868f23920a244684135a5a620ec05c823b026a47246b98c911ad6485442a4135804a20ec05c92d3047604d46b98d6aa18744bc86151c9a172046c830512f823641aa6b5d0c1023641a2468d0bf0236419a421c23b001a4b0c05c483b81721a2c468884309ee20ec05c823b001a326633a86730cd61b248e44c7b9ad6497a421c83b004a210a41dc00d047602e4942883b25a647c241dc0251075250601a92be9077002496988d1017208ec2688d73128213dc8c783190a8a0b4c41d93630b4e16ec63d831322e5250611d80b911a235cc4a0831919312506969918f056204d44a091749f7319c48c749d180124a92468c0b90476003494248238ce644a21f4c7cf1c9504be1078211025d09d6170827504610d161a28ca687cb113c43b40b987ca0fa405c882315ce4bea411c0b907d20f943398b0726411e467dc89d08be32e0c8c643e987ca00f405c823b001a009442187d30f9e13dc463884b10be48741f49133190644bc5b283f18cea44d21f4c03d0eed0f9601280b925a6442c0f6cc55231904d627b8823112e231c0048e3c817302e446881ed0b7a00949b78025063e16f409a826707ca0fc49a587c70dbe28c209ac025063e16f446088c7104a476448f87d30392284c3aa83e904b2095c3d981350f2107b618f85bd09a2057c2a1803d0242099c09188c1104a247c0e487550be219d40f648d1804a02e44688c90a6df13e44b693e7118d234690a87cf106f0fc41334531803e1f4a05cc53125a6002418f80b92086046c84c883709ee441c46891f1a2122356338910291a34b4c11d800d16ca441434693b121fe22c48f848378b7a2e2c94988c103d207ac4558fd904f203d423c8499125243fa298c31f017214c2419c83303a914c62de80250a622bcc62a8c91055a08cc41492150f9e07240e584d904ce4de430b84f509e61c742a788d511a220dc98281d503f21e3c3aa892110911c7638e871727a60a9a1dcd1ff12420a941dc875490770b4c41d40b98b7a4b4c0038009004613e44b688c1117a223405c83be86730c7490d41ef9182231c412936f0fa507b62de831f04ce280448a88c1118e07b40f7882523b21f4c92781c90496007c49c833924960752573c4f915cd4f9e7dc87d28173111c8ec8825063e486c0e4824b0dbe073412780b91f194f962de85bb22ed4f8e2de9176a5a71344969512fa25e1a3c88853e18ce24022975c299022d4b4e272814f27ae4b4c21285bb029e1394891815f029e139411d800d0ce244b40c792c3252e3f8489781e70bb2080c97553df84d622829eed11527b719c488752d3829e4b4a9ebc0091bdb37b443e9110a63744b43389122a5a71394518931b08f2124496953d39c5a1d5a993c5a7243540f628092dc829f2c1c0a746fd80461bf229fd1bb0ce246c20a7d03d0a7e009418c925f10e2053c33887cf00721df4809453f804a40f40a7853f19221f3c01c818f203140f60a7853f207a19c41435321a1c2046c84552bf8a8a0b4c3e592f3102247fc0bd81c324bd35ce0069326829f35cc0a7416d82da35426b9c02524fe35cc169854526c64afa97ccf11258e404295fc15f0476003400492f909ca063c8054d73a4fe00940af853f0476003400492f9031e403c01c8776829f053c6b952919716480690a8c909ae735cc004868d0922255422085a7088e4c826b9c4e51ae541ce01284f710464a3a6b9d27f1ae5114e0f584529ae7432c08d907295ef19c48474841855e2afa29fc84102be2bdc29f453186362bcc29882a4973b048c0af8041033a2e726a3c6591a8d14fe420815f0476003400492f90a7d351e32985292521340e00c9200957b07ac0e5453f804a14fa47bc873154d1dde3e78c908a7f1ddc2728d4709ca21040af8c91265a1f3c67a8f150072111c22890150a7e3e82453c5bb24cd1216416924109091dde012823b001a1ddc33586c70d9a21040af823b001a002497c927f114e13dc47b8965157a00e494648a7831e32446ab900c8eef009434687770bb221042728d031ae646a478585bd09ca46a418e815f03ce4a5c95f88a71f32098c12b8b6ca57f057c805820325d135ce2dd92f70b764b3c415887306322a9a681c84109ca340c6b991a89cd720948ff92be9ae716f418e80351cd61f2c979882523fe35cc0e54d038b76340a9e2c5b925ed4ee6228825710ed340e01a92f31cd614d46814cf189ee33c29dac31b19cd210601288409ca716e418d922c908303ac42084e521a921060758840829f0abc0a7484184760034729866b0d8e1b34004884111ee4be49da48f789ee23da9dad27f2199210600490eb09ee0ac455f88c7112e215426c93dd10824342729c0eb0d1a1394729414f829e498a93dc7d5259d04d62de813496f313dc5bc885491ff0e3c3298397064a23fa7dfc2b311e9394e93f90ca91cb239411140eb823603aa272c23b24f613947df8e5324f6002443e84912636378a93dce531f7e00940c793b124c64224886811f213649ec7ed53b18faa488c641539b85c604829cbc31d272b497c01c80baa113225c45890889ca700947298fbea5074e5c1de48c5918a20f27dfd395076238ac9418fbea72b38ac3468fbea6f316f418f826726df05bc0e54fbf9c9e302493d8fbea6d7124c91f503da6d6) (q (ReplayFast.packedGroup 6 0x34fc69d92f986324ae2969c3a1072e097a650cca100dd4ace1cb838f06411d9e3b3804a9a4f36d469892a31bad2e5e5cb8d270806388a955c01900463452952c21b042a4a3613c80eca4c7169c187804aa4a30e5c1c7924d8642012a447c21b0432223a913d21523e649328f7c51d134625fc163451d8a3a148c163409f8612027a8f5c5fb0a5947568ea81b68d63167c0cb429b84e608b414d86b0a3ab16642cf84ea8bfb164c2fe82c6a2eb0dbc0ca8202a25f14ac9ac852ca187051404f4e779cee4f8c8b64e778b7616fc8c0493f83be00a46b34821898e20841ca81149043029449f44cd86de18942fc82050ede39da14ec4cd053904be4108807025d3efe0bf800e9cef06240074e6b8bfe14b2716c07b0efd272e108820d1396270a288c51116bd342e17f8d0a992f01ec65782c7121a325a6e9c4fb1f7d373e13b8b549b5f373c1244d9989e205626b3c15302b217fc0f24d0b8b324c424e3c9c709b1339e80385bf203532ee65d85bb0b7a453a65dd1590b7e451264ac5f50862175a199c0c7066531ee913817a981b32c42ea4b758aee15d42ca83f896c703b48ea80f0927f180c0f2486790ce24fa14ec29d02292d7e36584ec951f168439f46f58dea1ef437b4a8b8d9614542754a398d16303251ac5f30b26187c1634a29863a0ee24bdc97b256d27f61a792d093a3114421649a193fa4b7c22243998746119c1cc844492f70f6c1d184ec929f18841634941a56e0f5c2c98a8a922712341fc48f388d20f5a476c5bd25710cce1ae8332917312f499b4465803e11923b6c593197517962f585e488431edc21041e38f62078a25ac3ad09691d6e1d68b5e8dd71a3c4bd4513823a144a371c02b129d16ce365875a89eb1a3451440498046012224ec5a31171017e012831900be329442f8543007a4bcc3e2880f10e236648f744938756477a0b9c10700f22e7c24f80ef23d618ac6ae416d8a8a0b4c63d405f804a017c0b9927f02d90cde5ba876c82db05b419b8c55234e374c805433782da31549638e2c82db31543be816d07560c64805927125864a3c3758c951ced05b60b6927126c24a3c931891320f105b60f384d10bb2057c19b901102da4a5c101433783ce13442ec815f093a09d4102816d07624be4946804107f22d8c2648a3482db16f418e816d15d205bc0b88ce6852745bc338917482e705cc02f81ef98aa45c20b9c3190b7605cc51c87c71cd61f2a0b9c5bb03de072c412886d11820a9c0b9890283df05bc476405f80be07bc149927124c64a3c01c92bf0f9647fc0019205017229dc27a80050b66315484742938762134405c815f05260cdc3388378866f31548124293875a04d403e849326d61a3c1fc8595266e15d421186430c3e214423b843e83df07bc01c92bf00be4d848c9868f0f9647fc05e8319054a0abc8358c95066d07be346921d00fa315402f83ad0172003c0f784f92316250472441ef83de274202fc05f1acd07be0f787d280bf1a341d680b92186017c01c927126c2342c00187cb24c648148ff829316ca13d40028a770b660c6462a86eb212116ce01c87c5101e13c40f58c9505520a7c4d044f5a4e2498c18c8c55192a36ac43e44f3880e08e454742938072000c90287c724ba13cc27a927124c607ac8398293059608c4117826b04661fdc0698ba7044a12b4156829f257232540a385b31b5e0214479429380721b8a02fc3b109a202e40af805f18aa12447ca853502da409c3d19253052623e2861c3b109a202e40af805f06f249c4931928f122631548424913863232521bccc552039017e235813500fa124c9b5849d04ea1a3c1fc8557040a4cdc211805f06f10cde3e591ff06320a9c16587c723b21f4c463937509b2135c22385a702e20cdc21e814708f208c413587f7048a023479841ef8632244c22384430b4e136494981ef11d9359e34690c3225e487468584f90632315464a90669a1700e43e2880f000648143e3925d24e2225c46381eb1ace4dd422384d909ae0ef42d38539095e10f423c87f701aa09ac13f822d046208cc165883d174e08940ba80890556342a90ecc551ffd44be62a9182a1871a3413a815f1f5b01f413c849924a203d2724ceff0052419a71ec3811c7926864d08158992b00e43e591ff102213c40f58c9485270a4c5b346eb8f4600e43e591ff0cc6198495c82a70b4e0b2c375876a9c7b01f443e416d8b7a20d40b692f29c5b469c4a08f0a9ba700e495f4d6b88fa374a64cc19b02b1325695c814725660a925c9c26b059648625bdc07b10f92b9e1d5882e93ff231c44b89fe92270efc4898c95112d274646388971c7925b624884d909ae169c29a885387fa255241dcaa70a611a0618e85bd255519ee716875488d70eb498b413580fa214a05cc96d13a204d496980b9004613e433d8ae721fd02e64b689d1026a20ec05c823b18121a046b9846a92db2dec573883b026a25b45bdd2d3026a02e4347800d04764a148f8496d8476003405c868f12d927464e88ae7026a20ec51849d1a5a604d4882496da50a19d49af4855a132046c82147918cea19cc7d643459f2219c47c541358f2204d401182af068a4b4c42a82af00462e0c8b847918f2204d242ac5bb172625b23c8c2af09f2008c3c84345826a0abc27c802301721a3c4e88e48826b02e43458135017208ec0068319004a) (ReplayFast.packedGroup 6 0x11941278d19056e4de48ee4157888e010c6de821b042e37142288b371a750136021804d1ac2278c1108dbd0daa196410b8653043220340ab8a610a5234ec08e801f17360efc014889725b63462406c9e3008608846de8d9500460efc44b80431b2a278c36a86590ca6088429989571b7a008c0268d61042a1f4c05f8a4a809b010c1108dbd13c6013400f8c2d077e225c40686d5143e36544b19208985b010c1108dbd009a2d2622c8dcc943f196410d8215042e194c10c81570a5204745cd80052519278e02182211b7a085c10c84f10a02055c6ca404d8086088436a8d3b14c2365415b804c9387010c69d8dbd004e059c68c404d80861b541108a611b2a196432985331b7a14044ab80790436085c10c89e3168e2d0405b8027088e34640268b488443010c50f8d61044234ec4c6c02f101301e45a04221808626341108d95138613c490488091092438a5bbc043042e012c52c85cf1b720c746eb4a1f808608846ca8963143d297687182572731287e02182211b2a008402189e7197237324f3c04304360864019803b1a321b8c6e049df842e086416c86d713cd270e50f80430442365410a82191b720acc9598a5d024e270c0de89de94bb085c52c8043063236e250fc98d25660854565821714ba06f45da498d808608846ca8963856636e24abc21b042e08644c68963024a255a4e3c319048908860218031173636e410c821702ae145c6e3800909e20ac45bb89c704420894127801d195e34ea4e3c215042e212c424921523fe13644e382a50386287a5bbc04304360864119806f1a3208e46e44a618cb2085c329821902ae00b4294811d173509a610d8217072e0e84226826894970adc5654a41808635a495c8dbc9303010c1ce839707420e3c68c93a9080e36f202bd3e300ad074604086590cba00bc0e844d5803a3512232c21b042e009c05940438086494220fcd9d039e35121aaca4b010e260209fc0250449010e2d380430436085c09f8de326d6107c040807b089a376c5a08355004e00b429a8d1b1b2e059c00884f91bbe13541c088c725b635920b3c6590cba0f740b3441f808604fc20f8ddb1482010c6ef8de3017211946a34a4180864fb49f3441f808634fc09f8257008634fc1cb839d042e0e8410c825f083e046c01889cd973627340aa441f80860e7410b83971b2e0afc0e78a41056e195c6f94167883e059a09fc043027e377c08f82150432064c2b38df494a30e5c1c785cf2499010e5288043027e047c10a821903220b8c9f44a518086047c10a82190326159c530499f8436085c3748a81133e02145bb4339867221c45284b37968e02da530c6730cea398a462c2af118926ae10b82190a2e26aa1e7c3cf09d90ce641485a70b9e1f3c01b8d151a220ce46984a5185460a9c187804b0b9e0abc18e8db4939f480c00b80ba826f23fc3ad936a808704dc021846591fe085410c82e3139e064209bc46500860f7432c864b042a08642b88355032e0b2c6a3811b00a204dc4f780b914a219d473a4a5193de194c32c852d0c96294415392a7061e366c025929907b529461cb838f10e248544ae8a5093df19d472b4137872e0e3c926804307ba086410a86590c9615c40cb8d4702360b2c1aa846502be0e5c1ce82c30ca61964296874307ba086c10a82170cba0e3c10c832114c2107403893d306322b7c6168c2b14de265461a89ef1762186c25685eb025604da530c64b0ca6174c2d3821b042e113418c839d072e0e841c782a710e220a490a8a511a9a486c6d14a5189b613642a08e7509f636ca4f2cd13080a35fa232c65711fe010c1ee84651a8e23fc232821504320b8c0c844658cb2046c0218051000e1b241ee864b073a086c10a865d0432107403889cf0ae21d140cb870305960aa415188712462279405c92ab1c9a394459b8465088e21346a549e58cea384a4e7c05114a1010e6d293ed2746273c02180b911fe29844f24da5939e4e8c05c80430cae37f26a3c6590c96085410c934c93cb384c3388e06939f4e8c10a82190322064c29a82cb2566012c2d3936c92f30abc6cd465794c223fa021d3a3042e0864021811b1a8e00c40aa8b9b09e20aa410a82190322064c165853525d9010e9d186590ca614b432b8d9d1b5a0e5c1ce82c304360e8410c82b1242e13dc6cd86e31a2a005c6d28241047225e44e782250086479a4ddc03325e5195e9d182af0cad25762d3924c8caf0e5c1ce82c30ca61964296821b042e0e8410c921709f213ec7088e2f0dc634bc4f289bb12ba0134120865693cb192c10d8215042e194c10c8127039e270c6aa81bf089a174c4f25217842a085c52e8acb037e06f490b53a39c3e4fb49f54a61999e1a3c9b548ff8c9623fa4f3ca61024e279a528c75b274526164c28a50a7df4b0c9ac53ed842a0864075856f0325151e2a185471cad4f4e9e98b971bf937d633a8df4a7d7395c3388e4ca7d338cc3388e22a7cf37d43388de8a61f47cc98753e38fce1f129ecc44710ed4f4e5cb8e07080a34729d1c11f26d5213610d8217001221329bcc04910954dbe01991e7250136266c485011abd4dae32586530ba649429acc64b0ca6175c3b35337856e08e432b4235804208d2990c0170f9e4cb40198d6096a30e5c1d08b5080ef009410d82192696000c1ff920527b201da51cc6cd14714c469d18a12a5f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1244079804d076e150c3bd8d6e876f03cc07d868f0886169c01f804d043608545ac8d6f09b623048ec80ed04d626aa01fc0f3007e213402192510b4e4bea01fc0f301f61a3c03d8b4108ca110432c865d084600fc2488b96811b02341db416783d6071493181d0811b086c10a8217011a2894042896e811b086c10a8217011a02244ac40f382ce03cc5a389250a6222c410a8217126e11444e8825711f524de10b82191c823f0c5ef88d2924b2d1c10b89251b3e39040e7845904b6291a492c53111620e5c1c7895d13a10b0e2d389d081e7059c10d821705862d1c05b8d490436085c05b8397071e249469a895d01e524960268397071e257495c48f78e8e1caa161c21b042e0c645a380b71a7d059e10d8217168e02dc161816725120c3c10a821708a2095c4a842c38436085c5a380b7009a08646a48257076e0584161416791ee4a9410d8217168e02dc0268035124a3444228825702cd249600288f704360864038877d171d23de02680391b0a013401c803d1ade35d49d89088911f00d401c8d12909b1dec69a480d8b7e4ae23bdc07d16b50b0e161895281e7086c10a87d3246a22c4135842f08f203ca1dbc21b042a085c5558a1b010e25a21c8c0d12469059e02682150432092c4eb8aab02ce217a191c25727321e3a161c217043226e404389d684cb36343388d7e844300a40aa420b863e385a0e8c03903d64e220cfcb9703a1059e0b087ce81f719641ce83970ca60e3c191816711fe03ec0cf82c30a660884132821704320c641058dad039e29cc4de812914b1082e18c8217041636d40e7850114e5099610b8e111b360acc18c81cf14b1088607d81670436085c1108e111a8202dc127939084434d640b386590ca6067c2998397073a0b0c07d88ff071e0c8c1db839100fa09941108d5484cb0edc021821b042e09921dbc21b042e34e46da80b70636093c1db4391a6b20e5c1c783230096169c021821b042e008c129807b04cb02dc4ab824f04ca349c18d83b684cb212c42f91dd142639e2129c04325f634d2110c2651ab5067e07d822111fe0ebc0b38397071e0c8c9ac8253033e35546ad831b00962494126826b0722329a0cfc21b042e01ec0cf425381f608840b382531c2217be12b939084a723fc1cb838f0646094c73c831904ae0eda129d35911fe0e5c1c78323003e01341d7804b0b4e0c6495c820b1b2201f41c0882f1c6e34c401e89ce8417007c026804b0b4e086440683b711ee4ae43d9877b04a61d5c105882926ae07240e58161011a27c2105c04d0416217c438824d255a0d8c166893681f70e5c1c783230096169c026821b042a376c6fc9359111e0c7c00f92b91aca01f41c08ddf007a4d5c42f80fb049908860b38397071e0c8c025839d109a23fc08e84e309c20b0c2f789791be637e469f8d970a020c7c1108c3c92f3013410a8219063225e45e482b11b5925e6026821504320c641578bc88bdf0e5c1ce88ff023a0b0c1c783230096138c02682150432376c7088d9b06320acc5e44265863614041598bb482cf23fc2f78397071e0c8c9ac8265111e0c6410d821702ce350403d80b70166093c9c7802d12f1059e02585a7009a086c10b89971ab601ec4ab80b31a62059c0088e3725720e046c84997875e012c10d8217076e093c05b8925049a09ac1c8898190e2258e93992ac8723169c026821b042a20a455e83911a692496026804b0b4e217c42e882923fe2af45538d350f9e01f493443b7809a012c2d382191426309c42f885d105247fc0e58aa702c605c43e789f113ea0edc26e89f2911f4d64026821b042e376c6fc8d3f00f602dc4ab824f2622346a132d359072e0e3c191804b0b4e01341328ddb1bf2007c18f92b91aca0e046ef803d0f9e217c32bc2571425099618c8265111e195a47bc923124a20a43ea88730392092c553808b81161f3a447c08125a509969ac831904c920363aa8923124a20a447b935684cb012c2d3801f01020e5c1d08265101a095c02692b91b0a0e047e08e28901b116412d8b688caf013410a82191c1a096c6138aa902c627522f7c84d023a17bc11d8ddb1a8238344bc801d170517be9ac86cb075e07ea110c21b042e265c0438a7280ef149c1ed404d809a010c6e28077088e086c10b8b47016e34ec22a8dcc809b203402182211a7601dc223804d1ba20e741cb838f1b72195c0ab85150bde365419282bf039e0abc5bb4657808601346e88657101b010c1108d3b00ee2d246de422180ee111c021821b042e020403d80b308ca02dc2268d19049e270c6e083812642212c9408dc880ef010c1108dc50d1a010c4b18d3b0442371432e8653130235844f18dbd101a345c68c80770076223c6e08005092211dc220480d8086258c40649e3808601346e8866d044237141d6866b0d96195a447c0430066279c68c888f1b7926ae12b82489303010c110821f1b89258e02182211b8a086c10b8081089a01ec6de802512ae34645a089c31b820e046b0803313024d2a4abc02716810886021804d1ba2086c10b8425168e08844ab80b70d1619743298ccf08e1255e4ab80431b724acc02585a71901255e021880d84ae34ea110c42526b1055e08e89aa809b013436a839d072e0b02026c221009a010c6de8157169234ea0abc221009a055c223804313c636f436a821b042e298403d80b71b2a) (ReplayFast.packedGroup 6 0x11346a280fd009a085401c816b1ade197c03e80ed04ae34b205bc0b7043e025c05b803f042e086c22680f302c219d4026803901fa04dc0ab8e1f257e377a0b0c04d01e607ac01f8217043602dc226808d0cb2010c32580970af203f410a8e331ab2059c0b081570a8e25c4043808516062d4455840f3811a099205bc08d012e02dc079844702c62b840268097011a03f493888b10416391c719847d0855082e07e804d0072025c3e7887102ce49c445886751c3610b40e0925f1bbd058e4c6803e82c303f46ac8d8d1b66073c0b340b7807e05840ab804d041600f404680b70a2a13c433a8d591cea03f41bd8db282c302dc2788097011a1964021864b0af203f402682150ca608642e981631c66387c70d8545118616ec50581611631058e046804d0a8e00f407e87cb2426135c4f740b7809a023432c80430c96025c2bc80b702c603f410582531c8e385472b42538cea082e04b808d27d1058e36884e6826f025c07e841f02ce35ba05bc08d0cb2010c32580970af2194c01f83a9257a174c05b866d00a238a46ef93931c5d02de01f865d0ca611d40b14097871e010c046839d05ca086401f821b0dc60e84532408d807e1964325821b042e194c09b866d012e082c046815700a2138c37a85d7089a3e546a28ddf1c5e367418c8a5c811b082c04b85a70742197401f81370d8a19641ce866d0e8e198c33080fd0752192c10d82170ca6086404686e3005601c4007806f07862d1c1e380b709d6094c2eb843b15061abc3ca876904d6098469f826984ae37ba130c26106322182130c03f0cda03f40268e371cf200f44b242538cc21e8c54c82290d59082e04b83a10cba00fc09b86c50cda010c32c864b0ca623fc2e992530dea12442b94097872e194c01f81370cda1e4c1c7804b14720c92046c03f026e0e741d0824123da0e5c33682c1041619643a3866301fa0134325821b042e194c2d380970dea13ac39785d7079a0f1c165844d04d20fec1648253011a267c0f589e4812f00fc09b866d09ba0c4c33086630ac60e741d082410cba1b141cb86530f2619643a382c1071e0c8413082cd012e20fc73c409781fa0ac404b8b831b55025e0268659042e08644ef82d9173a025c6954313873a0e8412083970582085c10c8d1b1bd237cc99b8d96859b00fc10b821b0c96194c3a485d7089a0b3471785ef1a890b3601f82170436192c32985d7089a03f49cf8338859303f47178ddf1c46348415882391649082e01f80311735067e00383ce826f00fc1d481370d9e19ac346803f07524fba0b5c04d007a00d46904163800e13841ed40fd81fa004471d801101fa00fc10b821b089a03cc1d480430cb2192c329821902d6058c371807107860f049ac9251257a4b0c2bc416b802200fc1ce8217072e08644e64163802e008468a40fd807e086c10c801d002e353c68886e30ce6135207dc7f727564d8a01fc0fb02c6194c32e803f08ee01ec4ab8659168e192c10592ab033e0e040b5844726960ffc3e2880f0f8e49749ba8caf000e013416480fd1abe07ac1fc82cd08f2013c06a40fd87fe058c1c080fb009a067416681eb01fa3622166c3ff009a4c0c0bb40fd89e2058c1c0803f01fa2d7c21883f8859300fc22381630cb203ec5a3864b0cba194c23b820b00f6255c955819f070205ac9ba84f10f8a203c6578007009a34546898ceb09f207ac0b38d2f1a4a049c36581770a6a13aa0cfc163007e03ec5a3865d0ca611dc03d8957033e32ba12fc31f1579082e0168c9682d7223c02641638ca61974238803e81f703ec02682cd1a82058c6b48079007e082c5a38caf004e347401a816b08f2380c198844704bd082e1668d4102c635a403c820b05921a3c18942c98ece082e0b18d69059a350403c803f0436085416441638662058c70280bd0416013401c8331007e111c8fe8e0286630edc1988d68876f004416688091a810cc601f8447009a07ac0108d9b0662380c1db8a9086630cc400b8d1c8663058c7028219042e004408e81550a322e6c1668d4100f632bc10d8ca084172904187820b0b9e012a166c6530cba4c7c01f4163859a194c32e803f02c602042398429070237f41988a7100990cc6329865d007e020423983810cb2086c10c801306623472214c163003a29041dbc3191bb50b36008803f02c6111c1668d6902ce073c6cd80291a3a095c68b42cd8022194c32e803f02c60204239804d070229c46fe425fa3f610a20b1c16309a24daa0b1cd41076e097c025830f09a2013410d8215042e0e5c32982190f82058c4e48973145a2c7c25c828b020a1ff4925846502461bcc59187930daa376c53d9293059a1792232c217042a28b410c89c90cb2194c6cd852b024e2c520b1c1631ad207ac02643b782c6097c025830f002e29020b1c25f00960c3c268804d00861964325821504320e046fe85730a86282c58c8163241e376a12fc25f00f600445a0425f807e10c412f816b1ad1097e01f8431009a00e497985350a8648fc6fe403f968e00fa0b3c04d00721f2c4138166807f00fc0798d411bb6086c10a8217072e0e3c12b8321063221d44a8403f804a00fa079c21b042e2cda01fc04d072e0e8401f808101e607ac12f808c81f7169c92840f381f603cc02683b700fa29446bc805f1ac90ede07d80f30df20edc3bd8d78876f03cc07d868f0882)) (q (ReplayFast.packedGroup 6 0x4dc5a284cb017a266c141808902010e7e1a08393072a084c108899b13f2132c08c85a303ae06ea046c341069e31cc0348c430bda0d2c3d9860908e624c41cf8c610c4e18ac04644738c8a0d041a78c7306962dbc0348c430d2e17b41a38bbb07260cb43c388d70daa1d1c63844718c8a191c3218157065231d4218c74b18d10e7e3048c730bda1ecc982839f18d218943108aeb189e08342538884873f31cc3d985ed12620e7c63a892725364c14322860916de1a5c2d387710e9639bc44284a7189e18bc57583650f3a1c2438d870d17fa4efc638439f8c8a1824323864302ae18c4046cc4f15d6129c707406986820d3c63987b306962dbc1a38bbb07260cb430184c308e61b9430486450bca31a42f1808d0cb2316424186eb102e0e7c63084d308e21d2c63a81570c62313c575820d0bfa221432f84ad167a266c17783c9008201a421889f888e3178c26186030f06170449684251196140c1d88470873f120c046865906820d3c63986e50bca31a42f186450c1211cc30187b306962dbc1a38bbb07260cb4313862b0c52313c5758c75041a0d942fe874b0cbe1e0c59e839f1265120e0468341069e31cc37285e518d2178c322860908e60e4c196858518c218ac3148aeb18ea0d943a58783124e4a6c2db439f85de0a045fa408d8dca180c1a0839318e202342c485830b22316463089f90782430c2b081451a7902361a08c710682120c62c83c1069e31cc37285e518d2178c32284730986180c196927d083a010404689f90de224b41cf46f186820d1c5dd82f30c8a0e4c1c492a926461cdc0d181a50e12057c091852b0aba0b94630871517f9120e1a0834717760d3c63986e50bca31a423984c306962dbc19686eb04390e7e2418782843b0bcc1c98395043a2cf4120806d13f204a41cf46eb8bc6191430486030f664c1494f87830e9631d40ab86310c52313c5758c610bfa134c23b83b10a051b9623984c30c060d2c1a08b6f069e31cc1a38bbb065a04dc2be85a30b3616544fc8c5918c20bc409485e9043a2cf41cf9305253e1e0c283874909a2134c32ec5d518d10e7e1c98395102e0e7a2f2c341041631842c28603069e31cc3d9834b16de0d1c5dd83930c12191431186250c4231d45758c4f041a0d942f28c590bd217f432e8c710c0a197e261865b0e8a1b1c3f187048cbb16141a0834f18e61ecc1a58b6f068e2eec19682f30e1a1e6448b891911c62fd4256828113362cf403583c88cb3180c261859b026e0f041a0894d0726179423886590dca1bc40fd45c18bc61e0c45185c08cb314cc29486590e8511ce261860306820d3c639834717760e4c36a86d90dba31c462c859d0e860f0423981370a6614a432cc13d0d9e157c277465386820d1c5dd832d06962dbc621834f18e60104329899b00d61812329c6970bda0a0c04481050ffa4c143c388d70daa31c4325c21d0cb62cf22c2c34b06822dbc1a38bbb072615f42bf85810b0a316461989f9028a06ec31ac06d0c0b087459e448386821d2c63a834b16de178c3d985a7072618c4575820d0c5a313c3148c610c8a18243d4874518e2160c2fe863b084a025c410899b018e12b424145fd841a0204052899b0506031c2569308811b0d3c1a38393028a06dc2958533023e0c943658b950dfe02343a245e58c06130c09b83c108e211dc2e481d70a5511ce30184c3026e0f04299852903ae1724239454789760ca2298ca8307b514761548d988a37096c48e874f0495138e2d084bd026d135631486aa891b429415890e888033b5c2008ed8880b101420390ee88eb22d449744658c4e18a43594457891a04da0fac257003a07d2226d175040d0dde37783770ace081221dc85f105207221e8c3d1055e0adc89243d187a2421a218c129034910a621482af23a110a682582b12119107e82882b121290f461589048879f0c7c18c8f74807f04740188517007d0f3644b9223112247644a3409b801200140d3815301360d2c49f400b8016495a1e3c07d00f63cda1dbc0510cd50196171856f075648fc1fd8231045e003c0328a5b0b421aa439843a78236069c0c943a3863e21821d0c23d047e03f21cec60513f90e667858f0d27263b6a1cbc3c706160fea19ac6cd0d160cd21c8c62707ae12ec18b438f89d6343c27743818d96145401f437b8f92092a19cc47d142900fe01f84ea866312f426492528657171c09b43258cc61c042b280f2807f00fc4bd4317807e2502189c03f0a390c2e01f85fc85b300fc8f742cd807e2682164c03f14690b1e01f8398858b00fc4324265807e115a130c03f0dd5094e01f890c843f00fc5bd421b807e21f210cc03f0a35085e01f8aba842b00fc5c8420b807e0e8a0b5c03f0f35059e01f83d082c700fc1d34161807e0caa0abc03f25bd04de01f82c681fb00fc16240f3807e48fc3108a0509d6309450740b785c608bc397830b0de218d204bc07d062d023601f85f30a56158c502894f247d01362098cee80970ea43368b6480871f4c4588391085d00fe32583970ca60e3c05b803f0bae4caa01fc0b7012e023407e803f009a086c10b8397071e11340218e7d1c66356401e87c7104a03cc0ab8db3064e012c18f932681e702dc47f4043807e085c10d844d016e025c07e804d00860e3c33a8e3701e61f4c463868d1f5a04dc0ab8da71c3d03ce01f82170436) (q (ReplayFast.packedGroup 6 0x16740a681030fba084c3d9837f18ea1eec3928bfd05d20d7c1c3414d809e120c2c24129896e084c3d98393065a178c47188db0c8224f4498894925fe04a40a08c71029a31841bf8c750e961e0c36a87430b2e1c245fe835f0f3905363d98213096e178c3f088cf11b622ec471893107260cb41c483df029a07cc3c1414d8e921d2c63a87ad0e1215242dc847e82831ecc4718931122e0cb41c482f30db21e6444487830e121e5c3a487ad18e904a662c84b70b3e164c4fc8c6105e2013c0d183df02d24dd420440ab896e084c63987b3097604dc2cf859d0b2627e46388c610db202ac63485e311c6245c38887508203180c30480c5189e12ec09b859318c2182c0558c68818b1824309861b0c1a31845758c6903c228340a687d881530d041a58b6f011a0224621860300d230cc25b828304260d3c63987b3068e2eec19683890bd204a44fc8101024603140a081f91262238c30480a903561664102818398c2185c57540a98c120e4c1c480a9026e02f425d8103189e0104309861b24da31840c28aea82830d041a58b6f04ba0232094c2f1009e04a40d28817260a09740fc410186820d2c5b7808d0112310c301808103c102ae25d92ba811b0d040348c33096e0d2c5b7828304260d3c63987b3068e2eec196808d0ffa1ffc3ee87db260a4aa40a08183015631642f486dd03f2236c3c186970c121d246218603036e313c25d8137020227e42d28c7105e619f439d4101825204020dbc6090c26186c30c860d18c22bac63a8c6906ee17520c1c393065a15f42c0858f18c227e40db8669030a2ff457582e906ba0e1a0bec165034502ae2ff8141011a1ffc99187fd260a1f6c1a08069186612dc1a58b6f04260d3c63987b3068e2eec196838903c205f40c188db0c12164434b8c43013a02ac0bf839f0b1a04da2c8c2b70f0d163630482530976313c309860d0a0f31845068c68830717fc0a081e1011a1ffc44f93230ff6233c3ee834100d230cc25b834b16de0a0c109834f18e61ecc1a38bbb07260cb41c486330bc617b46348c43013a02ac0bf8387073e151c62785850306134426e8c6107be141a2c2c041009e06ec4fc450787260e242a4854b0e120b540af82e517f90e7e322859f0b2627e4630804f034605940af820515d5060e2ff85470a56313c1d8846d08120b241ef8c6082ff253417482f105e62ff44fc8c711f7e1ada0bec5ff0282078404687db0fba0d040348c33096e0d2c5b7828304260d3c63987b3129a0d1c5dd8393065a04044fc859f037606dc3b7817d070e0ba45fe81830cd205fc5758c61001e185c04e88db043b17b4621417d811a1f6c1a08069186612dc109834f18e61ecc0be860911b6178c63486230c4a31d41b28aea82fb0e4c1a08347177601a4619834b16de0a0c08089f90282167c0dd85ff0ede07841a78c73129a04dc0be85e30bda31a4621809d04a6003c27085d282fb0e4c1a08347177601a4619834b16de0a0c08089f9028206ec0db876f03c202343fe88b3260a1f6c25b821301ee0d3c63987b3065a0e2446d817d1886207c267869708be11e47e2878504de2dfa0bec94d013a12ec05480ef02fa003a080c4b702010506046834100d230cc25b834b16de0a0c1a78c73068e2eec196812303b6031462c814513f2163c080c2f1170103163fe929f260a1f6c25b82130f66161c2f486dd0a0e236c3c184d10c121d242d8865c811b0d040348c33096e0d2c5b78283069e31cc082804f13f203140eb8141028a087462c808d188503161a0834717760d3c639858518e20bcc0348c330b1a12dc1a58b6f0506041402789f90082040405e8393065a0e240dd86450b3e31642f4839f186612dc06380c501fe313c5d285898d5231d210ec60306820d1c5dd834f18e6161463886d905e601a4619858d096e0d2c5b78283020a013c4fc810104261ecc1c4812303ae051462c87070bd208742c4860911c6221448b929f0e76101c2844589817a04dc10381ab15d607ac7b0421d817a08722c2c34100d230cc25b834b16de0a0c082804f13f2010408080bd04260d3c63987b3068e2eec1c485a50e1e048c0eb814103b6051462c85870bd21b740468c430152221494f8509076211dc10ec6470976081c62780c715d502a63048137040e12ec575861b189d0236223869707660f547bf406986960d045b7834f18e60d1c5dd8393065a0e240348c430bda1a5c046863d0ca602a432384bd0996313c4cd82830112087463885850ffa11cc0804585a60a1e1c36a864a88e702f4063839f840e2baa1bfc39306fd08762be85890b2231644fc8145037502a61a0808d0b0a3184034863d0ca615f41a78c7306962dbc6218697072a0774313861f0c52313c6348c750ee2109c3a591a9015204647da8089133502361a0834f18e60d2c5b7806918861a5c2f68347177602341cf8c4f097a087409b81dd0bfe010431a8c5913f207e41788129241624b210ec5a10b3631c462c88d7260a08720eec341069e31cc1a58b6f18861a5c1a38bbb07260e5409b81dd03b617fc08c81bb18b2266c4fc808902523d2a1cfc08d06820d3c639834b16de01a462186970bda1ecc1a38bbb07260cb42538653073e11cc0fc878711ae316436a8c710b361d1a241c14513f111ce253892f12621f6c47186130c3618643068c6115d631d463485950bf2) (ReplayFast.packedGroup 6 0x10f421f8661000a0f6a07fc491265e143c285893b026d039612d82271096211c8f991d911c2146c21640e387b62a841e940e18016086a06dc6cb0a3232da062c33d0a0902ae18d914281531bb43a340a5814a274c0938b5c814b04ac09289d8812b083425680c701290286269860b0a99025630d84fe811b17ec041c4c3026d01a62d2830d0e85019e39087ba80b7096412b8f8c809f0d2c1a08b6f04b20d041a38bbb069e31cc1a58b6f00d230cc027899b00b6316404185e90b0e1ecc4a6832d072a0e240fc893112664c140468603098e0f2408a809500ce313c25488e30c12186c57581e101b61dfc102406781ca038c5d28aeb06c209ec5fa860f05de27e40338b3c812b08444fc80670c0902366398c5903f224bc45a892d119624c45b78c3301061b742f485870f66310c25783b308b614242818123011a238c7348e0b0cda0f4a046c5af18d217e40f040838102029462186970bc211d40fc405b8682013c4cd806918660d2c5b7834f18e60d1c5dd832d0bfe016c046838504f62e940418081014a075c6218697095e025457580a10c3618742c48c4e814317b43d988e3110a24c4459878711ae118436a8c71076216742994095868201a4619804f1336020c0528c43095e0d3c639834b16de1a5c2f6808d04f62e941c2805b0f660cb41c4809501c2238c1038b451262189463a84310f09020e1a0834b16de023413d8ba507060e1402d85ff009e266c0348c33069e31cc3d983950712020c07289f9189e12a406280a115d6038408a8111098e042c62193230f8502861c483410bfe013c4cd834b16de023413d8ba501ca313c0628069186612a41408b3d06fa0e1402d834f18e61ecc4a6834717760cb41ca80a118c2164c0548115023204dc16480dd00ba18a4634800f18ea178c09e84df0e96238c29689310daa1e0a054c393065a131c0948c43127a24c42f686970f0e235c36a8c710e860dfc384924f18e902861c483410bfe013c4cd834b16de023413d8ba501ca313c0628069186612a404189f907060df41c2805b069e31cc3d9834717760e4c196839502ca0f7c0548931014219542638c430bda1a5c3f0878711ae233c36a8c710a9e1c243a140a182ca045408c80bd008207fc0ae817c811b17fc1a0804f13360e541c4808d0c1202840628c4f09821a4c09b80e30b26060a050c08d0c6e18cc1a0804f13360d2c5b7834f18e60d1c1968081014a075c621869701fe22dc22f8425012a2bac30b86110a0d02561a0804f13360294304834b0712081c598810901c6077462785930c263182046c05b09e20d04027899b00d230cc1a78c730f660d2c5b7834717760734196808d0102025405080a503ae05fc62185ed0d2e12bc05580ff116e238c2308da9076a04bc0e240ff98861a5c2f68bbb12621e1c36a842881571a5c2f687b3041a03fc4718885111224c445983610f0a117c2df8860811b016c2ff8341009e266c0348c3306962dbc1a78c73068e2eec04189f9011a2bac0a28100811b0e541a0804f13360d1c5dd834f18e60d2c5b78069186617fc02d808313f202ac08c811505e208443d9894d065a038c06d80e1189e2e94254808d26324c8c1c3888706b6178c5fe84cd18d102361a080691866013c4cd8395068e2eec1a78c7306962dbc2ff805b010627e4055811900820bc404681a481570bc410887b3065a0e541c484a5098e04a40558c43126204042f68aeb0c824bfc085811101c22e941ad836317fa050463a410b8c8e010408581a302be0822080c931041a1ecc196839505e20e1c1b2835d06c231d45fe8ba501ca313c254814102320104080414187260cb43238655098e310c2f6869702821e1c63886d50e461d0a080c4a9041a13c43d9832d072a045408080bd18c205f40b283df102a4c8c92088cf110e12042a585ed114d0516106805b0bfe0d04027899b00d230cc1a78c73068e2eec1968395263204a408c8041010627e4178817d02023182041c5ff010504a63d984a5098e087447141018b2604dc16486270c5231a46278c750bc612a407f40ab8f661294263821d111102a698c81a1011b048c0f0405b8bfe0d04027899b00d230cc4a683930afa16042c78c6113f2051405681bb00b6003c04a81e0809f0d040348c3306962dbc04680810112310c301804f0b0e163c62c89f9010705140f0404f86820d2c5b7808d0112310c3018083010201a461984b70506084c1a78c730f660d1c5dd8393065a0e240548c590202013c05586450252178c47188db12621f6c4a48103029a313c31784710c5a2bac3c18c7503c61b5436c87090e8631c20a6c647096e031c575862b18c20f7c20483b108ed04a63228c43096e31a430f85470c4a31846278aeb07be031c08187fb0ffe490444f818481570e4c1a08069186602a462c804f07120d1c5dd834f18e60234040834b16de022462181010c060a0c0558129189e31c436c847302d1013e027814d0b3e27e20b4c2f3096e040c3ff92a90af61e62094c38906820d2c1a78347177601a4619808d01022dbc04180891886180c0548c5918e604040558c4f050604a423984b7072616740a681030ff61ffc920889f02d231841ef818589020f14204416987120d04196834b069e0d1c5dd8069186602340408b6f0112310c30180a918b231cc08080ab189e0a0c23984b70726)))) (q (q (ReplayFast.packedGroup 6 0x7ac0bb81750a6a0b2c91f8e5d04611be62dd8d7682a313ec15b802104b247740a8884b108e202c8ec81330382092a378c23b0152410219ac6630cc20cd2054c23b0de2417402890530cc61984004821b20aa1be42ad90570ac648fc5cf831908f23eec01c81eb0ff209ac11882cb14f6169c2df84e720be2e1c3d180a88df308ec02890530012086c82a86f120ba1be491f84790e06417c37b82cb12091c0e11d805120a61be491f84790012086c82a85b91ca6489c13589808df308ec02890530de209f482e46f18ce20cda376c2af10051bae39686a907f11b962dd9136866f08ec74886e4866b4a5c3d1833706691b9611d86e522a2047471890588dcb08ec028913b0012086c8a386e5215e16ec967882b0faa2af40e58fef03d2127c41846e58476014489d8009023e046c8a8905921ea0abc152887304364b3c8a346c38012086a35cc3f90cc2002491f8445041611020d0c1a102b51ade2e181368c270ac4279436f86de4f3a204c3df0b0210222c6c2e303310c5e01593850826163418b83f88b1b19dc99742bb85762002279c239002e08920a6c363029905a6106816881cb007407240a18afe0282039c03d00e50d4e01984f285af0d4c16b44058daa16321c1c07b0705045632a8114803300644d64401880a100216cc02d05b1167e309859e8a5b104c296415189f60542032c0eb00c902de33180b686cb00243b641ff86ca07fa299c6650a6504f628a813c82ff1b440bf4377823a0dda1dbc00d076d1ab601283bc8d2300bc479441d8d9e10721cfc5f5073d0c9608f8324811b166c04644cb8d921c0a035c4cb00d64baa21cc3a908710dce1188373040119a6004827901e9197e3108c9485af0a7c16b443b863210ec126465d84ae096479b4659872a4b4230ec319246902260638088897f12fc35941ff8c3a07fa329c03911a519462ca84cb026d135631384d48aaf155c09b458d8b1a13ec28090f28c9741dc2dd908083ef18dc0fb91068143177c05045918b2240b217ac25704b23d2a044c0890d2a0bd22f6c5ed0f6e1a449e487848c7b1e9409b4637855e0ac4834463582c64d42319c2af258918b625b84b9095a322a315cfeb0172401a30cc5f50c3e04da30ac2e105ba03f20d0c1a109d5183e34785cf0879182e7c78f6727263e32302c007062e0fea2fed231242a33c2277c6cf09dd1796509831f087505460a891dc8bc311e496044958c8e1a3424a45d380f2041c5b145c18756053c00745b781de357407845b1801200141c0c66d070106c63d792c2822b106c32481b1022a08f498345af802e4b222d2c7ed111a024c1df81cd1369167e1ef84a908fd16762ea843c8b1f18542c74591855e0adc851458f8f624b5a24ac49515f905761b0815c8b1b411c82684f72081162683f82b1208d15ce32386550ae512f6231813687071a3c0c588f3244212f41c14149800e0b8c397819502921c3a054c6cd255e1ccc3b5830101510b2621e82c9247d158628a8b5e890f121c997433f867e0d9c31f856084c301f4130458789de13b42c2c55d0a1e04da2bdc44f169610b2251c779094502d60598aa50169158617d80fc8863002433184eb0aba13b461284310b86103c09b454f87f601b4117454d8da200fa0cfc66d0a2a1b2c1e9819f256d152640881768a8f4adc3318cb68a670144007449b80f611a422144578936115a296d385061a0fe228dc0310a460562286c0050435141e0ed80fc8a0b203c0bb45038ade3e5226fc6711dc913363d582e114a512be1178b9304590fae2dd91f3242a0faa252c6751e1d128e0f58aee8907187c2eb44818ce63b7a1b8c27711f20dc411844758ce63aa2239c6731e3d11c618d938c88c30eb498e445f8da20ebc92b4015802a008c00f80191d05005600a8eb700263d0200ac01b002a3a2222dc655253910fe31293b2886714d40cc4431800a0f5421983f8883b001c1e4c563078b13bc1dac4eb247e281431085f3170e04da132c07b04c90e7e31084bb026d0e6e2d08742862f189c18b438980f609821c3c2af14ed0e163478cce87071a3c10c83c10b9a110a1bfc45904b61a721bec3ad1c590c36313830c86ef143450e435f83d6150c500435b8562007412b8d0486671e8c345925315fa1b0c262430d80620f5c95b84bb06250c0e301815485e3171c3b0813709921aaa177c6b914b50b7e5aa82df06e60642160c029034e0a0a10ec1a902b2055417d821c850701d403784cb083908560d3802909da13ac0ac81550ac20d1c2fc82c10606085213dc1a904bb33540ac421d868e0b02104c6af02561aaa102c5a723ad07e61ca839b058107ce2b782e3032a181c39741e388b2097402341dd856245f20d2c673227219c48ab856f0cce198c0d241b7a30e19c48c941ab8cc6159c05b87b8834b0b8c487863883474ef40aa41a1996a05520c2d26b1fd903ce33180f309dd060e328852a82af48fc502815682ff173c276417d8f461a2c35641698f660d5c9d3415d8c3a03443ef414da49e219c138414586060b020a0c41307f104f633686cb26d104ae1ba87ac824f1834199410b8a1e049c085864f0c9a0fd409580e2825f0e343d6412b8a1e042c09383f50c9e193432186610cc613b4004811f088615e42518129951a09e439488f8824f0f541e980070223198c276410b89ce13a433193528203) (q (ReplayFast.packedGroup 6 0x16ec2de911681b30cdc10080d90236048c054866d00a2198c1f391892182084467b8c7d0f7e0b2c169885f1e022a34605918f1052400452988c90f4616f48c846c584620bf444c838d05c90f9e10080a90cda036408d811d066e0f9c33186c521ae33dc3df82cb05a63c5c11891bf0826302c1fc86a916f91b1693f8201015219b4004821b0efa036408d811d066e0f9c866900d0f7e00e40f58cf718fa0e641658859082608c43fa92b107f10f9e054866d001246e493f821b23490cde11d80d9023a08044df80a90cda01448c2800924fe0cda100c05107ce08042c5d39323050806362858b07ce002410d82010dca4cf443892150de2151448146f1a7264672372d39323891b161f380d9023628ea2c5c3e701b2048c9c98c9a88e300cc73043e788e2036408e80092726086c10083e724fe123e33891a688e34e4c2c584710562036408e80a90cda01448bd8fff063200e40f582a511a621ac438860b101e20a439d8abd2316169c2dd85bd091e45c22c5c4710562036408d80510cc24e4c3888eff04f20dc454685d305960d6c7c6447181b2048c028939311a111762099242873b16ec913434388de0f5219bc21b233d0a6e00b80350fa50846054866d00a248f2100c009043602a406c82b1023a19849c98319054a2bcc434886d046648148ec8225049a005c135823111f20b2c394923f270a11e478589051e29077e2cc86e2834b1edc1ce8be3179627a434a85e70422162c5b0834b25a2077c59a808102162fb45ec860d190e117206ccb07015219b402880d920d24e4c833412584b211c206cc0a90efa19b40929087211a3f1c338909301d640ec7048125015219b484386712126005c06c8ec2824b4e4c8428125002e2bdc05480d91d8104963be93931f8a4214338908f01d640e401c896481b309f49c240a981b2049439180a9023a1bc408f823b055e00845c190b1007210ea06cc0d9066d05b655e882b259d0366092823b04021b140b681a5053603646e5416d8d8a080424881a5053605b406cc4910e4602a418c80d9054e0b2c118826b0dc9036639180a903d600e411d886b10e21fd441480d9119209ac2d38cbb04620cd41a18a3882db1c8c0548039047649fc8a681eb063205b239dc54505a605ea37bc6712169069636282010476002437b8123024201940d2823b24fe19c4248914c8def08ec378855b023649fc24890aa8d8b08ec02886c52152046c3788b0702491b16362826b05361c8c05481250dcb00e469946c5824a08c416580510476111667b913c840308ec028820104d61b1489c84450c72196a222c6610d66304c11882fd024a1e54028823b0596198400482e50f46450c18d92ad10da247c3ab85a70b721112362c20104d608c491f818d0cc21acc232872916e90a6e23c820104d61c8c05480cf01a20a6c092465b8ce2450214dc23105960bf411d80510cc2196c0af829b2272304c35982e50f46450c2de831b14f50a6e32d815f04620b2c11d866107f248fc29a817b1022203c3e588bf002e1b9477686af0536105436246e5a47e14d435c823b0dee136a32dc23105960bf411d86610cb648fc35c8535031a42ac8568c1d18261acc85b87a305c9196e11d80512152046c378843b804233a2100c65b0876080446088250dca1ae439180a902be08ec09288c90def1cdc65d46e59182209411d80510cc2002437285a70b76111622291368dcb1c8c05488c90249080660987230152057c11d80510cc2002437285350a8a48fc8a08201088a169c09281eb06322af453d88270596217437b88a12285080639180a902be08ec02891370e76450c2dc8125040217640f3831b25d11cee37b82cb24320492372c23b00a2198400484db0b4e111465d86e50e6f0fe491f85950e762dd41988dd88877196c11d80510cc2002439b8751215244dc08d84450de204942d38319049a10ec42e920123fe46cc26c47518476002435c90ab00ca19c48a6474f855e2bfc41e47378e6e196a39dc6471bb11cde09285bb0476014418c927f08760934854920110ba046c26c91ff23661bc232dc23b0cb60694856473194aa0c6c9c5465b8e4602a411d80512272002410d83f90e6e049436a921906320b4c25782cb049a455c32d885f153220a439847378e4602a401c815f0476014489c800904360fe491f8595245634243df885f1dda20a43e784151ce2376418c873199762af2397d15701d642b2396c4790cd11c8e39181248e4b38846bb4723847601443be913d19ee0b2c546418f802e3b22054c23b00a23fa400481250152086c7f540a980a208ec7f4927f160e3fb408e80a8824b08ec3918f6d031e04947eb47238476014487786c30476063c7eb90f709a2014487790f10b76096438190fd051243ec19a830f0496217c41491f3157a072c5199265019a0084021471189e64cb4425470589e616bc4254173856e2f3a092c03902be014411d90ef0e0a43c40928711259e1f4c00e80171eca05cc76b471184761c4238dc67121f5049611d870521e23f5c0f5871b00a243bc87b8259024a134438190fd051243ec19a830f24f11c0e93d8a12824b08ec87b870521e23f5c38d805121de495473887cb03a232e440881250e051c6e11d85bb0e2339c43e7884b10be43dc12c870fa46634220c7c23b00a2063c877470580a208ec36190ee8e07) (ReplayFast.packedGroup 6 0x100c8c14387803246748e1802500a219944288fa908a224048c183f3246247cc1c383bb07c610aa1f9c84b10be251a161c2c309d90e1e8e180250f9d0df6989883c826b0e1c89140d3864a46c200cc0191e3a01440698fa901af009c23040d380323c741be91c3004a014412b80d301ae43748918319026a407401d9183064a46c4214928f210a13c401481a702b20aa4162caff244904d6891831900323c74028866500fa20bc27e90852686212206bc661007200f422540d384ae470c01280030f8e48148ec878f046608b413582450632448a00cd1c3004a125c00c807b1f52448c12b831900061f1c90291d90f1e336c1224019892e470c01291e72386009424b87c50fea04d480e80510cca198400c9183058a003c23c80d3210a00b47d480f90f1e336c06b40d386fa470c01280d324b246c2069c49700a20c9407990dd0a6a034a00cc49706fa225c44d91c3004a01443318661080600641de844709e2110423c83f30a6a13ac8d8854309f2437484284b3053600b47d44135892e0df444b889b2386009402886630cc204d403e9183080623a41de844709e2110423c83f30a6a13ac23591b109f24214001802d240a0a6c7d4437da2460df480e807d244613f424f8f1c89fb470c01280510cca21444178fa9210a095c488437d90e6488c8e1802500a202f427e803300723c7486e912314ee0aa415790850052069c1be8d671f520e543c7852d846639ea27ed1c3004a1f4a24fd1c3004a1f4c24bc661006600dc225d01d026a460a214d1c309f21bb21f3c1e10bf214421cec0510cc6009418bc7c70fa622ac188c89727410c36017846d07a909b61c6826c85f326dc30942eb874208b2059c0b10166093c9ec429b91de07d213ec5170a3219ba11dc6630cc2239a11bc66d15ba195437a41b3940608c20d7c3f9061a0fea0a8c52d062d04c624b813681b310442a883fa81a707ac0ce8549269102be18481b281531de455c4051815e03640288131046e410c08e80a92206441412c866d220e21543df8ed903d600e40af86630cc208ec884827d10b21fd40a888f904d61c8c069847901ee2bf432481af0ae623da13ed10504b23424509826b1ce6442a11dc0af01b2014446a4237815e02a402880d9220a09643369107220604c401082b7195219c48f2910900720b8c84c4131815e0364054866d00a219840988671220a441c7ec910904b209e447c81518f2a1e8c8858779063e284c9ea8752826302bc06c92ca825b19c48cd40cf80424e1429a8130815f002410d823b04b204b406780af01b202a43368009046e3a7c7718eb502a247740108edd108e047c8ec8d0904d609f211bc23b025a036414d823720910a6e11d80af01b20a6c3be8fdf1fba047c170c7bf1f910a6e11d8259025a0364054866d09a2054409086e5222509f6654822d11321b14170826d85322d8a11dc12d019e02bc06c80a90cda448c895904b08523f8477084f31ac6212c88892150df21c446f0412d819e02bc06c8123025a28c47f08dbb1dc2358c00b803525e24442096c11d0236048c06780af01b204b46b1823b2232443c5348edf05364b3a11dc0d9023a02a405780cf023604b46b18259024619b411b83991dba1c0c773849f07cd08de3df92950bb630241ce884a825b3f7c7e487bf1d3d033e05780d901520024209812d023a033c7ee924304363f6a0d2c64d0b321d7c20541338ce244b2096c0a9270a09f405780d91732033e054841323a502be1758021024602bc06c80a90cda1ae406791230852378401c81eb0e221f143e391e511a63b843fa8825049e3dbc2098aa30bc20fe2067c6b9015e02a433682eb0246060401080bd01b208ec003800904b21ca415b91dd197228fc422884b108e00cc01c88df0fe2202c8f991d911c2295c8f1907b1a12092c5098699241a09bc13680cf062210bc21585b50b560704223844b026604b427884fd03360be41ea888907fe104c11b86891dba0a5c2f681a48e530bac01086b901b202a43369125056a00e40f587bf19521f1477182cb101e40ac9c246b9815e0bac09180d9015219b426881210d7209640a886e58e0644cc14480eb22611ae6175812309a2048406c91230ce203ac89642eb815e036405482eb1b7628c42dd92cf147e490c1e184130d710bae06c80a90cc21b942ed8b3b02be1efc394811d1dba104c9c283f908f21c8c135837111f208c417e82ea8e5302a459d90471d6a4e142b18671209d1b9612c80af01b2134438186e520a20484144815f01d64d7a372c11b015e16ec06c80a9259e490c91183c3081e104c35c8a69252a3b1a35cc82b017a001c00481eb24e2071c73684fa815f036405780090d72086c92346b981b202bc9eb8259015219b4372873b0e5234244d9885f08f216bc35c83f908260e62394c0d90dca057c054866d0cc20024135821b221e1efc1b8823105fa23e41cc82e50e524e1239dc7f510b2284c125830f09a2002410d910f222e19c419a91148e4727b468446e58012086c60440af81b200246f686e500420364361825902a247740578d5710951b9606c80a90cda002410d911289f7005c00e8e8687cf28fc91f83f908223762098c4fb056e4d141f388bd0466201c09888d887cf285c8fc9344866f10445b84203934e080c317923e86130c245a64211840244842df910c8403))) (q (ReplayFast.packedGroup 6 0x16ec2028fd7135e031c58a40898162021c08d811f00a208a414780890d7e065c31485711ae6055e17b914b22aa49fc87c40b18c6209e49d94089823e1aa41fc88050236014400380090452065c53180ef1ae6022404ad2b723d60f5a044d13f229611f47f940878236047c028800d000e00240af828f06ea03f419686a904521eb437786430c12191431486230cd21a943508157059a065c33581e714c606ec35f86d300821b543a2808709e21b9c295912f0762111c058809504ba0224143829104220aac14f8c1b0fae3062148ccdd0522337a143c4a907be10242c08e77113a4904467859f24ce152a044c28707be39dc5d68beb01122fa2143cbe717ca02245d5425d84ba2edc5dc8c171ced097612e8c69052231aa12ece7704220f7c1558c610fae318a04ac09515be26545d88c2f186230cc5fb8c35186e08341ae862d0516160c3db82e926f5025604a8bc303862b1a04ac09515f2323c4d28c0519261c54063829f1fc9025673b8211055e0a7c3258991180e2b54601853b0f66178c1ab8094816302c46448c2b03862bd2058c0b104ba0a1c5eb8bd501122ea2143c2870522070c588429185e61f5a143c1c3161d09765d98bf918a2313c17487d6837b070c564829f15ad02c66628cc71822022617687d6810f079c028800700124adc383834f069a02c431d825d0112021c14383b319762a4c62681bd16190a1e6518a87038230ea044c009000e02c40f380890dd20f3c5378adf037e30c2044ca811852070463f40878012001c05881e7010e016c1ef8089151230fc0de8b0281130ecc65d89b11632022466e408783ce25441d98cbb13062db45268087079d09760288007256e097454a8b15037a315a12ece771976009405c8673050e295c8db8a072361088636a82b30b1107ce3c4866e82f3432c888805f232d05d602886631421052e12c885a81bb32345e386dd1939034e0d3822081770144079406580ca3df205bc6731ef900160028f6e80cb19c47c140058632001202cc38b040d00160698fa100ca00047d480211e9600144e78e930562004402c886911ba21c490a86d500a202ec7af82db034e097427884d725ba14d405b8fb28177199403280050002273c74980510022003c0698fa1004a3dfc7d480211e960164438921510d6203c3388fb30296037405d414b8a6a150c9c28f8c81bb08fc0af80510daa198c26b84f104ba066c036860702f20b2c11886eb14e9034e0328001004a3dfc0108f4b000a273c749801100b221c48f9886b101e1b5402886650cc62e2428b85a709d6085429a8f5f001e02ec11f825d00da0f542238437085a3e6205dc22d045e242c03a406580ca02ec02c406580b2019479b8869240a00141588d870449019643488dd10e2001436a80510cc600cc3c680391d263e3406e8f5f03e63e847d48fb30bfa1cd47bf82b1019e4e1401586e11e9613c410e4059a40600161488fb100b2100c36a801902963a4c2038f5f1ede3e3406983f3047200941d88175000a019424b41758806052c74983e31f19034e36a814b1d260fcc02c8f5f1ede0abc7a58019080e0ec4278851f0a323e84421853514b602dc0698f8c80b31b5400c814b1d26101c11c83b102ea13c402c8f4b0a3e14647d086731f1a296c29a884282eb1b5400c83250cca01440ba800f05463ecc194841d1f410ca602f8f6e85471b54338801882eb1b540a58e93006a0fcc00c8407047200947b78005800a0aa402882af00063d2c3f28a268297009402884031f1a3dbc0ba814b1e9600a41c382a3089600e43e780030fa6212c438888d251e29dc1de8fa105520ffc612827d0286056c19483f88547100c7c681751ede009436a801901ba3d7c7d0928f244621cc53b8429092e15bc05b414b85460b2c7b784031f1a052c11780dd04660df47d042a39ede0abc0ba80250daa006459282a310e248c4970414b9ede0abc0ba84031f1a009416582d3045e3ecc119883d0296212c1ff8cf307f6158c7d0417588063e3436a801900a205d47a584f91f4203cc2b1849682eb13c42018f8d0daa006433186711f6605d45338f5e82eb100c7c68f6f070e0144014802500721f2c3e7881123fe212c53b82a902b605640e6819b093e05d415381c303a1127e0d38f5f05960b4c2a78fb30ac6017c7d044978ce23eca225c415122510a615480511ede0abc7a5802926f9100e36a867300310fce01286d5003213cc3398f8d240a000c1f1c033070f1df479b43258ce63e32148ca191f6103767af83251f1901d6002807500de0374148873886ef1da4582923e826b014409a42c18a8605ea121c3770581083e1588124838f0c7c95c41358ac603ca069c6751f650126106820f038d006600c919d0092407409a918308fa00ec8e18025246e1e34438884b070e09ac118822d059608cc5d3824301a50e1e3e287f5270648d209ac049203a00648ce813500724374192912324fe46c209ad1c3004a04d4891826b045a08cc11882cb238600943e7884b10e24ca45d341358c3a448a069c2a722450126024884b10be034c4a38fa881a701443328079001e00b4842804910e2212c8e18025026901261c38f1d003246748e1802500a219941f184511f5201e4007802d210a4a8c86e9123055e1f3c024803709f2034c8c143e3a4620e1c78e8019233a470c0128cf50776) (q (ReplayFast.packedGroup 6 0x11da027c50d092202c41c980c702b2056c24e8341069e076c02783f9042e130c31e877081df0fe491f856b0105013e248849d0d1a10f42e683f91f2a04dc264841506621abc355926d1a161d84027822e818f0e4c1ca84910d1a38f427893af04ca0fe47ca853501ba183c21e82c90b4e17cc264840f082a0cc429486af197a1b5413580c7048208bc16580ef024e43cc27d8ed713763f5a093d36d19ee48aa077c49107f20ffc71e8025077a224444b8893111a4764911921312da000c077803319063c5206ec3f907820372058c50d0162124434683f9024e121c1e082c8824f14340588491275e09947ca83f91ace1a3406e860f087a0b242e6833103522dd2077c65d049103761fc84c30bf611da058c4910d1a05640ad849d04ca07946558603087902b6248868d09aa188c42940a1855e234a04ac0171b6d02268f3829a810f095c91187d519c501a62cb830107360fea033c5b906361c7418d85b9183a1c6448a404f809e1d74043806909d602b40338706810f021c13c804f045217cc044843f0322066404a81a90305022626e80b1033101a63548229009e09e431180a101121afc1fc8068811309e4114804f0111028613c804f0452028404440ad810e1a8413c804f0d5208a4275855502fe02c40b181910352199435f8a630376133c030800f00fe11b433740a1851e069c1204089887e0642043c2790eca188c02782290cd61a0c1d78069887e06449bf8198809f00340288087009e1d943b0866a809f02c40438749023e0144006800902be0a3c1ba80fd065a1aa4114933b011215f435282790d4235cc33587630eb2025403480a101de061402780ad01ba2f3c5eb8bd317522b245ea8bd90bbe0bb4308816903a61aec54f40dd80124cec3a4832d01ba32fc6638c1119920bcc16b85e91a3e1e0a06ec1bd222616ec15a40ad830a312c6268ae317662fe46288c4f18a6177c30882e906ba074c3c18a9f0d764e92027c18500124cec077857d0e920cb406e81270c36055c18c80ad037e013c25581730b5216ac8cc404f809e29e20b9c185065a2a7c63b8a7d180231cc179834b06ba22241428b72815b315c6368c690bd202b20abc051000e444c15a8fe3017211f487c897f220d049e0c2812702e6065c3068157095612a4256897500d62bea0cbcb2116462b6417987831a3e0b5a0b9c173162a17a459141858f6e1ecc3da8cf882af2a7c0ab82f3165905ce2ef85e3162d055e54f888715b621e416b412795ca2ba45768aef15d617a430687b5015903be1068df11c8a395418c85bb15d1037607787b502e603741068df106322b1206ec12701ba055c54f4173895612a42568bc500d6263a0abc5e90bc62f72093c61b0c1a2b32077cbe117d62b3c5f98bef0bd2183410687b3015b4f2c3c140a1812a028405681ad048102b604a857d0236047c0af81971396165405680ef17d62ef40e18ace81df037436b8bb51596070c5ee40dd977e2b440e18bec815b014400392b7015a1b6c36c8cd3162e070c62e40ad81ba12a40568cd918ee308c14f8404815b1ecc36e8c1519a2316c17482d70c1a178c43d864080d3019c0348196812b164c35840898162046c08f8051000e0a3c11480ad0daa022404a86bf032e18a417b8570814302845e78bd70dae2f62050c0a1030a3302050c6db0dba3332044c089015a1b543a180b1010e046c08f815f0d5208a429780ef032e298c35f80a1197e2f4c36d8cc681431b5429780a1024e08840ab41278172049a050c98b179e2f445e08bd71752084c25b87b50e2a02820abc6d50a5e10140b9904681df1b542978051001a001c00486a90c5215c4352866b0ec61d6407781570b8210146608bcf030b1b6466141578daa14bc09390f30ab60c641598bb2824f16ec82a8b2b21e103be6648cbf0dae331a056c0b1010e046c08f8051000e0a3c1ba80fd0d5208a405680ef247e0fe403380c702ad03be40281970d7e1d140638095227e19d48b340c78d921e2c37f40ad8236047c028800700120ec405c80c7247e1d1426591bf0cea45f2044c0b1010e046c08f8051000e0024354822901120ec405c80ad018e48fc0cb8a6301de1d14265919922fa11f480b40c7876218a403385710996170488e40ad811202e4058811b023e001c0048229015a1afc0cb86290ae21704272911a815b1b543a1808901720ec405880870236047c00486a9045208cc1fc8805032e298c07780c7015a18ac837910d0076008c15991e8815b02e406383b10daa14bc028800d015a0f7c23e83692026406439a8c8c818f0ec436a852f20c6440431b9179103245fa056c8050d4a19ac3ac8763018d022604486d50e8602c4043811b023e014400680070d520dd4114828f046609ac35282790d4219ac3b18759015a20140cb819b0d7e02540938185018e0974454905284bb150423e8ff4824f031c8a291370a824532063c6d5018e049c36b86d917b639ac1ac41279636337c0e18c62818f2c7467081c318c902b608d811f02be03f4196923f07f214d4056806b018e049c837910d23360acc18c8bfb2329049e12e904520ee41c46d083190e6a27ec4ce8c7117fe2bb4635828b024d09760289345118e21cc60f93db25b1031e03580fd065a0bdc063855b0e5e43cc159867105120c6490c8bbb130e2ef417682d10841031e36a852f24fe) (ReplayFast.packedGroup 6 0x28845778ae315d20cf40ea874b0c1a20b45789241025611fc35784ad053a25aa046c1e7011a0f3c7b78f2d1ee2128c7ba408d803e0eec96a8fe71122225c8ec92711426096c7f0404f80ca1244973868d002a1b0c10d807b07fa0fe42a883ff01ba02fc21e8b5f088e00941dd8891112e47644708873009e023432b80a721cd02367b083cf2405013e85390a11ea6428c3bc837e8027004c02780650162124404683f901bb191c00a84910d1a130c26484410d5e1aac1fe856302550236046849125ce1a3400a90b70d8638f4274843d16be15742a889a703ce022c859813721621de4301860101932bbc53e81bf18d902fe2e486b6811b12442e485c3026e154491f404f89221a34027843d002a11047ca861f0b3a17cc2fc864f0b4e01ec361850d011a140c05f915322b23dec12d831f0496217c414921b20ae056c154938f21e502fe248868d087a3e5430f83f9002a1434298812b0f5a1abc1c6928a811b1244346804f002a110403d801321b642b486a8f5b0282096c18f90d31d9e092c90f9280809f3e540098491009e42b405483f8809f111c00a84910d1a0fe4281856b043e130c054915322b23dec12d831f009d0196248868d07f23e542ae84dd011a10f2009c01300ca02c607f850d09220fe410d8f95086202a41ed4065802a12443468065088210f403d85c90b860fe47ca85950ac605cc264820880cb01947ca4085810a2bf2032c49107f215742a882530ac6057c71e868d0922269c22380150d86130c105808d08ee2d7c301860100ca022e18f8e3880cb01947c280b122c901960f380651fe2458c7bf90f7007207ac169925f1442309c045887080cb01940588f2e80cb079c03280b184b6013a032c4a31f01013e125885711d62bf4095890880270054361850d092238f4027801300ca255403d83f91f2a130c29a80a91fda456423b8f7b03d600e418f86030bf6096c125885910be203c4148177038a066c0e7815520ad02a60b586290929021609587ad0d5e0e3426240658922085c009c04f002a12443468e3d088210f403d85a700263fb48ac8f7b03d60c7c12d927880271244346843d002a11047ca861f0b3a17dc2f985f90c9e057c5ba8e3d175e01ec2868141181a14c4089866d0e42098c0098f1b1d4e3a3c78b81eb04b602a2009c06520363ccc809865d063e004c11c837a80cb098c0f580b100ca25bc5808a2516162c2404286d71f4502c65578ab7157225a436b80f91f45019634a8697162625dc59480c915822b0a027c01509221a3471e91bd22a640540c58fa1009e10f40a085a71e2a004c0e3404f89221a348a9848715fa0fe47ca862902d5011600e8f3c802b1b0c02784910d1a087c1fc8f9507fe14d4058801500ca011406e82f5017e217c918921511d2111c22c843d26163d1a06ec0dd09f20ffc12c80bf10be215c918920511d2262422c8f6a81bb00841ff83bd1122476412c80bf870a1654346824b04920c3c13586af0992276c0b94045808a02c41d6868d0d9219ac10f83850d86013c7908065002a12441fc8f950b2a14d41ff8e3d1f8a0bd483e884309e202fc21e85a70b9a171c97981370066105476040bf87f225141ff844709862cfc23b8601008e1cdc16d82a9197a1c1a032c21f0d8612440bf80dd0c1d011610f83ad0d1a02c4364866b000a0054131838509220fe47ca85950d86013c71e8045088e183c21e85cd0b8e34f40f081370ca2105412b835509f23c5480a80f9039e256a022c21f075a1a3405886c90cd6001412b83ad0d1a02c4364866b043e0e14361804f1e4212441fc83ff002a0eec44887ef23c2001200ac49107f20eb4058868d0d9219ac4a2821f04c60e1436a8f950b2a1b0c02787491c7a0054020841515fa05cc5a285c7123610f418784470c060114790800520b63fc412b91e1039e1fbc50d8a49019a1f1a022c2590496217c42b87f111d61a7434d8065003a4d6c049828b0972011449787db02061f3c05f80c31559005624883f9075a02c434686c90cd6251410f8263070a3e542ca85350d86013c71e8423167e193c264860f087a078435786ab0b4e1b043ae8ab5002a454c7bd905704b6070a00ac015037a065c13192f300663cbc7dd865d0387073c4c28950837b3fc44dd8ef082e704dc23b861f087902c624883f91f2a165434680b102e6121c1e18afd087a1e9419541b98ce23d220d4c67122a1065e77786711de905ce33780b081c3095c7d286711f3d02c624883f90d1a03840b9843d098602c457e87a502d505ce24883f91f2a165434685cd05e102c610f826301c2124434683f909862bf43b187a7043e11dc3008603167e02c41a882eb043e12441fc84c308ee180430180b101c21a3457e876306a212d41d692c31f2a165432185751c7a2d143d386c304e628dc07e40b18d860604027c491016238f434683f9087a171c2e68f950b2a04dc26486ab0f4e1abc286804f081e183c1988575156a0eb43b081730cd5061612b82590009060e00e80171d1105ce1398a3701fa0af49b3827a8163143423080b082d30c140dc40b182d202c402784910a1a3e5406e8cb50606068a0b4c0b109220fe491f856b0ab2130c0b5842282af00cc9774127808e031e12c82571f4102c6248850d043e0fe47ca85950986104c06e817f016204dc301833302aa069c2ba40b18c86))))) (q (q (q (ReplayFast.packedGroup 6 0x47641128cdb14a90bce1178231046609ac09f921f14a90bc601989ce85db0b4c01c92c485d322bc21742d784964f5464f42d180423292143c02d001d068636780310a2e2e243dc84eb0342157c14342cd8c9e175a164c4e504d10b1e01282b58fa648dc44b85a72505050609a845e821f021428b811d05664e140a08111184a157430c810f026d028e04283a90aca028c973416b8a2a2a2c2b0816b09050ace015938508260e441fc412f825e0a12155c56504f50a8e2b28701023e0ed214fc2590676011a0c8c191156a065214ec77f034e2d0c08d807905be06442b6820685370c6c4e7409d8cda00ac1d481a70efe046c29383db17e205641a3809c85231b3c1d7811f0f720b8c0d584ef0e6619ac311876527750a2e97e86bc823300ac10a81c702320e9c3318cb10c4a040a10ac11f0a2e0852143c5f90bad0a160e185b301b20e7c91f412f8ac615742a8866d0a2a05ac097813684f71b2c08f83b5172909a636783c884a713c42d3825284cb1714288425d826e115c52241038836040a0f2c69f00e10276301809d03c904363688cb680df043411e806e84a7159408f84e884930c6c2dc93c700ce0934216875706c6129c2c7422984ae00749ce422184ae4f0210fc25904ae3dba10dc3f12215084e22681928383115412d8cd7003a212c1bd87f123e6024c0e0842c841732ec0a88e7684131cac3de8732836b06ec0da82ff0215076e684921f252906662b78198816b01ec05a4131891604c2042c0310a2e08241ea84130062076c28b811d0aba15941ea83db081e0fd43318587026e17e404242098062145c08e83db0cc613aa085c11f245104062e1810b0201078e2858e24817f1a342208443091202fa0f0c5850c6a0e3c1fb41db8a16104407f8c2507a5046601885170a8d028e0e38517023a17d431092bc80bb0a6426380a300ba04620eac50b017d074e18c831f221507460e785e4838f145c08e84e88387145436584e6837f00ac00741bd8286414a0d2c25706f5067e01585950b2606920cbc517022105ae33686cb060e18042fb813c822300ac2098141266203fc1ea840b0cc61742041c02f0cda14549b8816b01064ada087c50f022205aa04fc5510aca15742098173026e0c340878517013e1b8a0b9c02f0a1e0d0a0b5c50f134505a612c837a825f103c09783d28283103c4f0812f89764cba093c5690aad044e656815a8207106409b40ff800e014495b40efa13207ac7ec40dd8b6204f4163819e815319b40178382814f16dc08c93ad071a4e02046c4670979019618f88a124ea2af2027c8b1112e10ac1f083ba808f22c418840158d9e00fa009c68d0922005400983f90a0648fc2b5806509922d9c0978afc8027087c009868d09220054023804f1f2a14d405380a9087a0fe426184d11c7a11dc32186010bf62dd406e808d16ea080c8b48ff703d62bf4390808b03ce2bb457786d715c90376346853501522bf43ca87210e0e0aa404580dd1f0a194c7fb40dd8b7a2452054c08d216d029e2488f9507f21a34054843c809f169c0238013002a12443468e3d1f2a14d406e819b014e050402784db1fee42dc45f81eb00721412053c0a71f2903762d380470026134400a86c30a1a12443468e3d0a6a187c2ea85f90be605540538141009e3e1482f8ebf009e073c7fb81d1216d029e00984d1002a187c2ea864f0c9a12441fc8423002a004c268861f0baa17cc327868d0922339421b85350b4e14342988769046208bc135823309b6230445e91d9240a1e3c1e7824c810b056c0b48154808f124400a868d00263e5429a8047010a02362de804e810b007c7b1805f1ee9011e00984d1002a12443468e3d008e10f45d78f950c3e1754346843d0b4e14d402785f909b6098c46387d3010a0c3c05390271e76197404640a78072021c7b14085918e1f4c46091d9104a072c126824b01961972027c31f04ce2454460879523b24f7c35940478026134400a84911c7a111c02386430c9e18042fd83f91f2a0ffc5ba853507621a341d68afd014e1c8438382a90776224c9098267009e017c96a8fe6809f439c0f18f62808f124402383f90b2a3e52023c44700260054248868d1c7a0fe47ca83ff098604dc232826b0776224444b91d91142011c938805f1fcd011e4508f6304ae271c853401389221a34023843d07f23e542ca80130bf603bc06e40138922011c4aa83f91f2a1a3421e84c307fe01ec009804f002a0eb422383b108ee2bf43218601024e021415480a70e421c1a06ec491008e25541fc868d087a0ffc223807b0026013c71e80250776225c1e68f3324e23d6a056d1b70ce24702053c66f15fa1c9c335408d88b22542023c0150026013c10d807b1f2a124430f85d50c9e1a3457e8769014e079c13183b107f2165421185f70bf20ffc117837107420d44154808d04b2011a053cfa1003e09a2046c4591ed609649c74065802a124434686af0d5602b4095404f809e086c24883fd07f2154406e80be809f38f400a868d0922013c03286c316be4b9c27489a712aa01ec21e84470aa215741fc83ff01ba04dc300808d0c06177419783dd014e007c1dd92d51122225c8ec88731a520c746c140a792aa01ec346843d088e02340f383cf014e03267db93931f69029e064868d087a111c4aa807b084a029c1e387791e71029e96a81eb0046) (ReplayFast.packedGroup 6 0xb40bb82cb04ba066c1178c391dca05146cc933283430684129828188be28fc02880bb0882059a129c45f0ce2222c7fa41a188be094c19681a10ce212346864253817614d401c9363059608c4135861c834319c48744147813e051c09786d5065a117c20280bb087a0064132855d04ba38ac0d090ae828f027c0a391271fbe0cb484f80391bce0eac6768051017610f429a8b57065e43d472f8449040607ac9b182cb059e1c4c16a8719046237bc597825504a21a849248b26828f027c1968147204235f46c08fd1203e0b4c158933d1a0e2c94438886d050208cc8ec822f045a0db413582e5049a09541738315265a220a0a3c13501b2051c028832f0175051e196854d05660f4209ac66f08bd027e1d5809f0ac61b3c4b0813507f611e433586a30e661cac16e85a10e8e04bc0a3825302663f5c1648fe084a7158c1fd86cf12c20eac09a866b0d461cac2d0873305ba1d1c0978ff70592409a0a3c5630d9e25841d581350cd61a8c39583fb0b421ccc16e8747025e0ffc23c82a3028e094c87e90a700720ad2129c2690d9e258423c82a309a216fc91b80391eda0b2485041478ac61b3c4b083ab026a19ac351872b07f6168439982dd0e8e04bc1518269023a2e84165820308f204cc12981e7216e022c82f80391aae07ac0a3887113d62712129c5630d9e25841fd83ff08f20a8c16490e700720b1a099c5bf12520c7445691ff124224d204fc133013e2e64129812f0ce23fd4715902484a7348c3389029041e4092112c6711fe904ce0998225013e00cc129844d09be013438d444da5ce11e467783ff266a19c4227912c84a700e420542258266089404f803304a6116c338916b009a3caa129c039089a00e4129812f0ded094e338848d024a4392112c1330072027c1298224889b19c48764253855619c471590e4844b0894226923123e619c412990ec844b19c4112845ba5ce11e411e4225891a0892225c565023e33bc52d86450b46084a099c44b013e1f3c0b181328897116c04f87cf089604bc338830322d51136338844c88b7027c22d86cb084204cc36584210ce20c0c8e6445b88b61f4c44b88b10ce244d4129841d2149116e3e7844a889b21fc8e7444b8ce221fc18191ce87770bcc1dd420980a248fc19b820884a715941fd92e707fe11e43568253085d0ade23c8928834338ac0b187cf265a00e4750416384b2058a08cc11d0341036e06d8118853700cc14d4055806a0152079c00901e506b632281ac853b0b8c14e428f856e1fca136c28f04d9039622a80e486a7007c1a944418a1616120cfc655033d01be013806e8203119c0804183804a060a21ec051184910de00f85a4843b046c10e420d841a13fa1c5c38b0999108e2179237115a209c8ff8aa687a30f4421190df060e3b42211c0391cc110862728316830b06141bd427b84ae001204fc421013e159491f8479095e08f411983190aca09ec4e091ca847b24a45bf88ad04d647fc4b1409f884208f48708fd1061a12bc7688429025e4e1404f8422847b109421b9023060a12bc754823d087a03649c284130056043c04f83f90d26079221ecfef1c56407221bc319007220343e7885f18fa471a218ced300663f52211d0e11eba437c18d8422885342bc71590dc883f0abc20f442384ae089a210c42103ce047c2b2826919de4b9c13d8479224e44a454785bf063e0ba4385871718c510867ef909f2252107618f880c8833106474f80391d8d106601980351f9110564288eb88823095c0cec31906f501560ce805486ff0dfc7a0440b8ce24292204c5bb06324864482923914f510160288d728807095c9c743fd855e13e465943d987b244da1fbd101023e42621fad2c322990fce012802120a90f8e168887087c3008400b8eba869b01e41a643df8fa622c4228937713a1089e158822687b3124c7bc43d7a082332c79f43cf803a008479f43c9804a00747bd43c7851243ea1e1c3a9037d0f068bc915105663c4a199c05108bd0cc619883d50f020cca1dec68b0f4612fc0be43bb95ce03ce36880f2832f065c79f43b58cb644ea079c00b184a1b44079800a876711445c641f9872a07e46b343b18aca0e9a079c0f30aba0972179c6d105e50e7e29a82378d160ea4961804b0dea116c11b439b8b1646121c8d1f314650e3e2239338871b19d488a43878e9a13c41ed84471351098613080510969058601781610d210e0e028860486ff214475b411389e2134c0894117852e196408b437d804a364a1bac67521f50da62e786d1171106b62ac81ad04250d8e012801d1ef90d5e02f8fcc86ab00b42304227936e089a06ec0dd03850d469c9917a869f47cc217434d805a48421a5c30904810d1e02883d8861b0c6c188420984121a8c33541639096217c38741038d9a145c65b8b890abe154c2e2816302060c321a1c2750ba50cf61d4871f0361066631c82e301d6199c0cc862f276d0c1618d80170609069611981a4867700dc2a092f280e3104c1fc93850062046c0d38071043a15ac2608312865f28fc2c28166865b1b44151432b8d161e8c73f404f889e013a194c079050d0c9645889d0862300cc00b82fe860f0ac400b8470860b00d417f430386360bfa180c5350b4e13ba17fd3b5275648d217bc26900a24b0a148c56705210bce2e29372844b009418d82f305960a84434886d240a)) (q (ReplayFast.packedGroup 6 0x42c0a08685025d050636486d500020eac345866b028238ac8dd41418ce238ac00c4133a64a4462097d387237d0446869867121b1042e00081a922ad03ce2df831f13b90366008925b0325032e08e843880031df400040c1806a4ed205dc9d1115a22c441391ff1075018e30e887112cd0166184926c8003004c02c8063000202ec088900e8177016405d40b1918a41da02cc0630162032c060800100c604448d79115025e46ac1588059219e00e414d88d31e1e05cc7cd40cb80c602c438480630002032c028811d023e0a0415980d904d61b1206cc3e101b2445c20c81e081b306ec86893970265032e03180cb0e921c24000816b00b228fc9ed80d90cc619c4159919f05363c2206cc0d9063e0f142c385350b4e19c486482d30749032e38480630002030488b81e706320164097820321a246b406c81eb0e7e468c39a8aec81830a04031c0010026018c87880cb01824452065c01305924442060c01327b5018e000801300c6032c060900e8197004c000816704d1030600980bb80024f82051d3e1201d018e031831d0e9202ec112800103ce028c2b292e707f6051408582cb255a2f34438826b0f9e08b406580c100d625aa051c013219219c4867814104d1018e05d82250026000412680a3000e03cc86882530aca0fec18392871e22018c10940f38632001c00986d108be0cb41e2843d0aba085c766802704ba3d641328257044e4332051c0130632000410b80a301e641e412982af183e140434391a281e7004c1d5845f065a01448198ecd001e0abc07982a504ca4324434828f2199085e00983070b5e094c725832d2195028e00980010146434410b8f1084a7004c86882ab2359028e009832d01463b32126c01321560cb48a7422580260004012801707e642ac7758217a5ce05141d841b38ce2467a05dc001002600e405d831d044a04741f987cf10e20a9c16582170ac61b3c0d942258176000411240bb8026000405d805108be453c27291a8844b09a418e8039044a1f3c10b93d0844b004c0128209a29a19c48a340bb80020824134821700721f3c438801326c64c0429a80bb078a117c36591ac842f00e43e588270f9e212c00982cb05a608bc119883d1192259483b85a7028646aa104c013004a005c1f9914f01463baa0f2c2af25c5078618f9234838f095c6f782cb278106ee01c87cf10e20bb492f82af063a41e203ac23300ea08b20dcc025003a3de20b3cfeb09ca402a0a0d0ab09ca432a099c6712191043e010903e803700948b040018002050400d409f8042005c75a4023803a005c0108e8280370004140809f0266006c0878023209e19c4824410f803604cc72c809e803704cc04f810f0036008c00f81b91e9d006e04f8133021e059c3388f7d003641620b3cf8300364172087c09f021e04cc00086d10d16117c1968051068e02ec079855d0c9e17140b3830b0ee61dac187836b06420e4c17281930376497c43691d91b1506ee01281ba832700940c941bb804240ba0c9c02120b904ce08780a30001043e000809f02560214012832d0632063c362826b049a216422982d3021d000604f80010ac60444134923f08f2047436784d1004a39c4099802120bd0446367856307560a141048268809b005c77b4001809a0004212805908960002026c0010aca013408f809f07f648fc23c814503260ec435f822d04d62dfc257802521f902160128084821f005c77a4085802e3b5a000c0850002104c04f8011084a0fe406c82b3021e198c02881e5098207840b981108003000404f80251fea19c47f740858002027c0cb8045084a04ac06c8084832f005c0108e9a810b0214289846d170a04dc2ae81c68257009400b8ea0808b005c00e8e808003027c0008021002e10940958045032e3b4a022c173021e01120cbc0170ce23b42095c025216a19c42144001813e00040958425002e065c0b98ee50ce23b7a0cbc021003a065c27d40658b7e0192095c09f0002109400b801d004204ac0dd8173042e3caa0b9c41301b20fe40b98456842f19c479141bb9d32043c7a8412b813e00040088425147e079c10181eb063a16fc03487cd15d20b2c23c8b850462085c321850f025614c20dac31d0369000604f8001004a05ee87d867121e9000604f8011037600040bd82cb05a608bc118916b22c609dc00b801d0042049477a8f8320ba0aa41d0811d0a32075c0ad4069863601a4956417b8042022c0f58a7b0b4e16fc0a1905e800300048b591670636480c034c871105216fc55e400185a6027c00081e70406022c0f5925f15a621ac1bb8069101e2bc4576870d02f506ee012809e836b16fc53d40598aca4a1c02c40a388be01441dd4059823e159402680d90426028c0da80590375068607e827305d5051e11c86fc828b18bc6e78206813f0eac04f82f7013e051c0d08145025e0cb422f8405017610f4132855d04ba094c11282891fa9089612986d1044a00d47158ea0844b108411242538ce240920d0c1a1028a04bc19686d108be101405d843d04ca157412e84190ce244b421090fa83430514097832d08be101405d843d04ca157412e86c504d60cb40bb8671216a4394218839c82ef00e430e414583422e6414081a1065a102c01c87cb1022000c22f80bb0aba14d421e805103420cb43688671226243ec1ef828f1ee6413c0f5936305e6) (q (ReplayFast.packedGroup 6 0xa9c43887cf006e12920ecd135209e0c7c0bd894b10a23dca0e8c3eb19210716100911506763b6a0ddc2af027d06e683788c5221906a60dc81a3035106e60ca903f0c66429a0d9c675233506be33a91c0827304e484d41ad8cea19cc8d041a9a12e3f2c81641a38b724ab41818c1d10e20fb41a74139a15604e4819419f86360c0c613803704ae3a120cac037007a3b5202ec05d08d5061e17190ba8303016c622417980b605e20bdc25703a105e68338f8d231a073c2de85e4811300f40444139855e2afc09c405d80fa126413c805d0ef504968a18125227905b6880918120c635ec8bd40f1845a226414c80f082d700f42a18c7a80bb03c402e822c82cf00d41c3402b80560e020adc3af023e4c5a0a8c301246d05260f4858c80e70b4c039414185c618e454e863f06960642097c31d157901862b382e3153a0184097413b8022477c0c141278ace18e4093843f0b190186030819482670d04193412f8d9e159c0a487b8825b09ac11541278ace13ba08ac11f078616c40158517034e085406981a30cc6180c44a41118cda1b2c01f410589e2488205fc1e3017d03ee017846081d703ac1718a8480b3016418482e318422a72074c0eb0b5a15bc17182ee81bf095c9c640d58066005c97840c7a4fe018e06a806300a22c1c64880c7019e4cb46fb40c7895e08cc212800b00023c547898ebd038219c40d78e8f1e32103c06f4063895e08cc18c8425001600040748017019e018c80a8ccb018e0dea074c2330632000478a939319ee096478b82cb271e08d41bd863f05523af4008852704820c240ac40dfa52e0b62031c31900661f3c03140d5884a002c06a8e2b1922000478a85af0efa405206ac425001600047769153019f33dc165813a81870abc23840998cf21a6a038ce4306b501ae12b824a8017002c20991d3001601ac06a80c3000205443369113019e411403880df082e426c1d5802b00a2003c20983f908f20fec29a8fdb01f600747b480990a46115a06fc3ab005600040a88051001e104c1fd80df268e0d9408a40d58016104c8e980d481bf00ac2098001075605441fd83f900a2189c0cf800f0aea03a406f8231030e1b8a06ac00b018600ac2098001075605441fd83f900a214d4007807f013213c490084d6813300ac20983d508de02640ef84568017002c03580d50332426c878884f004a00e43e78e4b22210356005806b27b9002e005810501a9042e0d991aa820b01ac0828e4f2339041603581991c9e123a06ac06b0002393c0bc400b80d608240cc90ab0016452c9c99148801701ac06192c71fd60c6406a83ab02be07ac0858203020a1014005410b86324d849ca83f5229d002e0af806b063203541d583dd0022007400783d91fd6080c0f581050d92002a082c00107ba1764105816c81ab01ac061810500be009483981110332042c33880d482233154865410b98aa469a082d2c7228e3fac18c8671229a105c94b819904ba42ac08288ed2572453c2d3816a820b097400881b907e6076433780510cc214941b8815b05760af40d040d598aa0062061c0c3056601ac00080c3221a19b48cc9393232d030e000806b228a00048ca92c7200e00040968025000206648638039015b1f3c725919680d702b422e806a815b0004035841307f228fc1fd80ad0566446c12c83ab00560e0c00791d300fe19b488e8fdd2232189c0618199024e4274237803913c2024418990468187000499240ad875601ac015841307f228fc1c1800f23a601fc00082b30cda19841fd862708f208f41b88207015a049c23789e1062628341cb85ff030228e40f3841f06b102b609793930a7d01ae9638141000201ac108810b015a030c0cc802524864bdc1ff857b1fc200e485040c38282042c03580ad0002084492183ff0af64c6a056c00122423f7401280ad0332107484e40ad800204ca035c141021649fc000806b2036339c012831d015a06647e7842308f20fe41ff857b202902b60008cfe80d700042ec80d500d6066401280ad063a080c0f38ae9047a033417f40ad80024be486d406b81aa0094000814f0bb202b418e880d020a0b6c0d6874503ce01ac63591b50e2608f417f80cd036901ae18e81e718d608f425782ff0cfa030c618806b13310416000811081ab00042df80ad0332436c01280390f8e49743e588271aae217c42581eb0b56010472f84510892109c3fb80d504d609fc082822d0ffa0c6463382332496071441e84b0815b0004056410b8002050465d85d90216059c0cc927f21fa3f5c84b92cf1056097a0b3c1410002176465d8167021700048ac8fed21e60c740858199040642b40f5816d83ce2ba20b5c1f3147105060b585bb028200041d5819902da00949618335061e49fc0bd92b9032738ac7f0417b9c5642820b6c141033205ac2dd800107564b0c19a830f24fe425c0b68fd682e720ac55e416b8282105c00083ab25864a5c19a825d03e628e42d385f30bf20c3c1d592c3000206640b590f31fba427401292b882d706641878051000205ac0128e2b21aa4ae480a416b861e00048568fed03d64ae453d801100420b2c82b833f02b505060a08167004a16ec92183ff0af605ac0b98b79224a19c48984173a4fe05020b5c68b07561b54364866b003219c493f912c82cf49fc0bd414180020504099414585be01bc07e41418002) (ReplayFast.packedGroup 6 0x32941f789291c7d039e8ac8025035e288c0bc8e4b237901de3be80b10136014400381ff01ce4484880910d04220c7c090911b04b20b5c43b911d088e01da090ca8d273606ca073c09b016207fc54682cb01ce04849568c9119ee21b441491f323b2465c2df9277088e0802090c0b102dd03d654682cb255a06d443881e923e60adc33440b18efa07fc04d80b9001202f407a80b1228637fc87780ab226e16e46488409252220a48f9921503960724216842f1206185c1ae85eb094e05c207fca3d085902c604d80b9197617640f3808b04f22a345d182cb016243c487e81a91eca03fc09192650a8638549a093cd010903fe05c939b06e902c60e8914f040e048c05840f583fe04848f68233151a0b2c13c809b00124f942ec81e703a6053420480f52132059476c91030ce2442413a85d3038903d654682cb0012102488581d303ce47b4119827900a2001c0af811b1446062442a80f5221219a40bd872508f219dc2508f67220e0ba410c89a30e1a03fc2718c6a829b4f948bb806d21fd048654682cb04f207fc04d85d903ce05341088823063e0484339816b0236059c84f416b951a4e6c33a912682430484091811b1812150c5388c5f003a005c2bb8f6906863b6a090c1212736063488a854118bd053654682cb017a0c64153886d23b2247c0b585bd106a284c45087570a8214f4128814c82d72a341658009081233dc8d441678a8628540b3816a84072a341658543007a0b045a981e909e219a407f8479048d059e0f4872c82cb0144003801702cd01b618f8051000e4a4464884f1105247cc90a80ff07b6072c133844724ee080c8e4932d02ca3be44fb806d15e5080e6bd917082e305c42bf820c8403001c004831f142620740e441ff815e026a0d1c5eb227a04946bd820f055a0ae428440af84f22a3424c868d079628241b7409b8efa026c02e80af0bb2079c0738201065200940b7831f129616fc73b8211192219d4652919b1446431a0b7d1810ce646da073d1ed04662a340b782cb01ce3dac67b8fa082df3e9c890801d0821026e3be805d0bb2026c057812304f22a340f382cb02de39dc0e9894b17460ca41098217040e3d9a0b7c09b00ba47b41198a8d0596079c13c85d9015e048c0ff85bd0346288c10185bd004a29c40b7831d040e2e8a0d1c5bd0346080e194831f1295068e01282030cea068c0d48f7284070c7c33a83231f3507fe04d802500ba47b41198a8d059609e417e80af03fe09d4511820300f200b42e9826d032a18540eb8881055247a2101c21b0406009470a816e83ff2a34165822500f207fc20483f0844b080c1f8421b8406445a10bc025038e4ee487f4213a2ee442c9dc805f1f260d34862420b992200dc3e741e18cea3e0a073c01d04ae0c7c1bd409b8efa0784057805d0bb2080402e85bd23da08cc54682cb04f2079c091831f1746081c04d80e7038b0c8c7b340e78352481a04dc31f0b7a079c87f8f6921e2039c00e8257087229c40e28b6d21360a5404d4207863e16f405e8c9114f6309c1108829242a0d8412a825103922e2c13885eb1065039e18f85bd21fe3da4878801d00d610e4538885f2136485431c82e304ce039c21941a9863e007403581a910bd0786057805d04022a3416582071446080c88591171eea078485342078436080e18c82a710da476418c806b1f3a07447c9420183ce176403c8ccb005a003c0458cbb129507fe33a91ae83e719cc6df41e58cea455a0dcce35227106ce33a911e82f3460465290da82df429c7a9909b02de16e4192416f810e3d4a0aec01d038d04e6014830905f608fc98388010b360a0a057c77d015d031615780de815f02bc062918120c64404157831b02660a949c6826b10d2095c11692051f1208cc09f8ccb227104ce157873081eb0c7c9e38cfd2682280446086df08f207a407a807902f10316057805d151a0b2c0e980c5208641842048c2700f2095c7a140c5815e074c0f3805d1cee176413c80c502f602c47b390ff00f2332c87792f509f211e498a9292818b47b41198a8d059602bc462910a8163008405e82af1af632446e981e5177220a490a87cf10da0bec15f83490392072c26d891f18da03140b78757124e20e40ff40af80ba04e405887090bb22a348f68a23059608cc0d9831f037216fc0579047206a0c146138ebd04ae04cc7a340af8b7e0c7c0f3815d02f63dac84e8133015e1f4476e41b3a10644840d990da83c747cc648415d8b7e008418f830303ca324401e886d105247cc8ec891f039624a4450815d0ead06a68f992150f9e396c4944139816201740f385d9151a288c16581e30b7a0c7c4a5813903a206a48168e15004a00741eb41a98b7a00840bd8e151ea6214466581a8827316f409c9045128640ca09cc5bd004205ec538813919963d620f1c1e303a2414445290a683c7445c83c90d103670f8c46640b180ba02c42ec81b303e606bc18f85bf026619d40f141f3835e19d478c8037002e0c0c88f41e3a10205ec7d2413390a201e40838027129602cc1b381328163017405841e1803a38520efc2d103b3212c3c740b18bb2079c54691ed059608cc0ef80b10b76074433a81d881630e3418c82a710e24854058854104ce231483c41df951a0b2c0ef85bb03a2027c33a9135209e3b940bd80371ee61d3466584f921f5077e1f081c50632)))) (q (q (ReplayFast.packedGroup 6 0x217c438878f048a0a9c119812c815b018c06180f7015a039c77f803325b6259444b913f230a03b435e8239080e0aa40a2863681cf4e4c63e8f010b5e217a061c0fb015b0c64051c19d0146089c4b2825700663a2a051d1851e023e3c11c85af03b1018e03180ad002601441d592c3018e028a056c063080a004c00580510756031c961810b060e039a031c001015a004c0618063200d030e00580c30256031c62a900a81871c7c93f83191d4a403417c9008815b000406180130016055403181a91e0e026c01980ac82ab030c009800b01f205462d78c90828b00b42788c9902ad03e693f809b18aa3c2a061c013014a03e40638307002e1c7c8cf80c320ea03c433891aa81f3031c38f80a50731015e87780251db21004019823902ae015c001879f01f2410c1aa8f6682530144004818b08d205842214119817244fa087cffb01723fa207bc025002e3ba207ac01d068903c651f871f0d160eac3668337250a4a5c0b88add0716115c02c827302a903b678087052309039615e86a6819f069c16d8144814b004c005409f80664f8c1a940938c720b8c68040898d9e024a02ac11d000200ae5839060802b01dc1958077009e005408f811d001200ac13a808904f247b45b1823301ee02942e9867f013e1f3c3e281630fce428482580551dc102967a98f6f007a033a044c081009e005408f811d0056134404491ed0466070405285db214e03262df817a811302040278015005613448f6805d0466491c88b8021037100560278077040600ac36783af0192005413c8a8d23da0b2c11980e5010201e44288329011219fc07a80f1113211e414c80ed03d2054207ad097053e4282072c6cf03ca03947b2829f1edd03963678dc3012705e404384f111620b0a00ac0c9009e01dc101802b0d9e332c13c91ed181e08cc131801523aa024c01e80a5019f0f3c0b340a59ede077c8254093843e429c7a990a1205a00740b180e508aa1fc415485910126145405240158d9e005428b8661025213aa064c02b00ba48ea015c077065600aa062c451086d0286012801d1ea902260128021002e0dfa015c077009e09d4015811d023e09e454691ed00ba0b2c119808901ea088467b80cf1f32174c785408984ea0c64044803d045202847a890910ba606d40b740a180420abc652887105410226873810f02d100ae01580770112013c1d78851151a0b2c1018221014219cc7ae8363007a0c0a050ca8d0596088402783af10a2071467b8133002a3d2a044c02b00ee47b41198a8d0596017402783af0636022401e80a102760bfa050ca8d0596088402e804f199604640628f991af63d12044d2ad10d24814110804f04060ebc044813b033e0ca49da80371d9206ec7594089809e080c66580c51eb100ae050804f075e21448f6823300ba01dc101802b03fe02248688f6321c237ec12b8451278500ae1d7885100560c640f9803d04520322050c04f00ee080c0ca820723da08cc1d780a102760224194816f23d20abc8484089811205bc7da40a1809e01dc1018195040e01746658119004605bc05042079daa005c3e7816321cd080e030815b052108063398fae83ff009400e8f8483e73d8c2f790ea82a3054499f40c58636013c2128291199604640118303007a00dc74280c51d65028684880a11f690796012801d1ec9061618c8184838b0c6467b827b184d01de03b804f000247c403b80b083730c7c10f837a836b005c7624077951a0b2c027800100ee33dc8c18671231501de54682cb19ee19d403b413386361d3c66d8132836746346c7906c815f06b4149405d815e01720d7d0f71dae4a5487a404f8efa013a0d4d14500c643ca067cc91019e4cb4865415580620c4c28d815505f6141a0bec02502f9067600e80171d15063600e80171d1d062601080171d7901de33991c4809f01dc027800d00a206240c69101258606ca0c6c189009e01440068077151a47b420292c3059608cc0c681dd22fe2c9401280170ce20f020c6c04f0312014403b800d258607ca0c4c04f00a2003403b92c3031247c40068051258602c20c4c04f03122a3416580af001233dc20491708313014403b800d258647b41198a8d059602bc05c831903a20a9c435887123b6203c90a8209040623147cb8671269d03860288007152e16ec1c7404f80ee013c13c80e1220205c40d940e180ee09e40b8805d009e03848b6816500ed038613c80770d1639cc070417d802e3bb2070c04f01c205f412c8675237505f601291ed04660672070c1e5151a0b2c665831901c2309a0bcc025010e0eca0b7cca502c505968bf828922f502c633a8673224d013e058805d00ee09e48f6823302de013c882828904b244240bc817d21de1ad4012844f11c9013e0b7804f04f205c40b2404fa3da08cc3458279051205e4739804e82f347b41198279199605c40e08f7282e31a2c739404f8512096487d8ba7004a488c027416fa47643fa0b5c21f1bdd059e3e7816282cb19d489640b18162017454682cb02ca0c642048c2700f2016a0b2ccf722e105366818162824344f4144914081cf3c3c3388f088163017403b82790d1639cc0e88a8d059633dc33a91a68137009400b8eea80ef1df48f68233013601dc05880e7230244e4880831b029645ea073d1ed04662a3416580af01ce399495688710372009446291f30f9e) (q (ReplayFast.packedGroup 6 0x15c0098063002e00cc04293c5221d0216019801726de4f1412c911080c7015c018801300163b6c76f85b90ce23b940cc92cf063e05cc7634059866e01640754057800600c4009911700163b9c00080d5224100c601880570636031c009800b20123a9400b823902d2402a02bc0310006031c00990108063004c0058001018e00c40a88f068063000c009803106360c440638003002600c418d800b1e1219c478780f9252e002c0638a3f066e01640758ecd007208a421d8e8d1d760b6433683988063002c06391a31e22005c9b782592351006608d835480070064001803100ae43fc877910504b2113c14491090d161e8c47c8cfb04d611e48fa8dae80af006400180311fb24414877802500ae4404031817f071213c47b38459079a0efa031c3332201015e88190ef004a02e44be805701ae05ac72582e31aae426202bd0ef0172015a018c003003244140018019010a4404368806321fe3f6412c871f08be441c1449109035608dc84c855f0aa600e4048904305e609f40188b89066204da042c0030032441426880030032018c87f82892212010638f804080c7000c00c8fd90e3e440c1d4897d0eb605c40d8805104d6426407d803903ea3d9a001c0190006018c7f080851fae38ac0098fda810b3f8412c80a5070a3a7c7ed8017051237bc7f282e305c23f7a031c01900c60004042911b21e638ac04c40858032018c05184250016021407880e908321f3c07087d31096058c44b81af22463b8485086bd01721c1420382390fd613c41548157145e412a078d31b1c560f1a051c0a300264442051c01300163b6c878808500660fa2031c71f0007006403180a30006064c7eb4003884a002c74f80171fbe2e6419b8fe100b24a5407592050832000a051c0630032028c0009119084a002c0008edd264a446c0ed826b02e1028e03184250016006405180f101d21064212800b010a4bc2078c0a3066e018c212800b00320164075841901aa109400583ab1dc23b8c12c80911d6a4b0c02880f081c3109400584fb043e1f3c42581630446448c11c8ee08147018c00c842500164c6c1448ee502aa449a04cc0132219018e00c80132222004c0058edb07564f6c88a81b121361efc88740418f460ea419e8237258634dc922823a803301040318019013210140518ffb1ff21b24056cfff18fa215c90289891f7a04440968fe8814710147fc83190b763ffc12c8c7d271e217c15482af1052485462a8fbd1206136400881128133018c00c9001010f4e4c7ff40198082018c00c8405013201440438051001a02b204cc0b901ea32448f9921501c20512043c45f22d90066051804100c6021c04c81350daa1b2438f812122f244ec22f80250031048638f86c90d1605640908025008e19c48c587a3052223e485f826b02ed048689e812118fa0a4442f8857215220a490288c91312169c0de4159a27245ec012828904b2058c8bf8def1aae061a00cc019008f4ad402341558066025209ac155026a030a0aac14b07360c6406181552726480c338886d2316476447e817082ab46241448c7d231e215c0819205131241a20a5c31901cf039c0a5918505e23bf20a5ceff05f24622096cc7d0faa00940234099810e028c020806322da45bc368812d226e009404c8ef9063245c45c183e902960abc01c823320c2090c85c4099804a101c11c87050132055c15482af09e2066c5159060825b00bc1c080f5a2e64e4c8b840878082018c07a8087025905162dd8c91028a20a44644153856213dc55f8897120e218c3564145863244ec89f90a905f219c4774914105b61b343d182e314a504b60968025227a048467b89931b6104b62dd8319192220a48f987cf0217072c066842e810f018c02080f50e3e021c8c1867123160e7c6d8408785124e4c67b80e7231e0b2c04340f581ea44dc01281ee81eb45c438f939322e5030e1a8917c815b117c96181648147018c05180ed0159028e38f80a2815b0c640c040a38082018c1d4831900fe06fc051404180c601041d6868f015a014494290031ffe363c7de811b26ca3f32056c3ad015a40047fe80c31e620e2403d80a901ae3fec7f48ea307fa0a1c7de40c3803a4872056c5ef1e62035c04fcea3002e4872020c3ad0d1e010402892cd0082018c04f83ad0d1e014494281290186014425a80ad004a44e2061c0b9076902b61d6868f00a24a1425a913903ba45f48bf9179157e0bb4483903d12bd027e0208063075a1a3c028928501ea027a04cc0330515021e60586cd149d01060318041015a0e1404383892272009462a917a810f0e1407683ad0d1e1b24335805b010e173c0bf827d0dce1dcc1878053227a419c15782c4810f016c8bc8f89227245ec22c8e4b010e48c4478809911d1027e0858c552311010634783ad00c602b4364809f01ae0e1433583710081014e6208ca8808303b402d8041063231540fe8005227a0aa415780c300be419c7249215217e04e40d381a102b2054c1ca84f106824d74029409f8d921b5434783ad070a19ac07b8319013e04b403d8c55003244f477f83fd00be419c29b90be825b3a2c7c58f771f1a08e40a5409f81ee315400c913d013e3bfa076c025003a3dda056c063015a035c076810b003a182a085c31900b6089a076c319075a46147c7801d01861f3c01c90c103623ee2061c2571096) (ReplayFast.packedGroup 6 0x284a02cc03900660fdc06b8ed880ab002c0068003008e3f647b38257208613440e981e7039e08a452e8039220e0fdc1f382631485014e84c829123e1011e001800b001a011c02c910b1fb2440487f80551db216e42ec81d303ce252c0298025003a43bc7b3910300ca0b6c04e829d220e1d04884873518d501962dc8fd91bba426407780651522280494987cd15d209bc29c85450bce11ec5a2858f18dd014e88590ff0b723f640e981230086107484c88550efe069c6e782db00fe01bc07e81d701a613c40298ab28087074c0214059808e002c006910100b20eb4001800b001a442c7ec81d300ce43bc01280b911da035c41790991ece069c03a832280cf000c005800d221616f4033801d1ece00641aa846901de014444a84f12525019e0148fd9024623b484c88550032069c04e8f6703f2069473d40599db23f6402ac5af1096441494a9102808f002c00690430042000c8808fd92216074c4769099008e47c2029c0cd2525011e1718ca92209004e12c9104801b002c001800d200a004c18d8053024604740ae8f31008e035c7fc85bf192220a48f981cb039249dc494861b094e015480086cb015901562df831b0122121437940538016000c0069005063629b47de40138016000c00690051ff6011c0298ff90b72004c7de831b1ada35c40439291192220a48f9921503960724216842f278e07a430b85eb094e14d42bf83a706ae4a82029cffb02ba3cc406b8051021e041494840478016003404f40139af63ffa006c00d075e014c001800b0026015402380590062048c0e9807f0102018e2df8c91105247cc0e481cb125207c40688a5516d60e8c42e87190f42248449c875524961bca02cc1d30b7e01a40109065192219c4414906b157a0a4481840478006002c009800d00aa2c1c836800d0006002c023802500b2018a023c11d008e019c4b24047823a464403186cb008e4632033c039036e049c8624055a2ee0c6c02a8c91015e20a43678127217200e455e87cf0b4e009401084ed226e145c8304063a32204448a1405780ae3ba2029c0030016004c006806300ce014c0e9806901ee044407340438f96209c02181ca80d316fc04c4067810a04cc05f402f89e61fa40a3400d80da00bc0058013000600348b6831b02ba3e248bc81330ce2418c8bf8067004a44e41d4829d1cee01a485d4067801a002c017806d22f219c48bf813320c60c0c01c895f012642ea024c63905c60642006c06d005e002c009800302660034033831b0b724a446488db1105247cc2bf81cb0392012421780d103e217ac23d858f074501a600185d903ce01a204cc31b0606324441491f3021500360ae90611f0e02bc0068025226e0ea414e8e7721723244414812e801b0c6c057916f02ba3e1c04c83a9001a31e489b81390342054c8b980e5034e4d8485c4099853a39dc95c90b880d3057c03481eb05960dcc574406d805e002c009800300da41b404c8025003a450c7c983a903a639dc64881b710520a7455e90c4813300bc001800b002601b4836802922ee028c04c91430eee00e486281a7014a3e4c8c381a72302033c07281532321029612b8dd50a3a05e2051c0030016004c1d48777007243143bf807f053a06da036c123036500be051800b005e0c3477d402f8146000c0058013005e014c052801701ee014c0338f03063616e42ec81e7192236c403688290a6a04bc0e581491d9502962dc80a500664b243e987c7246e4bcc42f8923118e22c4972842d0afe179c18d82490dbe389a052ceb900ce3c0c18180391d96046c0a040a38006002c031c1511e09014e8bb830d1df1004e031805300f60eb400580030026134405580a501ae00c40e980a312be414c986906681470abc05182a4814b014c03180130006002c05280ab01ee031c06180d4818f41b4061c11d06a902960058003005f00bc1578d7b014902ae3368515244100be157802e814b3bfc3829182805f3c1438291868027014c03d8081075a002c001802f01ae029404a8099002645ec89c930d12bd004e05c913d002609640f586810b7a17946a8857f0345029606b8123055e02540b680b9024902668c080b9228500be03180530016000c0178099018e03dc05580d5018645ec0528efa81ab419c75c80a586360292055c0f7015644f477480a584b20292063d181228641b4061c0b906a90266157812301ee05b4092884109f201ec34689fe805f00bc234866d07b6149c0428099017f419c75c831b04b2005c052c03327390266336802f08d20f6c293808502da13c415788f4810b4634782906d04b2005c62440638006002c029806300f60eb418c80850132039c018863725c6028e4349205024a0a3409f409980f611a405f80e6810b002c00180530132028c06b80850562049405c80c28147002c0a540998632039c04ac0d70d1a04a2048c67b2405021608c917c80c7464402cd3932319014e005800300a6461c0ae8f8a80a7000c005805902ba19c47c8868d0636018c076805b00a63e32031c04b1f1e083c7c640599f2600740f640579df63c040888eb8806304744174013a0a61dfc854400b8062015c00180131fce3f6c0058e9f002e01640008fdd278a10640748b9880b33f6c00580011fba000c7f393c51732016420c40578062000400980572232002c0008edd0066025488d40578062))) (q (ReplayFast.packedGroup 6 0x6e08f8060802b0054001401980ee000a00bc50f0201004e000814e801b013c001400b875e1b2c53f4005823e049a001c0030016001459c400b800a004c001800b004a354a005c0050026008400183dd001619cc53581110075002e00580050006074454d400b800a004c0068003005a00743398f34800b004c01280050032006c00680050026008400183dd0062025491d8e670222002c33991292246005c01191248037000c00d8005006200dc7328003075200340028d6b0ce602c414e909e806f000c0098021000a399a018c003000a004c00e9206803700340028013003a000c903809524750016001800d0026001401880370082008400e80250072022c3398063003500e623e802507ba1b4401c811d08be32448f9842f008e04e42d387a302864d443ba8a5280730084012922e806f000c01b800d0062004c010801d007200f402181110ce601148e59393238d010e010801d0ce60114845403d804200941ee800b08be19cc6a19393210900e601880050026007400880030086117c03f8532806f00c400280130042000c6f581110ce61bc48cf400b8da2002c08885171712040c10a810d0b960d942bc4031800a004c012800d000600e401b8e35004a010401e83390a6a150c01080250ce6011c82c8031215d00de01c80050026008400e8003006e380433991b7008b0c6c0314037800607440068039000a004c010801d0006103401b86730752468c838829d06360d7c86440398006004c0028039008200940e88e348083009470c403980060f740028041006e19d433981d1236900de0d68002800b004c0108025001a000c1d6803709a20014022804901ae01ec028855b1922204c01c80730d9e0362024c01d004a02da022c095003a010e01082010ce63ea47a4820f02223eaa002c043000a0ccc06b4005804a00842e7801d1e82050c7c09393000a117a021c68f0b9e0da406e849b0042007417a93911e9900de009800d0006010c0228049006e035c028804b075a0094339915b0d1a2d94107915c809719cc00d40378042007401281ff1e820f2418e835f006e0282024c00d012a000c0098043008a00743398fa91f5e1a34107804b1f5501160098003008a0094023c6750ce6457a022c013001a000c04a801d0f21010e1d68013003a009400680030d1e010c3669285076e035c43740438026009400680030086011406b84050cea458c9c99166808b007401281e080871a3c009801d001a000c02181290f21010e06b8790807b19cc8b0403185c62d0a009c00300622ce40188012807740749c9901e805b025401640318062000c3398378806f069c08d80488033370c001401784b2448a006c00d0032005c2408002804716fc18f82d68033003400c80031d3e00dc3e7884b1fc24a547ef4019801a004e0018a5f000600ec0b3400d8006003400b8013032e04ac00c8ea500863ab40888eab1d4e31f41f5885e80330c640958045002e008400e8eab272631f4756885d007a02a40114013801a005c01080250022000c00983190032011c026837d0136050c23e85a7245a1f3433a826b03d63bd431c818e809b04449b88ebb088e11f40f1842a808f011c0be81d10135011e00b804d08fa011c33683190022096463e926f10be111c8f983db1466149c0c4404d802e379200cc017004a387400c801700420e6423e804d0d9e19d479493931e4d013602686731e3901369c98c7d1d86217c9878b888033005c00c8399008f074478a4019a72631f41cc8f1710be11f41c84013802e008400e80110026006401e818306fa0474230403d822202ac741401980260c6400b8021003a009401e8047003219b474992210a4e3b02023cef101523a4a01ec0130632009463e885d007a0064011c0110cda008c03d846924421a4445c85270a42045c40d8296804719b400b801d0046063474c85270b7a19d41dc86c71d2d00f600b8025070a3872009c319002e008400e80250026011c9c9803d1de1011e7798e951d8601ec0654013808e0c6400b80250026014c00cc18306fa05f4026835f0032063a029c319007b005c00e80110d1a00f2023c0170026005c00e802500223bc43478319007b3a4c792807b08d2480c27a844310e20a5c2d388291959004e9c98472801b00c40018013007a00c400180470eee00dc0068ea71922485441b4047808e014c01b847480a71f1c8ec8c7d202a19d402f80b9204a05047e9404780a600dc02340538f8e476463e871f1fe1011e38f8ea0807b00c4023800280271ddc01e80371d3a047c0938012808f082c7568043a7263aaa01cc3ad03f500ce36583ad0cda07ea018c0030f1a3242016c6732011004e33a8eae801b00ec01b8eb080170ebc01840038016003400990ff1fb2000c88585bf005a3b6400b8033008500b6005800d00063f6400990ff2216011c01690ef004a014a016c00b001a000c0e9801321fe442c2df803900aa00b40238111220e016407792610ef2441202cc5170222087406d4055801600340098fd9008e000c821802121fe442c029c41d00a500e601c80548027011c009811d06aa004c01cc00b001a000c88580471ece095c7ec81d3142608a442b80390066481484c8ed91b9e00a40d382db022a068487783950a5a2e9a009c00b001a3f6402384d10006442c821802100aa01643e7885f0026) (q (ReplayFast.packedGroup 5 0x4c01e8b4e806300040768b4e803b002c0018001003a004c076805b1a0d00760058003075e00f46c38b248017002c11980308017000c004800b00321b3c0008045056207dc7c7803f003a0612022c0030012002c00084030c1500c68f68002804b00040128015004e42e2012c0150002000c00c80251eae002400990a91d9642f411c8407166642fa012c001003a095c02190a9001601c486040058522056c00240178006002c00080bd151a47b413c801500320b2c119801703a6009422290ee804b006400a8001004a0114018816922e101160008169220900c600083af008605a401b918d018242fa00bc01708be0ef43d18add02ea04dc2a9873c800f001c0184037800e00da00fc007003d00e60038038805b001c0164023800e008a021c007011101060038328807b001c09d403b800e0c5a010c007105d005e00382648027001c01d400f800e003a004cccb000f0034028845f001a047400a8013000e00040d94007801a004c0038021160e16fc004801500021d240e980bb000604747a18c91002e340c75c40218026000c00a800d023a0004004802120a63244005932d20d23ae42f780171e85001e0018015001a0474000803d0042414c0039060807b004c0068025002a00043a481d3023a00f46239066807b0054000874903a629b2009c00d002a04740008013208500865838013801a004c00a80012209004e010801500020144001845f23da074c11981688013002408f800c801300540048013215200040064013802a00f405c8013160e257a01ec009212e02e401e4009801a1344004803da3ee00aa004c03d00120034065800b18fa4e4c42b892b207500f60068001206e42fa019c0bd000500ae84e80012131002e0158033001600f40888001002a006402190ff0abe154c04180c91ecd00ae0208447006600f4365866d0a2a04440008045002a00aa022c5bf008d010600585150cda0f4c2ca813d0c3e00cc020400b8d9619b428a81c326aa002c0224047a4ee28a44564045807a2a2c28a866d0d964d540e187490bea175c312865f0cd2000a021c0152085010601e87490cda1454000813d059a038a01ec71f0222000400a906d2216008415780010be1002e21a800a807721441d7800c804f01740014017820e009c03c85bf063e005a01cc4151f7900de0118efe8063095c03580c510ad005e05981cd03921794413824f115a03fa003c11d00a2001c00b811f0012025c24c877b09c217242318031014d005e910850b002e11a409886fb03aa042405a403187b64adc20d808c805b023c12d8459086e215a00fd23123e6007c228820513a1008e7ff88511f19) (ReplayFast.packedGroup 4 0x1a00041d784d100320014003800b000609e413a80090ba6005401e802b220a3b640a690ee801700540018019000a01740038001220a3d9c87f800b01e6442a002c01b0009001e00a800680170cac00c40078632004415882af0552000c005800f00321b3c019802500020ebc0098261000e007400f8f8f1eee3d0c00b81430b4e008c02d83e4803f00041d780410072414c01a803b20cd005e0008f771d1600d401d8f8c800f000c13086cf00021344114806b006a217c00b80071df2010c02b40178002414c00f9060800f00040148007002e44fa003c001005a001c8b8401380220abc15480030016003c0128001075e004c1148035004e00bc010802900fa071c8a1800722ed00be0e3906c804f00040e38f04802700441578003005e009c009402f80020ebc7c9804120d9004e00882b10002004c00b8f8e8027004415780030016003c0128001075e004c0208eb9006a0c0a00ec001075e3e1c020906080230074000801103a6037a008c01d0002074c001800b001e00cc0128001075e07f412c8037006a3212007c001075e00440768079001d007600e800304c2005a00ec4030002002c0018025075e00747c7913f002601047809069005e461200ec00b00060ebc00e82cb045e08c4119826b0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40518 : (runProg 6 (evenMask 217) (s40518,get4 s40518 0) p40518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h67 h77 h82 h83 h85 h89 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u19 := (R u83 Z936 83)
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
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s40518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7142,(R u1 Z3 1)⟩,⟨(R Z771 u77 77),Z5016,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R u112 Z2388 112),Z6536,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z247,Z3615,Z7276,Z247⟩,⟨(R u32 Z1212 32),Z5148,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1999,Z5757,Z1999,Z1999⟩,⟨Z2645,Z6713,Z2645,Z2645⟩⟩,⟨⟨Z377,Z3832,(R Z7698 u89 89),Z377⟩,⟨(R u96 Z1446 96),Z5278,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2156,Z5883,Z2156,Z2156⟩,⟨Z2995,Z6853,Z2995,Z2995⟩⟩,⟨⟨Z542,Z4806,Z7781,Z542⟩,⟨(R u32 Z1632 32),Z5479,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2247 48),(R Z6147 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,Z6998,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3441,(R Z7161 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z5062,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨(R Z1869 u116 116),Z5704,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2429 112),Z6576,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z284,Z3656,(R (R Z7348 u89 89) u118 118),Z284⟩,⟨(R (R Z1275 u9 9) u17 17),Z5191,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2023 119),Z5788,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2822 119),Z6738,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3870,(R Z7717 u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5304,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2179,Z5994,Z2179,Z2179⟩,⟨Z3031,(R Z6872 u116 116),Z3031,Z3031⟩⟩,⟨⟨Z588,Z4861,(R Z7806 u116 116),Z588⟩,⟨(R u96 Z1655 96),Z5511,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2285 112),Z6203,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),(R Z7017 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z7238 u89 89),Z141⟩,⟨(R (R Z1041 u82 82) u116 116),Z5089,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1920,Z5720,Z1920,Z1920⟩,⟨(R u48 Z2471 48),(R Z6610 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z306,Z3701,Z7367,Z306⟩,⟨(R (R Z1355 u82 82) u89 89),Z5231,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z5820,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2866,(R Z6759 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z496,Z4124,Z7739,Z496⟩,⟨(R u96 Z1548 96),Z5372,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨(R Z3100 u116 116),Z6907,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u13 Z628 13),Z4916,Z7832,(R u13 Z628 13)⟩,⟨Z1749,Z5609,Z1749,Z1749⟩,⟨Z2316,Z6258,Z2316,Z2316⟩,⟨Z3317,Z7046,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z181,Z3525,Z7257,Z181⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5124,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1950,Z5739,Z1950,Z1950⟩,⟨(R u113 Z2507 113),(R Z6664 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z334,Z3761,(R Z7387 u116 116),Z334⟩,⟨(R u83 Z1404 83),Z5259,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2116,Z5855,Z2116,Z2116⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6834 u89 89) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z517,Z4758,(R Z7758 u116 116),Z517⟩,⟨(R u32 Z1580 32),Z5441,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2228,Z6106,Z2228,Z2228⟩,⟨Z3143,Z6929,Z3143,Z3143⟩⟩,⟨⟨(R Z719 u77 77),Z4981,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u51 Z1771 51),Z5635,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2350 48),(R Z6504 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3340,(R (R Z7123 u89 89) u118 118),Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R Z7146 u116 116),(R u65 Z28 65)⟩,⟨Z775,Z5028,Z775,Z775⟩,⟨Z1840,Z5671,Z1840,Z1840⟩,⟨Z2401,(R Z6548 u116 116),Z2401,Z2401⟩⟩,⟨⟨Z263,Z3619,(R Z7281 u116 116),Z263⟩,⟨(R u32 Z1219 32),Z5159,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z5763,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2654 u50 50),Z6721,(R Z2654 u50 50),(R Z2654 u50 50)⟩⟩,⟨⟨Z383,Z3854,(R Z7703 u89 89),Z383⟩,⟨(R u96 Z1456 96),Z5282,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2162,(R Z5934 u118 118),Z2162,Z2162⟩,⟨Z2999,(R Z6857 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z550,Z4828,(R Z7788 u118 118),Z550⟩,⟨(R u96 Z1643 96),Z5494,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2254 48),Z6158,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3190,Z7002,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,Z7170,(R u65 Z63 65)⟩,⟨(R u83 Z967 83),Z5066,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5708,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2433 112),(R Z6582 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z290,Z3663,Z7353,Z290⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z5801,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2833 119),(R Z6742 u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z475,Z3874,(R (R Z7722 u89 89) u116 116),Z475⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5308,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2183,(R Z6008 u116 116),Z2183,Z2183⟩,⟨Z3044,Z6881,Z3044,Z3044⟩⟩,⟨⟨Z594,Z4867,(R Z7811 u118 118),Z594⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5590,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u13 Z2302 13),(R Z6213 u118 118),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u119 Z3254 119),(R (R Z7022 u116 116) u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z150,Z3493,(R (R Z7242 u89 89) u116 116),Z150⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5094,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1925,Z5724,Z1925,Z1925⟩,⟨(R u112 Z2475 112),Z6624,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z3708,(R Z7371 u116 116),Z310⟩,⟨(R Z1359 u82 82),Z5239,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2073 112),Z5830,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2924 113),Z6769,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z500,Z4512,(R Z7743 u118 118),Z500⟩,⟨(R u96 Z1558 96),Z5389,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨Z3105,(R Z6911 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4932,(R Z7840 u116 116),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨Z1753,Z5621,Z1753,Z1753⟩,⟨Z2332,(R Z6270 u116 116),Z2332,Z2332⟩,⟨Z3322,(R Z7057 u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z185,Z3553,Z7262,Z185⟩,⟨(R (R Z1147 u82 82) u118 118),Z5128,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1957,Z5743,Z1957,Z1957⟩,⟨(R u113 Z2518 113),(R Z6677 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z342,Z3794,Z7395,Z342⟩,⟨(R u32 Z1414 32),Z5263,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2131,Z5860,Z2131,Z2131⟩,⟨Z2979,Z6839,Z2979,Z2979⟩⟩,⟨⟨Z521,Z4769,Z7767,Z521⟩,⟨(R u96 Z1600 96),Z5455,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,⟨Z3151,(R Z6984 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z724,Z4989,Z724,Z724⟩,⟨(R u51 Z1775 51),Z5643,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2360 48),(R (R Z6510 u89 89) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,Z7128,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z7151,Z35⟩,⟨(R u48 (R u32 Z796 32) 48),Z5051,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,Z5682,Z1846,Z1846⟩,⟨(R u48 Z2405 48),Z6558,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3635,(R Z7286 u118 118),(R Z270 u5 5)⟩,⟨(R u96 Z1235 96),Z5164,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z5778,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2748,(R Z6725 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z400,Z3860,(R (R Z7707 u89 89) u118 118),Z400⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5289,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2168,Z5954,Z2168,Z2168⟩,⟨(R u51 Z3007 51),Z6862,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z559 u67 67),Z4839,Z7795,(R Z559 u67 67)⟩,⟨(R u96 Z1647 96),Z5499,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2261 48),Z6166,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u118 118),Z7007,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z7179,(R u65 Z70 65)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5070,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨(R u112 Z2437 112),Z6592,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z294,Z3670,(R Z7357 u118 118),Z294⟩,⟨(R u18 Z1316 18),Z5216,(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨(R u48 Z2044 48),Z5810,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6747,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z483 u9 9),Z3878,(R Z7730 u89 89),(R Z483 u9 9)⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨(R Z3050 u115 115),Z6892,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z606,Z4889,(R (R Z7818 u116 116) u118 118),Z606⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨Z2307,Z6224,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7028 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3510,(R Z7247 u89 89),Z160⟩,⟨(R u21 (R u18 Z1096 18) 21),Z5100,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z1931,Z5729,Z1931,Z1931⟩,⟨(R u112 Z2479 112),(R Z6634 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3718,Z7376,Z320⟩,⟨Z1373,Z5245,Z1373,Z1373⟩,⟨Z2083,Z5844,Z2083,Z2083⟩,⟨(R u113 Z2936 113),(R Z6773 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z505,Z4732,(R Z7748 u116 116),Z505⟩,⟨Z1570,Z5417,Z1570,Z1570⟩,⟨Z2217,(R Z6080 u116 116),Z2217,Z2217⟩,⟨Z3121,Z6916,Z3121,Z3121⟩⟩,⟨⟨(R u13 Z678 13),Z4942,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1758,Z5626,Z1758,Z1758⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨Z3326,(R Z7062 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3560,(R Z7266 u116 116),(R Z189 u67 67)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5140,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R Z1971 u118 118),Z5747,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6686 u118 118),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3817,(R Z7689 u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z5267,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,Z5865,Z2136,Z2136⟩,⟨Z2986,(R Z6843 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z531,Z4778,(R Z7771 u118 118),Z531⟩,⟨(R u96 Z1605 96),Z5461,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2236,Z6135,Z2236,Z2236⟩,⟨Z3155,(R Z6989 u89 89),Z3155,Z3155⟩⟩,⟨⟨(R u13 Z738 13),Z5003,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u51 Z1785 51),Z5649,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2364 48),(R Z6521 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,(R Z7132 u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,Z7156,(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5057,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z5694,Z1857,Z1857⟩,⟨(R u48 Z2409 48),Z6568,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z277,Z3644,(R Z7344 u89 89),Z277⟩,⟨(R u96 Z1244 96),Z5184,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2019 119),Z5783,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6730,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z405,Z3864,(R (R Z7712 u89 89) u116 116),Z405⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5298,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2172,Z5966,Z2172,Z2172⟩,⟨(R u51 Z3017 51),Z6867,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z564 u67 67),Z4854,Z7800,(R Z564 u67 67)⟩,⟨(R u96 Z1651 96),Z5505,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2275 112),(R Z6192 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3232 u55 55),(R Z7011 u118 118),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R Z7183 u118 118),(R u1 Z99 1)⟩,⟨(R u18 Z1005 18),Z5077,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1907,Z5716,Z1907,Z1907⟩,⟨(R u48 Z2461 48),Z6600,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z298,Z3680,Z7362,Z298⟩,⟨Z1330,Z5220,Z1330,Z1330⟩,⟨(R u48 Z2050 48),Z5814,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2853,Z6755,Z2853,Z2853⟩⟩,⟨⟨Z489,Z3882,Z7734,Z489⟩,⟨(R u32 Z1533 32),Z5362,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2193,Z6034,Z2193,Z2193⟩,⟨Z3077,Z6898,Z3077,Z3077⟩⟩,⟨⟨Z616,Z4906,(R Z7824 u118 118),Z616⟩,⟨(R (R Z1733 u33 33) u50 50),Z5603,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2312,(R Z6250 u89 89),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7042 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z165,Z3519,(R Z7251 u116 116),Z165⟩,⟨(R u21 (R u18 Z1102 18) 21),Z5116,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z1943,Z5734,Z1943,Z1943⟩,⟨(R u112 Z2483 112),Z6648,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3756,Z7381,(R Z326 u5 5)⟩,⟨(R Z1385 u19 19),Z5253,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5850,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z6830 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z509,Z4751,Z7753,Z509⟩,⟨(R u32 Z1576 32),Z5432,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨Z3132,Z6924,Z3132,Z3132⟩⟩,⟨⟨Z715,Z4959,Z715,Z715⟩,⟨Z1762,Z5630,Z1762,Z1762⟩,⟨(R Z2346 u77 77),Z6292,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3333,(R Z7119 u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3575,Z7271,(R u65 Z221 65)⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5144,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u51 Z2634 51),Z6706,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z354,Z3828,(R Z7694 u89 89),Z354⟩,⟨(R u32 Z1432 32),Z5272,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2145,Z5869,Z2145,Z2145⟩,⟨Z2991,Z6848,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u9 9),Z4786,(R Z7776 u116 116),(R Z536 u9 9)⟩,⟨(R u32 Z1627 32),Z5470,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨Z3163,Z6993,Z3163,Z3163⟩⟩,⟨⟨Z742,Z5008,Z742,Z742⟩,⟨(R (R Z1814 u67 67) u115 115),Z5655,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2378 112),(R Z6530 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,Z7137,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3397,Z7143,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z772 u77 77),Z5019,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u112 Z2389 112),Z6538,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z259,Z3616,Z7277,Z259⟩,⟨(R u32 Z1215 32),Z5153,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u55 55),Z5758,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2646,Z6714,Z2646,Z2646⟩⟩,⟨⟨Z378,Z3842,(R (R Z7699 u89 89) u116 116),Z378⟩,⟨(R u96 Z1450 96),Z5279,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2157,Z5887,Z2157,Z2157⟩,⟨Z2996,Z6854,Z2996,Z2996⟩⟩,⟨⟨Z544,Z4808,(R (R Z7782 u116 116) u118 118),Z544⟩,⟨(R u32 Z1636 32),Z5480,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2248 48),(R Z6148 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z6999,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3443,(R Z7162 u116 116),(R u1 Z44 1)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u50 50),Z5063,(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,⟨(R Z1870 u116 116),Z5705,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2430 112),(R Z6578 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z286,Z3658,(R Z7350 u89 89),Z286⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5192,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z5791,Z2025,Z2025⟩,⟨(R u119 Z2827 119),Z6739,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z459,Z3871,(R (R (R Z7718 u89 89) u116 116) u118 118),Z459⟩,⟨(R (R Z1514 u85 85) u89 89),Z5305,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨Z3032,(R Z6873 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z590,Z4862,(R Z7807 u116 116),Z590⟩,⟨(R u96 Z1656 96),Z5537,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2286 112),Z6206,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),Z7019,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z146,Z3488,(R Z7239 u89 89),Z146⟩,⟨(R u21 Z1044 21),Z5091,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1922,Z5721,Z1922,Z1922⟩,⟨(R u112 Z2472 112),(R Z6612 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z307,Z3703,Z7368,Z307⟩,⟨(R Z1356 u89 89),Z5233,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2067 112),Z5821,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2876 119),Z6761,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z497,Z4148,Z7740,Z497⟩,⟨(R u96 Z1549 96),Z5381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2204,Z6064,Z2204,Z2204⟩,⟨Z3101,Z6908,Z3101,Z3101⟩⟩,⟨⟨(R u13 Z634 13),Z4924,(R (R Z7834 u116 116) u118 118),(R u13 Z634 13)⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨Z2326,Z6260,Z2326,Z2326⟩,⟨Z3318,(R Z7047 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z182,Z3540,Z7258,Z182⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5125,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1951,Z5740,Z1951,Z1951⟩,⟨(R u113 Z2508 113),(R Z6666 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z335,Z3762,(R Z7389 u118 118),Z335⟩,⟨(R u83 Z1406 83),Z5260,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6836 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4761,(R Z7761 u118 118),Z518⟩,⟨(R u32 Z1581 32),Z5442,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2229,Z6108,Z2229,Z2229⟩,⟨Z3144,Z6931,Z3144,Z3144⟩⟩,⟨⟨(R Z720 u77 77),Z4984,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1772,Z5636,Z1772,Z1772⟩,⟨(R u48 Z2351 48),(R Z6506 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z7125 u89 89),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7147 u118 118),(R u65 Z30 65)⟩,⟨Z777,Z5042,Z777,Z777⟩,⟨Z1843,Z5673,Z1843,Z1843⟩,⟨(R u48 Z2402 48),(R Z6549 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z264,Z3620,(R Z7282 u116 116),Z264⟩,⟨(R u32 Z1221 32),Z5160,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z5764,Z2007,Z2007⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6722,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z386,Z3855,(R Z7704 u89 89),Z386⟩,⟨(R u96 Z1457 96),Z5283,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2164,Z5942,Z2164,Z2164⟩,⟨(R u51 Z3004 51),(R Z6858 u118 118),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z551,Z4830,(R Z7789 u118 118),Z551⟩,⟨(R u96 Z1644 96),Z5495,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2255 48),Z6160,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,(R Z7003 u116 116),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3449,Z7172,(R u65 Z65 65)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5067,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5709,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2434 112),(R Z6583 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z291,Z3665,Z7354,Z291⟩,⟨(R u18 Z1309 18),Z5213,(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨(R u48 Z2038 48),Z5807,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6743 u118 118),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z478,Z3875,(R (R Z7724 u89 89) u118 118),Z478⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5309,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2184,(R Z6010 u118 118),Z2184,Z2184⟩,⟨(R Z3046 u115 115),Z6883,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z595,Z4873,Z7815,Z595⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5592,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u13 Z2304 13),(R Z6214 u118 118),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u119 Z3255 119),(R Z7024 u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z152,Z3495,(R (R Z7243 u89 89) u118 118),Z152⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5095,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1927,Z5725,Z1927,Z1927⟩,⟨(R u112 Z2476 112),Z6628,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z317,Z3710,(R Z7372 u118 118),Z317⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z5831,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2927 113),Z6770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z501,Z4536,Z7745,Z501⟩,⟨(R u96 Z1559 96),Z5410,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2211,Z6074,Z2211,Z2211⟩,⟨Z3108,(R Z6912 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4934,(R Z7841 u116 116),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨Z1754,Z5623,Z1754,Z1754⟩,⟨Z2333,(R Z6272 u116 116),Z2333,Z2333⟩,⟨Z3323,Z7058,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z186,Z3555,Z7263,Z186⟩,⟨Z1148,Z5133,Z1148,Z1148⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6680 u118 118),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z346,Z3810,Z7396,Z346⟩,⟨(R u32 Z1419 32),Z5264,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2133,Z5862,Z2133,Z2133⟩,⟨Z2983,Z6840,Z2983,Z2983⟩⟩,⟨⟨Z522,Z4773,Z7768,Z522⟩,⟨(R u96 Z1602 96),Z5458,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2233,Z6132,Z2233,Z2233⟩,⟨Z3152,(R Z6985 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R u13 Z735 13),Z4992,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u51 Z1782 51),Z5644,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2361 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3428,(R Z7152 u116 116),(R u1 Z36 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,Z5686,Z1848,Z1848⟩,⟨(R u48 Z2406 48),Z6562,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3637,Z7290,(R Z272 u5 5)⟩,⟨(R u96 Z1236 96),Z5167,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5780,Z2016,Z2016⟩,⟨Z2749,(R Z6726 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z401,Z3861,(R Z7709 u89 89),Z401⟩,⟨(R u13 Z1476 13),Z5290,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2169,Z5958,Z2169,Z2169⟩,⟨(R u51 Z3008 51),(R Z6863 u116 116),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z560 u67 67),Z4848,Z7796,(R Z560 u67 67)⟩,⟨(R u96 Z1648 96),Z5501,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u118 118),Z7008,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,Z7180,(R u1 Z89 1)⟩,⟨Z989,Z5071,Z989,Z989⟩,⟨Z1901,Z5713,Z1901,Z1901⟩,⟨(R u48 Z2456 48),Z6594,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z295,Z3672,Z7359,Z295⟩,⟨Z1317,Z5217,Z1317,Z1317⟩,⟨(R u48 Z2045 48),Z5811,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6748,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z484 u9 9),Z3879,(R Z7731 u89 89),(R Z484 u9 9)⟩,⟨(R u32 Z1523 32),Z5316,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2188,Z6028,Z2188,Z2188⟩,⟨(R Z3051 u115 115),Z6894,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z612,Z4900,(R Z7820 u116 116),Z612⟩,⟨Z1723,Z5600,Z1723,Z1723⟩,⟨(R u13 Z2308 13),Z6226,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7029 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3514,Z7248,Z161⟩,⟨(R u21 Z1098 21),Z5101,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1932,Z5730,Z1932,Z1932⟩,⟨(R u112 Z2480 112),(R Z6636 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3719,(R Z7377 u116 116),(R Z321 u5 5)⟩,⟨Z1376,Z5247,Z1376,Z1376⟩,⟨Z2084,Z5845,Z2084,Z2084⟩,⟨(R Z2942 u89 89),Z6777,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z506,Z4736,(R Z7749 u118 118),Z506⟩,⟨(R u32 Z1573 32),Z5427,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2218,(R Z6084 u118 118),Z2218,Z2218⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6921 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z680 13),Z4953,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1759,Z5627,Z1759,Z1759⟩,⟨(R Z2343 u77 77),Z6284,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3327,(R Z7063 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3561,(R Z7267 u118 118),(R Z190 u67 67)⟩,⟨(R u119 (R u83 Z1181 83) 119),Z5141,(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z1972,Z5748,Z1972,Z1972⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6688 u118 118),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3823,(R Z7690 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z5268,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2138,Z5866,Z2138,Z2138⟩,⟨Z2988,Z6845,Z2988,Z2988⟩⟩,⟨⟨Z532,Z4779,Z7773,Z532⟩,⟨(R u96 Z1606 96),Z5462,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨Z3156,(R Z6990 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u13 Z739 13),Z5005,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R Z1787 u33 33),Z5650,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2375 112),(R Z6522 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,Z7134,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3436,Z7157,(R u1 Z40 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1859,Z5695,Z1859,Z1859⟩,⟨(R u48 Z2410 48),Z6570,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z281,Z3651,(R Z7345 u89 89),Z281⟩,⟨(R u96 Z1245 96),Z5185,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2020 119),Z5785,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6731,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R (R Z7713 u89 89) u118 118),(R u65 Z434 65)⟩,⟨(R u21 Z1484 21),Z5300,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2176,(R Z5986 u89 89),Z2176,Z2176⟩,⟨Z3018,Z6868,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4855,Z7801,Z565⟩,⟨(R u96 Z1652 96),Z5506,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2279 112),Z6194,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),Z7014,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7185,(R u1 Z101 1)⟩,⟨(R Z1014 u19 19),Z5078,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1912,Z5717,Z1912,Z1912⟩,⟨(R u48 Z2462 48),Z6604,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z299,Z3684,Z7363,Z299⟩,⟨Z1349,Z5221,Z1349,Z1349⟩,⟨(R u112 Z2058 112),Z5815,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2859,Z6756,Z2859,Z2859⟩⟩,⟨⟨Z491,Z3884,(R Z7735 u116 116),Z491⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2197,Z6038,Z2197,Z2197⟩,⟨Z3078,Z6900,Z3078,Z3078⟩⟩,⟨⟨Z617,Z4908,(R Z7825 u118 118),Z617⟩,⟨(R (R Z1735 u33 33) u50 50),Z5604,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u13 Z2313 13),(R Z6252 u89 89),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7043,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z178,Z3521,(R Z7252 u118 118),Z178⟩,⟨(R u21 Z1105 21),Z5117,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1945,Z5735,Z1945,Z1945⟩,⟨(R u112 Z2484 112),Z6652,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z328,Z3758,Z7382,Z328⟩,⟨(R u83 Z1394 83),Z5256,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5852,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R Z6831 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z510,Z4753,(R (R Z7754 u116 116) u118 118),Z510⟩,⟨(R u32 Z1577 32),Z5434,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2225,Z6098,Z2225,Z2225⟩,⟨Z3133,Z6925,Z3133,Z3133⟩⟩,⟨⟨Z716,Z4965,Z716,Z716⟩,⟨Z1763,Z5632,Z1763,Z1763⟩,⟨(R Z2347 u77 77),(R Z6494 u89 89),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3335,(R Z7120 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3579,(R Z7272 u116 116),(R u65 Z227 65)⟩,⟨(R u32 Z1203 32),Z5145,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1981,Z5752,Z1981,Z1981⟩,⟨(R u51 Z2635 51),Z6708,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z372,Z3829,(R Z7695 u89 89),Z372⟩,⟨(R u96 Z1440 96),Z5273,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2146,Z5870,Z2146,Z2146⟩,⟨Z2992,Z6849,Z2992,Z2992⟩⟩,⟨⟨(R Z538 u9 9),Z4789,(R Z7777 u118 118),(R Z538 u9 9)⟩,⟨(R u32 Z1628 32),Z5475,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨Z3165,Z6994,Z3165,Z3165⟩⟩,⟨⟨Z743,Z5009,Z743,Z743⟩,⟨(R (R Z1815 u67 67) u115 115),Z5658,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2385 112),(R Z6532 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,Z7138,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7144,(R u65 Z20 65)⟩,⟨(R Z773 u77 77),Z5020,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u112 Z2390 112),Z6542,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z261,Z3617,(R (R Z7278 u116 116) u118 118),Z261⟩,⟨(R u32 Z1216 32),Z5156,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z5759,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2647,Z6715,Z2647,Z2647⟩⟩,⟨⟨Z379,Z3847,(R (R Z7700 u89 89) u118 118),Z379⟩,⟨(R u96 Z1451 96),Z5280,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2158,Z5926,Z2158,Z2158⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨Z545,Z4812,(R Z7784 u116 116),Z545⟩,⟨(R u32 Z1639 32),Z5489,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2249 48),(R Z6150 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,Z7000,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3445,(R Z7165 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z5064,(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨(R u112 Z2431 112),(R Z6580 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z288,Z3660,(R Z7351 u89 89),Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5198,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z5796,Z2030,Z2030⟩,⟨(R u119 Z2828 119),Z6740,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z471,Z3872,(R (R Z7720 u89 89) u116 116),Z471⟩,⟨(R (R Z1515 u77 77) u89 89),Z5306,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2181,Z6002,Z2181,Z2181⟩,⟨Z3035,(R Z6875 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z591,Z4863,(R Z7809 u118 118),Z591⟩,⟨(R u96 Z1657 96),Z5538,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2287 112),(R Z6210 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3251 119),Z7020,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z147,Z3489,(R Z7240 u89 89),Z147⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5092,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1923,Z5722,Z1923,Z1923⟩,⟨(R u112 Z2473 112),Z6617,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z308,Z3704,Z7369,Z308⟩,⟨(R (R Z1357 u82 82) u89 89),Z5236,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2070 112),Z5828,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2892 u116 116) u118 118),Z6763,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z498,Z4172,Z7741,Z498⟩,⟨(R u96 Z1556 96),Z5387,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2205,Z6066,Z2205,Z2205⟩,⟨(R Z3103 u116 116),Z6909,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4926,(R (R Z7835 u116 116) u118 118),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨Z1751,Z5613,Z1751,Z1751⟩,⟨Z2327,Z6262,Z2327,Z2327⟩,⟨Z3319,(R Z7048 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z183,Z3542,(R Z7259 u116 116),Z183⟩,⟨(R (R Z1145 u85 85) u118 118),Z5126,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨(R u113 Z2509 113),(R Z6668 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z336,Z3763,(R Z7390 u118 118),Z336⟩,⟨(R Z1409 u89 89),Z5261,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2125,Z5857,Z2125,Z2125⟩,⟨Z2975,(R Z6837 u89 89),Z2975,Z2975⟩⟩,⟨⟨Z519,Z4763,(R Z7762 u118 118),Z519⟩,⟨(R u32 Z1582 32),Z5453,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2230,(R Z6126 u89 89),Z2230,Z2230⟩,⟨Z3145,(R Z6982 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R Z721 u77 77),Z4986,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u51 Z1773 51),Z5639,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2352 48),(R Z6508 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,(R Z7126 u89 89),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3420,Z7149,(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5048,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1844,Z5674,Z1844,Z1844⟩,⟨(R u48 Z2403 48),(R Z6550 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z267,Z3632,(R Z7284 u118 118),Z267⟩,⟨(R u96 Z1229 96),Z5161,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z5771,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6723,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z391,Z3858,(R Z7705 u89 89),Z391⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2166,Z5946,Z2166,Z2166⟩,⟨Z3005,Z6860,Z3005,Z3005⟩⟩,⟨⟨Z554,Z4831,(R Z7790 u118 118),Z554⟩,⟨(R u96 Z1645 96),Z5497,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2259 48),Z6162,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3205 u118 118),(R Z7004 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R Z7177 u89 89),(R u65 Z66 65)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5068,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5710,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2435 112),(R Z6584 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z292,Z3666,Z7355,Z292⟩,⟨(R u18 Z1312 18),Z5214,(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨(R u48 Z2039 48),Z5808,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6745,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z480 u9 9),Z3876,(R (R Z7725 u89 89) u118 118),(R Z480 u9 9)⟩,⟨Z1519,Z5310,Z1519,Z1519⟩,⟨Z2185,(R Z6012 u118 118),Z2185,Z2185⟩,⟨(R Z3047 u115 115),(R Z6890 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z600,Z4875,Z7816,Z600⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5593,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u13 Z2305 13),Z6222,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3260,(R Z7025 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z158,Z3496,(R Z7245 u89 89),Z158⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5097,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1929,Z5727,Z1929,Z1929⟩,⟨(R u112 Z2477 112),(R Z6630 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z318,Z3715,Z7374,Z318⟩,⟨Z1363,Z5242,Z1363,Z1363⟩,⟨(R u112 Z2076 112),Z5835,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),Z6771,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z503,Z4540,Z7746,Z503⟩,⟨(R u96 Z1560 96),Z5411,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,⟨Z3109,Z6914,Z3109,Z3109⟩⟩,⟨⟨Z671,Z4935,(R Z7848 u118 118),Z671⟩,⟨Z1755,Z5624,Z1755,Z1755⟩,⟨Z2335,(R Z6274 u118 118),Z2335,Z2335⟩,⟨Z3324,Z7059,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z187,Z3557,Z7264,Z187⟩,⟨(R u21 Z1151 21),Z5137,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u113 Z2556 113),(R Z6684 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3813,Z7397,(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z5265,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2134,Z5863,Z2134,Z2134⟩,⟨Z2984,Z6841,Z2984,Z2984⟩⟩,⟨⟨Z529,Z4774,Z7769,Z529⟩,⟨(R u96 Z1603 96),Z5459,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2234,Z6133,Z2234,Z2234⟩,⟨Z3153,(R (R Z6986 u89 89) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u13 Z736 13),Z5001,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1783,Z5645,Z1783,Z1783⟩,⟨(R u48 Z2362 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7130,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7153 u118 118),(R u1 Z37 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5054,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,Z5690,Z1851,Z1851⟩,⟨(R u48 Z2407 48),Z6564,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z275,Z3639,Z7291,Z275⟩,⟨(R u96 Z1238 96),Z5173,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z5781,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2750,Z6728,Z2750,Z2750⟩⟩,⟨⟨Z403,Z3862,(R Z7710 u89 89),Z403⟩,⟨(R u21 Z1477 21),Z5293,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨Z3009,(R Z6864 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z562 u67 67),Z4849,(R Z7797 u116 116),(R Z562 u67 67)⟩,⟨(R u96 Z1649 96),Z5502,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2273 112),Z6170,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,Z7181,(R u1 Z90 1)⟩,⟨(R u18 Z1001 18),Z5072,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1905,Z5714,Z1905,Z1905⟩,⟨(R u48 Z2457 48),Z6596,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z296,Z3675,Z7360,Z296⟩,⟨(R u18 Z1325 18),Z5218,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u48 Z2047 48),Z5812,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,(R Z6753 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z486,Z3880,(R Z7732 u89 89),Z486⟩,⟨(R u32 Z1531 32),Z5342,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3054,(R Z6895 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z613,Z4903,(R Z7821 u116 116),Z613⟩,⟨Z1725,Z5601,Z1725,Z1725⟩,⟨(R u13 Z2310 13),Z6230,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7030 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z162,Z3515,Z7249,Z162⟩,⟨(R u21 (R u18 Z1100 18) 21),Z5104,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨Z1934,Z5731,Z1934,Z1934⟩,⟨(R u112 Z2481 112),Z6641,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3724,(R Z7378 u118 118),(R Z322 u5 5)⟩,⟨Z1379,Z5248,Z1379,Z1379⟩,⟨(R (R Z2105 u9 9) u33 33),Z5846,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2946,Z6778,Z2946,Z2946⟩⟩,⟨⟨Z507,Z4741,Z7751,Z507⟩,⟨(R u32 Z1574 32),Z5429,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2219,Z6090,Z2219,Z2219⟩,⟨(R (R Z3130 u53 53) u57 57),Z6922,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z4955,Z697,Z697⟩,⟨Z1760,Z5628,Z1760,Z1760⟩,⟨(R Z2344 u77 77),Z6288,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3328,Z7066,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3564,Z7269,(R Z191 u67 67)⟩,⟨(R u83 Z1191 83),Z5142,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z1974 u118 118),Z5749,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6702,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3826,(R (R Z7691 u89 89) u116 116),(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z5269,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2141,Z5867,Z2141,Z2141⟩,⟨Z2989,Z6846,Z2989,Z2989⟩⟩,⟨⟨(R Z533 u9 9),Z4780,Z7774,(R Z533 u9 9)⟩,⟨(R u96 Z1607 96),Z5463,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2238,Z6138,Z2238,Z2238⟩,⟨Z3157,(R Z6991 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R u13 Z740 13),Z5006,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1796,Z5652,Z1796,Z1796⟩,⟨(R u112 Z2376 112),(R Z6526 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7135,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3437,(R (R Z7158 u116 116) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z894 18),Z5059,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1865 u116 116),Z5697,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2411 48),Z6572,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z282,Z3652,(R Z7346 u89 89),Z282⟩,⟨(R u96 Z1247 96),Z5186,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z5786,Z2021,Z2021⟩,⟨(R (R Z2759 u50 50) u53 53),Z6732,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7715 u89 89),(R u65 Z441 65)⟩,⟨(R u13 Z1485 13),Z5301,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2177,Z5990,Z2177,Z2177⟩,⟨(R u51 Z3019 51),(R (R Z6869 u116 116) u118 118),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z567,Z4856,(R (R Z7803 u116 116) u118 118),Z567⟩,⟨(R u96 Z1653 96),Z5507,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2280 112),Z6198,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z7015,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,Z7186,(R u1 Z103 1)⟩,⟨(R u83 Z1021 83),Z5083,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1918,Z5718,Z1918,Z1918⟩,⟨(R u48 Z2465 48),(R Z6606 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z300,Z3697,(R Z7364 u116 116),Z300⟩,⟨Z1352,Z5225,Z1352,Z1352⟩,⟨(R u112 Z2061 112),Z5816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u55 55),Z6757,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z492,Z3885,(R Z7736 u118 118),Z492⟩,⟨(R u32 Z1535 32),Z5369,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2200,Z6040,Z2200,Z2200⟩,⟨Z3081,Z6901,Z3081,Z3081⟩⟩,⟨⟨(R u13 Z621 13),Z4910,(R Z7826 u118 118),(R u13 Z621 13)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5605,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u13 Z2314 13),Z6254,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7044,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3522,Z7255,Z179⟩,⟨(R u18 Z1114 18),Z5120,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1946,Z5736,Z1946,Z1946⟩,⟨(R u112 Z2485 112),(R (R Z6656 u116 116) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z329,Z3759,(R (R Z7383 u116 116) u118 118),Z329⟩,⟨(R u83 Z1395 83),Z5257,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2110,Z5853,Z2110,Z2110⟩,⟨Z2965,(R Z6832 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z511,Z4755,(R Z7756 u116 116),Z511⟩,⟨(R u32 Z1578 32),Z5436,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2226,Z6100,Z2226,Z2226⟩,⟨Z3134,(R Z6926 u116 116),Z3134,Z3134⟩⟩,⟨⟨Z717,Z4969,Z717,Z717⟩,⟨Z1765,Z5633,Z1765,Z1765⟩,⟨Z2348,(R Z6497 u89 89),Z2348,Z2348⟩,⟨Z3337,(R Z7121 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3613,(R Z7273 u118 118),(R u65 Z233 65)⟩,⟨(R u32 Z1206 32),Z5146,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z5755,Z1990,Z1990⟩,⟨(R u51 Z2636 51),Z6710,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z374,Z3830,(R Z7696 u89 89),Z374⟩,⟨(R u96 Z1444 96),Z5274,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2152,Z5871,Z2152,Z2152⟩,⟨Z2993,(R Z6850 u116 116),Z2993,Z2993⟩⟩,⟨⟨Z539,Z4802,Z7779,Z539⟩,⟨(R u32 Z1629 32),Z5476,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2242,(R Z6145 u116 116),Z2242,Z2242⟩,⟨Z3166,(R Z6995 u116 116),Z3166,Z3166⟩⟩,⟨⟨Z744,Z5014,Z744,Z744⟩,⟨(R (R Z1817 u67 67) u115 115),Z5659,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R Z7139 u116 116),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7145,(R u65 Z21 65)⟩,⟨(R Z774 u77 77),Z5026,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨Z2399,(R Z6546 u116 116),Z2399,Z2399⟩⟩,⟨⟨Z262,Z3618,(R Z7280 u116 116),Z262⟩,⟨(R u32 Z1218 32),Z5157,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z5760,Z2004,Z2004⟩,⟨Z2648,(R Z6720 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z380,Z3849,(R Z7702 u89 89),Z380⟩,⟨(R u96 Z1452 96),Z5281,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2159,(R Z5930 u116 116),Z2159,Z2159⟩,⟨Z2998,Z6856,Z2998,Z2998⟩⟩,⟨⟨Z548,Z4827,(R Z7786 u116 116),Z548⟩,⟨(R u32 Z1642 32),Z5493,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2253 48),(R Z6152 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3184,Z7001,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R Z7166 u118 118),(R u65 Z62 65)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u50 50),Z5065,(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,⟨Z1873,Z5707,Z1873,Z1873⟩,⟨(R u112 Z2432 112),(R Z6581 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z289,Z3661,(R Z7352 u89 89),Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5203,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5797,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2829 119),Z6741,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z472,Z3873,(R (R Z7721 u89 89) u116 116),Z472⟩,⟨(R (R Z1516 u77 77) u85 85),Z5307,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2182,(R Z6006 u116 116),Z2182,Z2182⟩,⟨Z3037,(R Z6876 u118 118),Z3037,Z3037⟩⟩,⟨⟨Z593,Z4865,(R Z7810 u118 118),Z593⟩,⟨(R u96 Z1658 96),Z5582,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2295,(R Z6212 u116 116),Z2295,Z2295⟩,⟨(R u119 Z3252 119),Z7021,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z149,Z3491,(R Z7241 u89 89),Z149⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5093,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u112 Z2474 112),Z6622,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z3706,Z7370,Z309⟩,⟨(R (R Z1358 u82 82) u89 89),Z5237,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5829,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2921 113),(R Z6768 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z4212,(R Z7742 u116 116),Z499⟩,⟨(R u96 Z1557 96),Z5388,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R Z3104 u116 116),Z6910,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4927,(R (R Z7836 u116 116) u118 118),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1752,Z5614,Z1752,Z1752⟩,⟨Z2329,Z6266,Z2329,Z2329⟩,⟨Z3321,Z7050,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z184,Z3543,(R Z7260 u118 118),Z184⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5127,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1955,Z5742,Z1955,Z1955⟩,⟨(R u113 Z2515 113),(R Z6672 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3764,(R Z7391 u118 118),Z340⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨Z2130,Z5859,Z2130,Z2130⟩,⟨Z2978,(R Z6838 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z520,Z4767,Z7766,Z520⟩,⟨(R u96 Z1599 96),Z5454,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2231,(R Z6128 u89 89),Z2231,Z2231⟩,⟨Z3147,(R Z6983 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z723,Z4988,Z723,Z723⟩,⟨Z1774,Z5640,Z1774,Z1774⟩,⟨(R u48 Z2359 48),(R (R Z6509 u89 89) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3352,(R Z7127 u89 89),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3424,Z7150,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5050,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1845,Z5679,Z1845,Z1845⟩,⟨(R u48 Z2404 48),(R Z6552 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z268 u5 5),Z3633,(R Z7285 u118 118),(R Z268 u5 5)⟩,⟨(R u96 Z1232 96),Z5163,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z5774,Z2014,Z2014⟩,⟨(R u113 Z2724 113),Z6724,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z392,Z3859,(R (R Z7706 u89 89) u116 116),Z392⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨Z2167,Z5950,Z2167,Z2167⟩,⟨Z3006,Z6861,Z3006,Z3006⟩⟩,⟨⟨Z557,Z4834,Z7794,Z557⟩,⟨(R u96 Z1646 96),Z5498,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2260 48),Z6164,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,Z7006,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7178,(R u65 Z68 65)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5069,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5711,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2436 112),Z6590,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z293,Z3668,(R Z7356 u116 116),Z293⟩,⟨(R u18 Z1315 18),Z5215,(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨(R u48 Z2041 48),Z5809,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6746,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z481 u9 9),Z3877,(R (R Z7726 u89 89) u118 118),(R Z481 u9 9)⟩,⟨(R u32 Z1520 32),Z5311,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2186,Z6018,Z2186,Z2186⟩,⟨(R Z3049 u115 115),Z6891,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z605,Z4884,Z7817,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2306,Z6223,Z2306,Z2306⟩,⟨Z3264,(R Z7026 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3509,(R Z7246 u89 89),Z159⟩,⟨Z1095,Z5098,Z1095,Z1095⟩,⟨Z1930,Z5728,Z1930,Z1930⟩,⟨(R u112 Z2478 112),(R Z6632 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z319,Z3716,Z7375,Z319⟩,⟨Z1370,Z5244,Z1370,Z1370⟩,⟨Z2079,Z5837,Z2079,Z2079⟩,⟨(R u113 Z2933 113),Z6772,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z4720,Z7747,Z504⟩,⟨(R u96 Z1561 96),Z5414,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2214,(R Z6078 u116 116),Z2214,Z2214⟩,⟨Z3115,Z6915,Z3115,Z3115⟩⟩,⟨⟨(R u13 Z676 13),Z4939,Z7852,(R u13 Z676 13)⟩,⟨Z1756,Z5625,Z1756,Z1756⟩,⟨Z2338,(R Z6276 u118 118),Z2338,Z2338⟩,⟨Z3325,Z7061,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3559,Z7265,(R Z188 u67 67)⟩,⟨(R u21 Z1162 21),Z5138,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1968,Z5746,Z1968,Z1968⟩,⟨(R (R (R Z2574 u82 82) u116 116) u118 118),(R Z6685 u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3816,(R Z7688 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),Z5266,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2135,Z5864,Z2135,Z2135⟩,⟨Z2985,(R Z6842 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z530,Z4775,(R Z7770 u116 116),Z530⟩,⟨(R u96 Z1604 96),Z5460,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨Z3154,(R (R Z6987 u89 89) u118 118),Z3154,Z3154⟩⟩,⟨⟨(R u13 Z737 13),Z5002,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u51 Z1784 51),Z5647,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2363 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,(R Z7131 u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3433,Z7155,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,Z5692,Z1853,Z1853⟩,⟨(R u48 Z2408 48),Z6566,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z276,Z3641,(R Z7343 u89 89),Z276⟩,⟨(R u96 Z1241 96),Z5183,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z5782,Z2018,Z2018⟩,⟨Z2754,Z6729,Z2754,Z2754⟩⟩,⟨⟨Z404,Z3863,(R Z7711 u89 89),Z404⟩,⟨(R u13 Z1482 13),Z5296,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u51 Z3016 51),Z6866,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z563 u67 67),Z4852,(R Z7798 u118 118),(R Z563 u67 67)⟩,⟨(R u96 Z1650 96),Z5504,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2274 112),(R Z6190 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3224,(R Z7010 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R Z7182 u116 116),(R u1 Z92 1)⟩,⟨(R u18 Z1004 18),Z5075,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1906,Z5715,Z1906,Z1906⟩,⟨(R u48 Z2458 48),Z6598,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z297,Z3677,Z7361,Z297⟩,⟨(R u18 Z1327 18),Z5219,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R u48 Z2048 48),Z5813,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2852,Z6754,Z2852,Z2852⟩⟩,⟨⟨Z488,Z3881,Z7733,Z488⟩,⟨(R u32 Z1532 32),Z5345,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2191,Z6032,Z2191,Z2191⟩,⟨Z3075,(R Z6896 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z614,Z4904,(R Z7822 u116 116),Z614⟩,⟨Z1730,Z5602,Z1730,Z1730⟩,⟨(R u13 Z2311 13),Z6232,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7035,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z164,Z3517,Z7250,Z164⟩,⟨(R u21 (R u18 Z1101 18) 21),Z5105,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1936,Z5733,Z1936,Z1936⟩,⟨(R u112 Z2482 112),Z6646,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3739,Z7380,(R Z323 u5 5)⟩,⟨(R Z1381 u19 19),Z5250,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5849,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R Z6829 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z508,Z4744,Z7752,Z508⟩,⟨(R u32 Z1575 32),Z5430,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2223,Z6092,Z2223,Z2223⟩,⟨(R (R Z3131 u53 53) u57 57),Z6923,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z714,Z4957,Z714,Z714⟩,⟨Z1761,Z5629,Z1761,Z1761⟩,⟨(R Z2345 u77 77),Z6290,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3331,(R Z7118 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3572,Z7270,(R Z192 u67 67)⟩,⟨(R u119 (R u83 Z1192 83) 119),Z5143,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨(R Z1976 u118 118),Z5750,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u51 Z2633 51),Z6704,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z353,Z3827,(R (R Z7692 u89 89) u118 118),Z353⟩,⟨(R u32 Z1431 32),Z5271,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2144,Z5868,Z2144,Z2144⟩,⟨Z2990,Z6847,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u9 9),Z4782,Z7775,(R Z534 u9 9)⟩,⟨(R u96 Z1608 96),Z5464,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2239,Z6140,Z2239,Z2239⟩,⟨Z3158,Z6992,Z3158,Z3158⟩⟩,⟨⟨Z741,Z5007,Z741,Z741⟩,⟨(R Z1812 u115 115),Z5653,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2377 112),(R Z6528 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,Z7136,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3439,(R Z7160 u116 116),(R u1 Z42 1)⟩,⟨(R u18 (R Z904 u17 17) 18),Z5060,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1866,Z5701,Z1866,Z1866⟩,⟨(R u112 Z2428 112),Z6574,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z283,Z3654,(R (R Z7347 u89 89) u116 116),Z283⟩,⟨Z1255,Z5189,Z1255,Z1255⟩,⟨(R u119 Z2022 119),Z5787,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2821 119),(R Z6737 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u65 Z447 65),Z3869,(R Z7716 u89 89),(R u65 Z447 65)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5303,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2178,Z5992,Z2178,Z2178⟩,⟨(R Z3022 u57 57),(R Z6871 u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z573,Z4859,(R Z7805 u116 116),Z573⟩,⟨(R u96 Z1654 96),Z5508,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2281 112),Z6202,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),(R Z7016 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3465,Z7187,(R Z113 u19 19)⟩,⟨(R u83 Z1023 83),Z5087,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1919,Z5719,Z1919,Z1919⟩,⟨(R u48 Z2466 48),(R Z6608 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z305,Z3699,(R Z7365 u118 118),Z305⟩,⟨(R (R Z1354 u82 82) u89 89),Z5230,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2064 112),Z5818,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2865 u55 55),(R Z6758 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z495,Z3886,Z7738,Z495⟩,⟨(R u96 Z1546 96),Z5371,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2202,(R Z6058 u89 89),Z2202,Z2202⟩,⟨(R Z3099 u116 116),(R Z6906 u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u13 Z622 13),Z4911,Z7830,(R u13 Z622 13)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5606,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u13 Z2315 13),Z6256,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7045,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3524,Z7256,Z180⟩,⟨(R (R Z1142 u82 82) u85 85),Z5122,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨(R u112 Z2487 112),(R Z6662 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z330,Z3760,(R Z7385 u116 116),Z330⟩,⟨(R u83 Z1403 83),Z5258,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2113,Z5854,Z2113,Z2113⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6833 u89 89) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4757,(R Z7757 u116 116),Z512⟩,⟨(R u32 Z1579 32),Z5439,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2227,Z6102,Z2227,Z2227⟩,⟨Z3141,(R Z6927 u118 118),Z3141,Z3141⟩⟩,⟨⟨(R Z718 u77 77),Z4980,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1770,Z5634,Z1770,Z1770⟩,⟨(R u48 Z2349 48),(R Z6498 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R (R Z7122 u89 89) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3614,Z7275,(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1209 32),Z5147,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1998 u55 55),Z5756,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u51 Z2638 51),Z6712,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z375,Z3831,(R Z7697 u89 89),Z375⟩,⟨(R u96 Z1445 96),Z5275,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2153,Z5872,Z2153,Z2153⟩,⟨Z2994,(R Z6851 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z541,Z4803,Z7780,Z541⟩,⟨(R u32 Z1631 32),Z5478,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2243 48),(R Z6146 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3167,(R Z6996 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z749,Z5015,Z749,Z749⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨(R u112 Z2387 112),Z6535,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,(R Z7140 u118 118),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40518 ok40518)
